// png-squeeze: lossless PNG recompressor for 1280x720 RGBA screenshots.
// Node 22 stdlib only. Deterministic: no clock, no randomness, no env reads.
// Strategy: decode the stored RGBA input, then try every colour form the
// image allows (palette in frequency order and in luminance order, grey,
// grey+alpha, RGB, RGBA), filter each row by the min-sum-of-absolute-values
// heuristic over filters 0-4, deflate at level 9 with both default and
// filtered strategies, and keep the smallest complete PNG.
import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';
import { inflateSync, deflateSync, constants } from 'node:zlib';

// ---- CRC32 (PNG chunk checksums) ----
const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c;
}
function crc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function chunk(type, data) {
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  out.write(type, 4, 'ascii');
  data.copy(out, 8);
  out.writeUInt32BE(crc32(out.subarray(4, 8 + data.length)), 8 + data.length);
  return out;
}

// ---- PNG decode (input is colour type 6, bit depth 8, stored) ----
function decodePng(buf) {
  let pos = 8;
  let w = 0;
  let h = 0;
  const parts = [];
  while (pos + 8 <= buf.length) {
    const len = buf.readUInt32BE(pos);
    const type = buf.toString('latin1', pos + 4, pos + 8);
    const data = buf.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      w = data.readUInt32BE(0);
      h = data.readUInt32BE(4);
    } else if (type === 'IDAT') {
      parts.push(data);
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  const raw = inflateSync(Buffer.concat(parts));
  const bpp = 4;
  const stride = w * bpp;
  const px = Buffer.alloc(w * h * bpp);
  let p = 0;
  for (let y = 0; y < h; y++) {
    const f = raw[p++];
    const row = raw.subarray(p, p + stride);
    p += stride;
    const out = px.subarray(y * stride, (y + 1) * stride);
    const up = y > 0 ? px.subarray((y - 1) * stride, y * stride) : null;
    if (f === 0) {
      row.copy(out);
    } else if (f === 1) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? out[i - bpp] : 0;
        out[i] = (row[i] + a) & 255;
      }
    } else if (f === 2) {
      for (let i = 0; i < stride; i++) {
        const b = up ? up[i] : 0;
        out[i] = (row[i] + b) & 255;
      }
    } else if (f === 3) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? out[i - bpp] : 0;
        const b = up ? up[i] : 0;
        out[i] = (row[i] + ((a + b) >> 1)) & 255;
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? out[i - bpp] : 0;
        const b = up ? up[i] : 0;
        const c = i >= bpp && up ? up[i - bpp] : 0;
        const pa = Math.abs(b - c);
        const pb = Math.abs(a - c);
        const pc = Math.abs(a + b - 2 * c);
        const pr = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
        out[i] = (row[i] + pr) & 255;
      }
    }
  }
  return { w, h, px };
}

// ---- Filter rows by min-sum, then deflate at level 9 (two strategies) ----
function filterAndDeflate(data, w, h, bpp) {
  const stride = w * bpp;
  const filtered = Buffer.alloc(h * (stride + 1));
  const scratch = Buffer.alloc(stride);
  for (let y = 0; y < h; y++) {
    const row = data.subarray(y * stride, (y + 1) * stride);
    const up = y > 0 ? data.subarray((y - 1) * stride, y * stride) : null;
    const outRow = filtered.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    let bestF = 0;
    let bestScore = Infinity;
    for (let f = 0; f <= 4; f++) {
      let score = 0;
      for (let i = 0; i < stride; i++) {
        let v;
        if (f === 0) {
          v = row[i];
        } else if (f === 1) {
          const a = i >= bpp ? row[i - bpp] : 0;
          v = row[i] - a;
        } else if (f === 2) {
          const b = up ? up[i] : 0;
          v = row[i] - b;
        } else if (f === 3) {
          const a = i >= bpp ? row[i - bpp] : 0;
          const b = up ? up[i] : 0;
          v = row[i] - ((a + b) >> 1);
        } else {
          const a = i >= bpp ? row[i - bpp] : 0;
          const b = up ? up[i] : 0;
          const c = i >= bpp && up ? up[i - bpp] : 0;
          const pa = Math.abs(b - c);
          const pb = Math.abs(a - c);
          const pc = Math.abs(a + b - 2 * c);
          const pr = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
          v = row[i] - pr;
        }
        const sv = v & 255;
        scratch[i] = sv;
        score += sv < 128 ? sv : 256 - sv;
      }
      if (score < bestScore) {
        bestScore = score;
        bestF = f;
        scratch.copy(outRow);
      }
    }
    filtered[y * (stride + 1)] = bestF;
  }
  const dflt = deflateSync(filtered, {
    level: 9,
    memLevel: 9,
    strategy: constants.Z_DEFAULT_STRATEGY,
  });
  const flt = deflateSync(filtered, {
    level: 9,
    memLevel: 9,
    strategy: constants.Z_FILTERED,
  });
  return dflt.length <= flt.length ? dflt : flt;
}

function assemblePng(w, h, colorType, plte, trns, idat) {
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0);
  ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8;
  ihdr[9] = colorType;
  ihdr[10] = 0;
  ihdr[11] = 0;
  ihdr[12] = 0;
  const parts = [
    Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]),
    chunk('IHDR', ihdr),
  ];
  if (plte) parts.push(chunk('PLTE', plte));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', idat));
  parts.push(chunk('IEND', Buffer.alloc(0)));
  return Buffer.concat(parts);
}

// ---- Encode one image losslessly: try every allowed form, keep smallest ----
function encodeImage(px, w, h) {
  const n = w * h;
  let allOpaque = true;
  let isGrey = true;
  const counts = new Map();
  for (let i = 0; i < n; i++) {
    const o = i * 4;
    const r = px[o];
    const g = px[o + 1];
    const b = px[o + 2];
    const a = px[o + 3];
    if (a !== 255) allOpaque = false;
    if (r !== g || g !== b) isGrey = false;
    const key = (r << 24) | (g << 16) | (b << 8) | a;
    counts.set(key, (counts.get(key) || 0) + 1);
  }
  const unique = counts.size;
  const candidates = [];

  if (unique <= 256) {
    const entries = [...counts.entries()];
    const byFreq = entries.slice().sort((x, y) => y[1] - x[1] || x[0] - y[0]);
    const lum = (key) =>
      0.299 * ((key >>> 24) & 255) +
      0.587 * ((key >>> 16) & 255) +
      0.114 * ((key >>> 8) & 255);
    const byLum = entries.slice().sort((x, y) => lum(x[0]) - lum(y[0]) || x[0] - y[0]);
    for (const ordered of [byFreq, byLum]) {
      const index = new Map();
      const plte = Buffer.alloc(ordered.length * 3);
      const alphas = Buffer.alloc(ordered.length);
      let needTrns = false;
      for (let i = 0; i < ordered.length; i++) {
        const key = ordered[i][0];
        index.set(key, i);
        plte[i * 3] = (key >>> 24) & 255;
        plte[i * 3 + 1] = (key >>> 16) & 255;
        plte[i * 3 + 2] = (key >>> 8) & 255;
        alphas[i] = key & 255;
        if ((key & 255) !== 255) needTrns = true;
      }
      let trns = null;
      if (needTrns) {
        let last = ordered.length - 1;
        while (last > 0 && alphas[last] === 255) last--;
        trns = Buffer.from(alphas.subarray(0, last + 1));
      }
      const data = Buffer.alloc(n);
      for (let i = 0; i < n; i++) {
        const o = i * 4;
        const key = (px[o] << 24) | (px[o + 1] << 16) | (px[o + 2] << 8) | px[o + 3];
        data[i] = index.get(key);
      }
      candidates.push({ colorType: 3, bpp: 1, data, plte, trns });
    }
  }
  if (isGrey && allOpaque) {
    const data = Buffer.alloc(n);
    for (let i = 0; i < n; i++) data[i] = px[i * 4];
    candidates.push({ colorType: 0, bpp: 1, data, plte: null, trns: null });
  } else if (isGrey) {
    const data = Buffer.alloc(n * 2);
    for (let i = 0; i < n; i++) {
      data[i * 2] = px[i * 4];
      data[i * 2 + 1] = px[i * 4 + 3];
    }
    candidates.push({ colorType: 4, bpp: 2, data, plte: null, trns: null });
  } else if (allOpaque) {
    if (unique > 256) {
      const data = Buffer.alloc(n * 3);
      for (let i = 0; i < n; i++) {
        data[i * 3] = px[i * 4];
        data[i * 3 + 1] = px[i * 4 + 1];
        data[i * 3 + 2] = px[i * 4 + 2];
      }
      candidates.push({ colorType: 2, bpp: 3, data, plte: null, trns: null });
    }
  } else if (unique > 256) {
    candidates.push({ colorType: 6, bpp: 4, data: px, plte: null, trns: null });
  }

  let best = null;
  for (const c of candidates) {
    const idat = filterAndDeflate(c.data, w, h, c.bpp);
    const png = assemblePng(w, h, c.colorType, c.plte, c.trns, idat);
    if (!best || png.length < best.length) best = png;
  }
  return best;
}

// ---- Driver: answer every instance in /input ----
const ids = readdirSync('/input')
  .filter((d) => /^i\d{3}$/.test(d))
  .sort();
for (const id of ids) {
  const buf = readFileSync(`/input/${id}/image.png`);
  const { w, h, px } = decodePng(buf);
  const out = encodeImage(px, w, h);
  mkdirSync(`/output/${id}`, { recursive: true });
  writeFileSync(`/output/${id}/image.png`, out);
}
