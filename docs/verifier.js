// SPDX-License-Identifier: Apache-2.0 OR MIT
// Dark-PoUW browser verifier. Zero dependencies. A line-by-line port of the `dark-pouw` crate:
//   xof.rs             Keccak-p[1600,12], TurboSHAKE256 sponge, rejection-sampled field streams, Merkle
//   pouw.rs            batch-aware TM=16 short row tiles, strip leaves, header rate prefix, GL_r noise, tickets
//   proof_freivalds.rs verify_winning_tile (O(r^2) noised sub-tile recomputation)
//   weight_binding.rs  PTQ1_0-native block Merkle opening, trit*scale decode, full/off-diag/Kronecker rank gates
//   cbor.rs            strict deterministic CBOR decoding of WinningTileProof (RFC 8949 §4.2, schema v2)
//   bonsai_ternary_pouw.rs settle_q5_lift (range checks + dual-prime Freivalds mod p61^5 and M61^3, v2)
// Big products are accumulated exactly in float64 limbs (every partial sum stays below 2^53); BigInt is
// used only for the final reductions, the ticket comparison and the range bounds.
(function (root) {
  "use strict";

  // ---------------------------------------------------------------- Keccak-p[1600, 12]
  const RC12 = [
    [0x8000808b, 0x00000000], [0x0000008b, 0x80000000], [0x00008089, 0x80000000], [0x00008003, 0x80000000],
    [0x00008002, 0x80000000], [0x00000080, 0x80000000], [0x0000800a, 0x00000000], [0x8000000a, 0x80000000],
    [0x80008081, 0x80000000], [0x00008080, 0x80000000], [0x80000001, 0x00000000], [0x80008008, 0x80000000],
  ];
  const RATE = 136;
  let permCount = 0;

  const RCF = new Int32Array(24);
  RC12.forEach(([lo, hi], r) => { RCF[2 * r] = lo; RCF[2 * r + 1] = hi; });

  function keccakP12(s) {
    permCount++;
    let a0=s[0],a1=s[1],a2=s[2],a3=s[3],a4=s[4],a5=s[5],a6=s[6],a7=s[7],a8=s[8],a9=s[9],a10=s[10],a11=s[11],a12=s[12],a13=s[13],a14=s[14],a15=s[15],a16=s[16],a17=s[17],a18=s[18],a19=s[19],a20=s[20],a21=s[21],a22=s[22],a23=s[23],a24=s[24],a25=s[25],a26=s[26],a27=s[27],a28=s[28],a29=s[29],a30=s[30],a31=s[31],a32=s[32],a33=s[33],a34=s[34],a35=s[35],a36=s[36],a37=s[37],a38=s[38],a39=s[39],a40=s[40],a41=s[41],a42=s[42],a43=s[43],a44=s[44],a45=s[45],a46=s[46],a47=s[47],a48=s[48],a49=s[49];
    let b0=0,b1=0,b2=0,b3=0,b4=0,b5=0,b6=0,b7=0,b8=0,b9=0,b10=0,b11=0,b12=0,b13=0,b14=0,b15=0,b16=0,b17=0,b18=0,b19=0,b20=0,b21=0,b22=0,b23=0,b24=0,b25=0,b26=0,b27=0,b28=0,b29=0,b30=0,b31=0,b32=0,b33=0,b34=0,b35=0,b36=0,b37=0,b38=0,b39=0,b40=0,b41=0,b42=0,b43=0,b44=0,b45=0,b46=0,b47=0,b48=0,b49=0;
    let c0=0,c1=0,c2=0,c3=0,c4=0,c5=0,c6=0,c7=0,c8=0,c9=0,dl=0,dh=0;
    for (let r = 0; r < 24; r += 2) {
      c0=a0^a10^a20^a30^a40;c1=a1^a11^a21^a31^a41;
      c2=a2^a12^a22^a32^a42;c3=a3^a13^a23^a33^a43;
      c4=a4^a14^a24^a34^a44;c5=a5^a15^a25^a35^a45;
      c6=a6^a16^a26^a36^a46;c7=a7^a17^a27^a37^a47;
      c8=a8^a18^a28^a38^a48;c9=a9^a19^a29^a39^a49;
      dl=c8^((c2<<1)|(c3>>>31));dh=c9^((c3<<1)|(c2>>>31));a0^=dl;a1^=dh;a10^=dl;a11^=dh;a20^=dl;a21^=dh;a30^=dl;a31^=dh;a40^=dl;a41^=dh;
      dl=c0^((c4<<1)|(c5>>>31));dh=c1^((c5<<1)|(c4>>>31));a2^=dl;a3^=dh;a12^=dl;a13^=dh;a22^=dl;a23^=dh;a32^=dl;a33^=dh;a42^=dl;a43^=dh;
      dl=c2^((c6<<1)|(c7>>>31));dh=c3^((c7<<1)|(c6>>>31));a4^=dl;a5^=dh;a14^=dl;a15^=dh;a24^=dl;a25^=dh;a34^=dl;a35^=dh;a44^=dl;a45^=dh;
      dl=c4^((c8<<1)|(c9>>>31));dh=c5^((c9<<1)|(c8>>>31));a6^=dl;a7^=dh;a16^=dl;a17^=dh;a26^=dl;a27^=dh;a36^=dl;a37^=dh;a46^=dl;a47^=dh;
      dl=c6^((c0<<1)|(c1>>>31));dh=c7^((c1<<1)|(c0>>>31));a8^=dl;a9^=dh;a18^=dl;a19^=dh;a28^=dl;a29^=dh;a38^=dl;a39^=dh;a48^=dl;a49^=dh;
      b0=a0;b1=a1;
      b20=(a2<<1)|(a3>>>31);b21=(a3<<1)|(a2>>>31);
      b14=(a20<<3)|(a21>>>29);b15=(a21<<3)|(a20>>>29);
      b22=(a14<<6)|(a15>>>26);b23=(a15<<6)|(a14>>>26);
      b34=(a22<<10)|(a23>>>22);b35=(a23<<10)|(a22>>>22);
      b36=(a34<<15)|(a35>>>17);b37=(a35<<15)|(a34>>>17);
      b6=(a36<<21)|(a37>>>11);b7=(a37<<21)|(a36>>>11);
      b10=(a6<<28)|(a7>>>4);b11=(a7<<28)|(a6>>>4);
      b32=(a11<<4)|(a10>>>28);b33=(a10<<4)|(a11>>>28);
      b16=(a33<<13)|(a32>>>19);b17=(a32<<13)|(a33>>>19);
      b42=(a17<<23)|(a16>>>9);b43=(a16<<23)|(a17>>>9);
      b48=(a42<<2)|(a43>>>30);b49=(a43<<2)|(a42>>>30);
      b8=(a48<<14)|(a49>>>18);b9=(a49<<14)|(a48>>>18);
      b30=(a8<<27)|(a9>>>5);b31=(a9<<27)|(a8>>>5);
      b46=(a31<<9)|(a30>>>23);b47=(a30<<9)|(a31>>>23);
      b38=(a47<<24)|(a46>>>8);b39=(a46<<24)|(a47>>>8);
      b26=(a38<<8)|(a39>>>24);b27=(a39<<8)|(a38>>>24);
      b24=(a26<<25)|(a27>>>7);b25=(a27<<25)|(a26>>>7);
      b4=(a25<<11)|(a24>>>21);b5=(a24<<11)|(a25>>>21);
      b40=(a5<<30)|(a4>>>2);b41=(a4<<30)|(a5>>>2);
      b28=(a40<<18)|(a41>>>14);b29=(a41<<18)|(a40>>>14);
      b44=(a29<<7)|(a28>>>25);b45=(a28<<7)|(a29>>>25);
      b18=(a45<<29)|(a44>>>3);b19=(a44<<29)|(a45>>>3);
      b12=(a18<<20)|(a19>>>12);b13=(a19<<20)|(a18>>>12);
      b2=(a13<<12)|(a12>>>20);b3=(a12<<12)|(a13>>>20);
      a0=b0^(~b2&b4);a1=b1^(~b3&b5);
      a2=b2^(~b4&b6);a3=b3^(~b5&b7);
      a4=b4^(~b6&b8);a5=b5^(~b7&b9);
      a6=b6^(~b8&b0);a7=b7^(~b9&b1);
      a8=b8^(~b0&b2);a9=b9^(~b1&b3);
      a10=b10^(~b12&b14);a11=b11^(~b13&b15);
      a12=b12^(~b14&b16);a13=b13^(~b15&b17);
      a14=b14^(~b16&b18);a15=b15^(~b17&b19);
      a16=b16^(~b18&b10);a17=b17^(~b19&b11);
      a18=b18^(~b10&b12);a19=b19^(~b11&b13);
      a20=b20^(~b22&b24);a21=b21^(~b23&b25);
      a22=b22^(~b24&b26);a23=b23^(~b25&b27);
      a24=b24^(~b26&b28);a25=b25^(~b27&b29);
      a26=b26^(~b28&b20);a27=b27^(~b29&b21);
      a28=b28^(~b20&b22);a29=b29^(~b21&b23);
      a30=b30^(~b32&b34);a31=b31^(~b33&b35);
      a32=b32^(~b34&b36);a33=b33^(~b35&b37);
      a34=b34^(~b36&b38);a35=b35^(~b37&b39);
      a36=b36^(~b38&b30);a37=b37^(~b39&b31);
      a38=b38^(~b30&b32);a39=b39^(~b31&b33);
      a40=b40^(~b42&b44);a41=b41^(~b43&b45);
      a42=b42^(~b44&b46);a43=b43^(~b45&b47);
      a44=b44^(~b46&b48);a45=b45^(~b47&b49);
      a46=b46^(~b48&b40);a47=b47^(~b49&b41);
      a48=b48^(~b40&b42);a49=b49^(~b41&b43);
      a0^=RCF[r];a1^=RCF[r+1];
    }
    s[0]=a0;s[1]=a1;s[2]=a2;s[3]=a3;s[4]=a4;s[5]=a5;s[6]=a6;s[7]=a7;s[8]=a8;s[9]=a9;s[10]=a10;s[11]=a11;s[12]=a12;s[13]=a13;s[14]=a14;s[15]=a15;s[16]=a16;s[17]=a17;s[18]=a18;s[19]=a19;s[20]=a20;s[21]=a21;s[22]=a22;s[23]=a23;s[24]=a24;s[25]=a25;s[26]=a26;s[27]=a27;s[28]=a28;s[29]=a29;s[30]=a30;s[31]=a31;s[32]=a32;s[33]=a33;s[34]=a34;s[35]=a35;s[36]=a36;s[37]=a37;s[38]=a38;s[39]=a39;s[40]=a40;s[41]=a41;s[42]=a42;s[43]=a43;s[44]=a44;s[45]=a45;s[46]=a46;s[47]=a47;s[48]=a48;s[49]=a49;
  }

  function xorBlock(s, buf, off) {
    for (let i = 0; i < 17; i++) {
      const o = off + 8 * i;
      s[2 * i] ^= buf[o] | (buf[o + 1] << 8) | (buf[o + 2] << 16) | (buf[o + 3] << 24);
      s[2 * i + 1] ^= buf[o + 4] | (buf[o + 5] << 8) | (buf[o + 6] << 16) | (buf[o + 7] << 24);
    }
  }

  function stateBytes(s, out, len) {
    for (let i = 0; i < len; i++) {
      const w = s[i >> 2];
      out[i] = (w >>> (8 * (i & 3))) & 0xff;
    }
    return out;
  }

  // ---------------------------------------------------------------- TurboSHAKE256 (RFC 9861)
  class Ts {
    constructor(domain) {
      if (!(domain >= 0x01 && domain <= 0x7f)) throw new Error("domain byte out of range");
      this.st = new Int32Array(50);
      this.buf = new Uint8Array(RATE);
      this.pos = 0;
      this.domain = domain;
    }
    clone() {
      const c = new Ts(this.domain);
      c.st.set(this.st); c.buf.set(this.buf); c.pos = this.pos;
      return c;
    }
    absorb(data) {
      let off = 0, len = data.length;
      if (this.pos > 0) {
        const take = Math.min(RATE - this.pos, len);
        this.buf.set(data.subarray(0, take), this.pos);
        this.pos += take; off += take;
        if (this.pos === RATE) {
          xorBlock(this.st, this.buf, 0);
          keccakP12(this.st);
          this.pos = 0;
        }
      }
      while (off + RATE <= len) {
        xorBlock(this.st, data, off);
        keccakP12(this.st);
        off += RATE;
      }
      if (off < len) {
        const rem = len - off;
        this.buf.set(data.subarray(off, len), 0);
        this.pos = rem;
      }
      return this;
    }
    absorbU32(x) {
      return this.absorb(new Uint8Array([x & 0xff, (x >>> 8) & 0xff, (x >>> 16) & 0xff, (x >>> 24) & 0xff]));
    }
    absorbU64(x) {
      return this.absorb(u64le(BigInt(x)));
    }
    finalize() {
      this.buf.fill(0, this.pos);
      this.buf[this.pos] ^= this.domain;
      this.buf[RATE - 1] ^= 0x80;
      xorBlock(this.st, this.buf, 0);
      keccakP12(this.st);
    }
    digest() {
      this.finalize();
      return stateBytes(this.st, new Uint8Array(32), 32);
    }
    reader() {
      this.finalize();
      return new FieldStream(this.st);
    }
  }

  class FieldStream {
    constructor(st) {
      this.st = st;
      this.buf = stateBytes(st, new Uint8Array(RATE), RATE);
      this.pos = 0;
    }
    nextByte() {
      if (this.pos === RATE) {
        keccakP12(this.st);
        stateBytes(this.st, this.buf, RATE);
        this.pos = 0;
      }
      return this.buf[this.pos++];
    }
    fillMod(out, p) {
      let n = 0;
      const len = out.length;
      while (n < len) {
        if (this.pos === RATE) { keccakP12(this.st); stateBytes(this.st, this.buf, RATE); this.pos = 0; }
        const b = this.buf[this.pos++];
        if (b < p) out[n++] = b;
      }
      return out;
    }
    skipMod(count, p) {
      while (count > 0) {
        if (this.pos === RATE) { keccakP12(this.st); stateBytes(this.st, this.buf, RATE); this.pos = 0; }
        if (this.buf[this.pos++] < p) count--;
      }
    }
    nextMod(p) {
      for (;;) {
        const b = this.nextByte();
        if (b < p) return b;
      }
    }
    nextBelow61(q) {
      for (;;) {
        let lo, hi;
        if (this.pos + 8 <= RATE) {
          const b = this.buf, o = this.pos;
          lo = b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24);
          hi = b[o + 4] | (b[o + 5] << 8) | (b[o + 6] << 16) | (b[o + 7] << 24);
          this.pos += 8;
        } else {
          lo = 0; hi = 0;
          for (let i = 0; i < 4; i++) lo |= this.nextByte() << (8 * i);
          for (let i = 0; i < 4; i++) hi |= this.nextByte() << (8 * i);
        }
        lo >>>= 0;
        hi = (hi >>> 0) & 0x1fffffff;
        if (hi < q.hi || (hi === q.hi && lo < q.lo)) return [lo, hi];
      }
    }
  }

  function u64le(v) {
    const out = new Uint8Array(8);
    let x = BigInt.asUintN(64, v);
    for (let i = 0; i < 8; i++) { out[i] = Number(x & 0xffn); x >>= 8n; }
    return out;
  }
  function leU64(b, off) {
    let v = 0n;
    for (let i = 7; i >= 0; i--) v = (v << 8n) | BigInt(b[off + i]);
    return v;
  }
  function hex(b) {
    let s = "";
    for (const x of b) s += x.toString(16).padStart(2, "0");
    return s;
  }
  function unhex(s) {
    if (s.length % 2) throw new Error("odd hex");
    const out = new Uint8Array(s.length / 2);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(s.substr(2 * i, 2), 16);
    return out;
  }
  function unb64(s) {
    if (typeof atob === "function") {
      const bin = atob(s);
      const out = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
      return out;
    }
    return new Uint8Array(Buffer.from(s, "base64"));
  }
  function unpackI40Le(raw) {
    const n = raw.length / 5;
    const out = new Float64Array(n);
    for (let i = 0, o = 0; i < n; i++, o += 5) {
      const lo = (raw[o] | (raw[o + 1] << 8) | (raw[o + 2] << 16) | (raw[o + 3] << 24)) >>> 0;
      const hi = raw[o + 4] >= 128 ? raw[o + 4] - 256 : raw[o + 4];
      out[i] = hi * 4294967296 + lo;
    }
    return out;
  }
  function splitPath(flat) {
    if (flat.length % 32) throw new Error("bad Merkle path length");
    const out = [];
    for (let o = 0; o < flat.length; o += 32) out.push(flat.slice(o, o + 32));
    return out;
  }
  function bytesEq(a, b) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
    return true;
  }
  const enc = (s) => new TextEncoder().encode(s);

  // ---------------------------------------------------------------- domain separation (xof::ds)
  const DS = { LEAF: 0x10, NODE: 0x11, NOISE: 0x12, TICKET: 0x13, FREIVALDS: 0x14, SEED: 0x17 };
  const SUB_R = 16;
  const KIND = { EL: 0, ER: 1, FL: 2, FR: 3 };

  function nodeHash(l, r) {
    return new Ts(DS.NODE).absorb(l).absorb(r).digest();
  }
  function merkleRoot(leaf, idx, path) {
    let acc = leaf;
    for (const sib of path) {
      acc = (idx & 1) === 0 ? nodeHash(acc, sib) : nodeHash(sib, acc);
      idx = Math.floor(idx / 2);
    }
    return { root: acc, idxLeft: idx };
  }
  function stripLeafHash(which, t, b0, b1, sub, data) {
    return new Ts(DS.LEAF).absorb(new Uint8Array([which, t, sub])).absorbU32(b0).absorbU32(b1).absorb(data).digest();
  }

  // ---------------------------------------------------------------- PTQ1_0-native weight binding & admissibility
  const PTQ1_TILE = 128;
  const PTQ1_BLOCK_BYTES = 28;
  const RANK_SLACK = 1;
  const KRON_MIN_RANK = 12;
  const PW3 = [1, 3, 9, 27, 81];

  function ptq1Trit(blk, off, e) {
    let b, n;
    if (e < 80) { b = blk[off + (e & 15)]; n = e >> 4; }
    else if (e < 120) { b = blk[off + 16 + ((e - 80) & 7)]; n = (e - 80) >> 3; }
    else { b = blk[off + 24 + ((e - 120) & 1)]; n = (e - 120) >> 1; }
    const q = (b * PW3[n]) & 255;
    return ((q * 3) >> 8) - 1;
  }

  function ptq1Pack(d0, d1, d2, d3, d4) {
    const v = (((((d0 + 1) * 3 + (d1 + 1)) * 3 + (d2 + 1)) * 3 + (d3 + 1)) * 3 + (d4 + 1));
    return Math.floor((v * 256 + 242) / 243) & 0xff;
  }

  /** Exact port of `vulkan_miner::ptq1_0_encode`: 128 trits + fp16 scale -> 28-byte PTQ1_0 block. */
  function ptq1EncodeBlock(trits, dF16) {
    const blk = new Uint8Array(PTQ1_BLOCK_BYTES);
    for (let m = 0; m < 16; m++) {
      blk[m] = ptq1Pack(trits[m], trits[m + 16], trits[m + 32], trits[m + 48], trits[m + 64]);
    }
    for (let m = 0; m < 8; m++) {
      blk[16 + m] = ptq1Pack(trits[80 + m], trits[88 + m], trits[96 + m], trits[104 + m], trits[112 + m]);
    }
    for (let h = 0; h < 2; h++) {
      blk[24 + h] = ptq1Pack(trits[120 + h], trits[122 + h], trits[124 + h], trits[126 + h], -1);
    }
    blk[26] = dF16 & 0xff;
    blk[27] = (dF16 >>> 8) & 0xff;
    return blk;
  }

  /** Decode a column-major `PTQ1_0` weight slice `(k x n)` into row-major `Int8Array(k * n)`. */
  function decodePtq1SliceInt8(blocks, q, k, n) {
    const kt = k / PTQ1_TILE;
    const out = new Int8Array(k * n);
    for (let col = 0; col < n; col++) {
      for (let bl = 0; bl < kt; bl++) {
        const idx = col * kt + bl;
        const bo = idx * PTQ1_BLOCK_BYTES;
        const sc = q[idx] > 127 ? q[idx] - 256 : q[idx];
        const r0 = bl * PTQ1_TILE;
        for (let e = 0; e < PTQ1_TILE; e++) {
          out[(r0 + e) * n + col] = ptq1Trit(blocks, bo, e) * sc;
        }
      }
    }
    return out;
  }

  function ptq1BlockLeafHash(bl, bj, blocks, q) {
    if (blocks.length !== PTQ1_TILE * PTQ1_BLOCK_BYTES || q.length !== PTQ1_TILE) throw new Error("bad PTQ1_0 block size");
    const qb = new Uint8Array(PTQ1_TILE);
    for (let c = 0; c < PTQ1_TILE; c++) qb[c] = q[c] & 0xff;
    return new Ts(DS.LEAF).absorb(new Uint8Array([0x50])).absorbU32(bl).absorbU32(bj).absorb(blocks).absorb(qb).digest();
  }

  function decodePtq1BlockModP(blocks, q, p) {
    const out = new Uint8Array(PTQ1_TILE * PTQ1_TILE);
    for (let col = 0; col < PTQ1_TILE; col++) {
      const bo = col * PTQ1_BLOCK_BYTES;
      const sc = q[col] > 127 ? q[col] - 256 : q[col];
      const pos = ((sc % p) + p) % p;
      const neg = (p - pos) % p;
      for (let row = 0; row < PTQ1_TILE; row++) {
        const t = ptq1Trit(blocks, bo, row);
        out[row * PTQ1_TILE + col] = t === 0 ? 0 : (t > 0 ? pos : neg);
      }
    }
    return out;
  }

  const INV_CACHE = new Map();
  function invTable(p) {
    let inv = INV_CACHE.get(p);
    if (inv) return inv;
    inv = new Int32Array(p);
    for (let a = 1; a < p; a++) {
      let r = 1, b = a, e = p - 2;
      while (e > 0) { if (e & 1) r = (r * b) % p; b = (b * b) % p; e >>= 1; }
      inv[a] = r;
    }
    INV_CACHE.set(p, inv);
    return inv;
  }

  /** Fast upper-triangular GF(p) rank with lazy Int32 accumulation (max entry < r*p^2 < 2^23 << 2^31). */
  function rankModP(m, r, p) {
    const inv = invTable(p);
    const a = new Int32Array(r * r);
    for (let i = 0; i < r * r; i++) a[i] = m[i] % p;
    let rank = 0;
    for (let col = 0; col < r; col++) {
      let piv = -1;
      for (let row = rank; row < r; row++) {
        const v = a[row * r + col] % p;
        a[row * r + col] = v;
        if (v !== 0) { piv = row; break; }
      }
      if (piv < 0) continue;
      const po = rank * r;
      if (piv !== rank) {
        const so = piv * r;
        for (let k = col; k < r; k++) {
          const tmp = a[so + k]; a[so + k] = a[po + k]; a[po + k] = tmp;
        }
      }
      for (let k = col; k < r; k++) a[po + k] %= p;
      const pinv = inv[a[po + col]];
      for (let row = rank + 1; row < r; row++) {
        const ro = row * r;
        const v = a[ro + col] % p;
        if (v === 0) { a[ro + col] = 0; continue; }
        const f = p - ((v * pinv) % p);
        a[ro + col] = 0;
        for (let k = col + 1; k < r; k++) a[ro + k] = (a[ro + k] + Math.imul(f, a[po + k])) | 0;
      }
      rank++;
    }
    return rank;
  }

  function blockAdmissible(block, r, p) {
    if (r < 16 || r % 4 !== 0 || block.length !== r * r) return { ok: false, reason: "bad block dims" };
    const full = rankModP(block, r, p);
    if (full < r - RANK_SLACK) return { ok: false, reason: `full rank ${full}/${r} < ${r - RANK_SLACK}`, full };
    const sub = r >> 2;
    const offMin = (3 * sub) >> 2;
    const sb = new Uint8Array(sub * sub);
    let minOff = sub;
    let worstPair = null;
    for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) {
      if (a === b) continue;
      for (let row = 0; row < sub; row++) sb.set(block.subarray((a * sub + row) * r + b * sub, (a * sub + row) * r + b * sub + sub), row * sub);
      const rk = rankModP(sb, sub, p);
      if (rk < minOff) { minOff = rk; worstPair = [a, b]; }
    }
    if (minOff < offMin) {
      return { ok: false, code: "off-diagonal", reason: `off-diag 32×32 (${worstPair[0]},${worstPair[1]}) rank ${minOff}/${sub} < ${offMin} (full=${full}/${r})`, full, minOff };
    }
    const rng = new Ts(DS.LEAF).absorb(enc("dark-pouw/kron-projection/v1")).absorbU32(r).absorbU32(p).absorb(block).reader();
    const halves = [new Uint8Array(256), new Uint8Array(256)];
    for (let c = 0; c < sub; c++) for (let d = 0; d < sub; d++) {
      const row = Uint8Array.from({length: 16}, () => rng.nextMod(p));
      const half = halves[(c * sub + d) % 2];
      for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) {
        const w = block[(a * sub + c) * r + b * sub + d];
        const offset = (4 * a + b) * 16;
        for (let j = 0; j < 16; j++) half[offset+j] = (half[offset+j] + w * row[j]) % p;
      }
    }
    const kmat = halves[0].map((x,i) => (x + halves[1][i]) % p);
    const kron = rankModP(kmat, 16, p);
    const supported = sub * sub >= 32 ? Math.min(...halves.map(m => rankModP(m, 16, p))) : kron;
    if (Math.min(kron, supported) < KRON_MIN_RANK) {
      return { ok: false, code: "kronecker", reason: `Kronecker 16×16 rank ${kron}/16 (half ${supported}) below ${KRON_MIN_RANK} (full=${full}/${r}, min_off32=${minOff}/${sub})`, full, minOff, kron };
    }
    return { ok: true, full, minOff, kron };
  }

  function verifyPtq1Opening(pf, d, p, reg, opening) {
    if (d.r !== PTQ1_TILE || d.k !== reg.k || d.n !== reg.n) return { ok: false, detail: "registered dims mismatch" };
    if (!opening || opening.blocks.length !== PTQ1_TILE * PTQ1_BLOCK_BYTES || opening.q.length !== PTQ1_TILE) {
      return { ok: false, detail: "bad PTQ1_0 opening size" };
    }
    const depth = Math.ceil(Math.log2((reg.k / PTQ1_TILE) * (reg.n / PTQ1_TILE)));
    if (opening.path.length !== depth) return { ok: false, detail: "PTQ1 path depth differs from registry shape" };
    const leafIdx = pf.l * (reg.n / PTQ1_TILE) + pf.j;
    const leaf = ptq1BlockLeafHash(pf.l, pf.j, opening.blocks, opening.q);
    const { root: got, idxLeft } = merkleRoot(leaf, leafIdx, opening.path);
    if (idxLeft !== 0 || !bytesEq(got, reg.root)) {
      return { ok: false, reason: "registered-root", detail: `PTQ1_0 block (${pf.l},${pf.j}) Merkle root 0x${hex(got).slice(0, 16)}… ≠ registered root 0x${hex(reg.root).slice(0, 16)}…` };
    }
    const block = decodePtq1BlockModP(opening.blocks, opening.q, p);
    let mismatches = 0;
    for (let row = 0; row < PTQ1_TILE; row++) {
      const off = row * PTQ1_TILE + pf.sv * SUB_R;
      for (let v = 0; v < SUB_R; v++) {
        if (block[off + v] !== pf.b_strip[row * SUB_R + v]) mismatches++;
      }
    }
    if (mismatches > 0) {
      return { ok: false, reason: "strip-mismatch", detail: `decoded PTQ1_0 strip sv=${pf.sv} differs from pf.b_strip in ${mismatches}/2048 bytes (stacked-H / unbound weight!)` };
    }
    const bytes = opening.blocks.length + opening.q.length + 32 * opening.path.length;
    return { ok: true, block, detail: `block (${pf.l},${pf.j}) leaf #${leafIdx}, depth ${opening.path.length}, ${bytes} B opening → registered root 0x${hex(reg.root).slice(0, 16)}…; 2048/2048 strip bytes match` };
  }

  function verifyRegisteredPtq1(pf, d, p, reg, opening) {
    const op = verifyPtq1Opening(pf, d, p, reg, opening);
    if (!op.ok) return op;
    const adm = blockAdmissible(op.block, PTQ1_TILE, p);
    if (!adm.ok) return { ok: false, detail: `block inadmissible: ${adm.reason}` };
    return { ok: true, detail: `PTQ1_0 block (${pf.l},${pf.j}) verified: full=${adm.full}/128, min_off32=${adm.minOff}/32, kron16=${adm.kron}/16`, adm };
  }

  // ---------------------------------------------------------------- strict deterministic CBOR (cbor.rs)
  function cborDecode(src) {
    let pos = 0;
    function head() {
      if (pos >= src.length) throw new Error("CBOR: unexpected EOF");
      const b0 = src[pos++], major = b0 >> 5, ai = b0 & 0x1f;
      let val;
      if (ai < 24) val = ai;
      else if (ai === 24) { val = src[pos++]; if (val < 24) throw new Error("CBOR: non-minimal integer"); }
      else if (ai === 25) { val = (src[pos] << 8) | src[pos + 1]; pos += 2; if (val <= 0xff) throw new Error("CBOR: non-minimal integer"); }
      else if (ai === 26) { val = ((src[pos] << 24) | (src[pos + 1] << 16) | (src[pos + 2] << 8) | src[pos + 3]) >>> 0; pos += 4; if (val <= 0xffff) throw new Error("CBOR: non-minimal integer"); }
      else if (ai === 27) { throw new Error("CBOR: 64-bit lengths not used by this schema"); }
      else if (ai === 31) throw new Error("CBOR: indefinite length forbidden");
      else throw new Error("CBOR: invalid additional info " + ai);
      if (pos > src.length) throw new Error("CBOR: unexpected EOF");
      return [major, val];
    }
    function item() {
      const start = pos;
      const [major, val] = head();
      switch (major) {
        case 0: return { t: "uint", v: val };
        case 2: {
          if (pos + val > src.length) throw new Error("CBOR: unexpected EOF");
          const v = src.subarray(pos, pos + val); pos += val;
          return { t: "bytes", v, at: [pos - val, pos] };
        }
        case 3: {
          if (pos + val > src.length) throw new Error("CBOR: unexpected EOF");
          const v = new TextDecoder("utf-8", { fatal: true }).decode(src.subarray(pos, pos + val)); pos += val;
          return { t: "text", v };
        }
        case 4: {
          const items = [];
          for (let i = 0; i < val; i++) items.push(item());
          return { t: "array", v: items };
        }
        case 5: {
          const entries = [];
          let prev = null;
          for (let i = 0; i < val; i++) {
            const ks = pos;
            const k = item();
            const kb = src.subarray(ks, pos);
            if (prev && cmpBytes(prev, kb) >= 0) throw new Error("CBOR: unsorted or duplicate map keys");
            prev = kb;
            entries.push([k, item()]);
          }
          return { t: "map", v: entries };
        }
        default: throw new Error("CBOR: unsupported major type " + major + " at " + start);
      }
    }
    const v = item();
    if (pos !== src.length) throw new Error("CBOR: trailing bytes");
    return v;
  }
  function cmpBytes(a, b) {
    const n = Math.min(a.length, b.length);
    for (let i = 0; i < n; i++) if (a[i] !== b[i]) return a[i] - b[i];
    return a.length - b.length;
  }

  function decodeProof(cbor) {
    const root = cborDecode(cbor);
    if (root.t !== "map") throw new Error("schema: root must be map");
    if (root.v.length !== 7) throw new Error("schema: unexpected key set");
    const get = (k) => {
      const e = root.v.find(([ek]) => ek.t === "text" && ek.v === k);
      if (!e) throw new Error("schema: missing key " + k);
      return e[1];
    };
    const ver = get("v");
    if (ver.t !== "uint" || ver.v !== 2) throw new Error("schema: unsupported version");
    const idx = get("idx");
    if (idx.t !== "array" || idx.v.length !== 6 || idx.v.some((x) => x.t !== "uint")) throw new Error("schema: idx");
    const [t, i, l, j, su, sv] = idx.v.map((x) => x.v);
    if (t > 0xffff || i > 0xffff || l > 0xffff || j > 0xffff || su > 0xff || sv > 0xff) throw new Error("schema: idx range");
    const bytesOf = (k) => { const v = get(k); if (v.t !== "bytes") throw new Error("schema: " + k); return v.v; };
    const m = bytesOf("m");
    if (m.length !== 256) throw new Error("schema: m len");
    const path = (k) => splitPath(bytesOf(k));
    const proof = {
      t, i, l, j, su, sv,
      m_sub: m.slice(), a_strip: bytesOf("a").slice(), b_strip: bytesOf("b").slice(),
      a_path: path("pa"), b_path: path("pb"),
    };
    const sizes = { m_sub: 256, a_strip: proof.a_strip.length, b_strip: proof.b_strip.length, a_path: 32 * proof.a_path.length, b_path: 32 * proof.b_path.length };
    sizes.cbor_framing = cbor.length - Object.values(sizes).reduce((a, b) => a + b, 0);
    sizes.total = cbor.length;
    return { proof, sizes };
  }

  // ---------------------------------------------------------------- GF(p) noise, GL_r test
  function isInvertible(m, r, p, inv) {
    const a = new Int32Array(m);
    for (let col = 0; col < r; col++) {
      let piv = -1;
      for (let row = col; row < r; row++) if (a[row * r + col] % p !== 0) { piv = row; break; }
      if (piv < 0) return false;
      const co = col * r;
      if (piv !== col) {
        const po = piv * r;
        for (let k = col; k < r; k++) { const tmp = a[po + k]; a[po + k] = a[co + k]; a[co + k] = tmp; }
      }
      for (let k = col; k < r; k++) a[co + k] %= p;
      const pinv = inv[a[co + col]];
      for (let row = col + 1; row < r; row++) {
        const ro = row * r;
        const e = a[ro + col] % p;
        if (e === 0) continue;
        const f = p - ((e * pinv) % p);
        for (let k = col + 1; k < r; k++) a[ro + k] = (a[ro + k] + Math.imul(f, a[co + k])) | 0;
        a[ro + col] = 0;
      }
    }
    return true;
  }
  function noiseHasher(h, t, kind, idx, attempt) {
    const x = new Ts(DS.NOISE);
    x.absorb(h.sigma).absorbU64(h.eta).absorb(h.root);
    x.absorb(new Uint8Array([t, kind])).absorbU32(idx).absorbU32(attempt);
    return x.reader();
  }
  function noiseBlock(h, t, kind, idx, p, r, inv, stats) {
    const needUnit = kind === KIND.ER || kind === KIND.FL;
    for (let attempt = 0; ; attempt++) {
      const st = noiseHasher(h, t, kind, idx, attempt);
      const blk = st.fillMod(new Int32Array(r * r), p);
      if (!needUnit || isInvertible(blk, r, p, inv)) { if (stats) stats.attempts.push(attempt + 1); return blk; }
    }
  }
  function noiseElSubrows(h, t, i, su, r, p) {
    const st = noiseHasher(h, t, KIND.EL, i, 0);
    st.skipMod(su * SUB_R * r, p);
    return st.fillMod(new Int32Array(SUB_R * r), p);
  }
  function noiseFrSubcols(h, t, j, sv, r, p) {
    const st = noiseHasher(h, t, KIND.FR, j, 0);
    const out = new Int32Array(r * SUB_R);
    const c0 = sv * SUB_R;
    for (let row = 0; row < r; row++) {
      st.skipMod(c0, p);
      st.fillMod(out.subarray(row * SUB_R, (row + 1) * SUB_R), p);
      st.skipMod(r - c0 - SUB_R, p);
    }
    return out;
  }
  /** 16x16 sub-tile of (A_strip + EL_sub ER)(B_strip + FL FR_sub) mod p, cache-friendly i-k-j order. */
  function noisedSubtile(h, pf, r, p, a_strip, b_strip, stats) {
    const inv = invTable(p);
    const el = noiseElSubrows(h, pf.t, pf.i, pf.su, r, p);
    const er = noiseBlock(h, pf.t, KIND.ER, pf.l, p, r, inv, stats);
    const fl = noiseBlock(h, pf.t, KIND.FL, pf.l, p, r, inv, stats);
    const fr = noiseFrSubcols(h, pf.t, pf.j, pf.sv, r, p);
    const ta = new Int32Array(SUB_R * r), tb = new Int32Array(r * SUB_R);
    for (let i = 0; i < SUB_R * r; i++) ta[i] = a_strip[i];
    for (let u = 0; u < SUB_R; u++) {
      const uo = u * r;
      for (let z = 0; z < r; z++) {
        const e = el[uo + z];
        if (e === 0) continue;
        const zo = z * r;
        for (let k = 0; k < r; k++) ta[uo + k] = (ta[uo + k] + Math.imul(e, er[zo + k])) | 0;
      }
      for (let k = 0; k < r; k++) ta[uo + k] %= p;
    }
    for (let i = 0; i < r * SUB_R; i++) tb[i] = b_strip[i];
    for (let k = 0; k < r; k++) {
      const ko = k * r, bo = k * SUB_R;
      for (let z = 0; z < r; z++) {
        const f = fl[ko + z];
        if (f === 0) continue;
        const zo = z * SUB_R;
        for (let v = 0; v < SUB_R; v++) tb[bo + v] = (tb[bo + v] + Math.imul(f, fr[zo + v])) | 0;
      }
      for (let v = 0; v < SUB_R; v++) tb[bo + v] %= p;
    }
    const out = new Uint8Array(256);
    for (let u = 0; u < SUB_R; u++) {
      const uo = u * r, oo = u * SUB_R;
      for (let v = 0; v < SUB_R; v++) {
        let s = 0;
        for (let k = 0; k < r; k++) s += ta[uo + k] * tb[k * SUB_R + v];
        out[oo + v] = s % p;
      }
    }
    return out;
  }
  function bareSubtile(r, p, a_strip, b_strip) {
    const out = new Uint8Array(256);
    for (let u = 0; u < SUB_R; u++) for (let v = 0; v < SUB_R; v++) {
      let s = 0;
      for (let k = 0; k < r; k++) s += a_strip[u * r + k] * b_strip[k * SUB_R + v];
      out[u * SUB_R + v] = s % p;
    }
    return out;
  }

  // ---------------------------------------------------------------- tickets
  function ratePrefix(h) {
    const b = new Uint8Array(RATE);
    b.set(h.sigma, 0); b.set(u64le(BigInt(h.eta)), 32); b.set(h.root, 40);
    return b;
  }
  function ticketTail(pf, sub) {
    const out = new Uint8Array(10 + 256);
    const put16 = (o, v) => { out[o] = v & 0xff; out[o + 1] = (v >>> 8) & 0xff; };
    put16(0, pf.t); put16(2, pf.i); put16(4, pf.l); put16(6, pf.j);
    out[8] = pf.su; out[9] = pf.sv; out.set(sub, 10);
    return out;
  }
  function ticketMidstate(h) {
    return new Ts(DS.TICKET).absorb(ratePrefix(h));
  }
  function ticketFrom(mid, pf, sub) {
    return leU64(mid.clone().absorb(ticketTail(pf, sub)).digest(), 0);
  }

  // ---------------------------------------------------------------- 61-bit moduli
  const P61 = (1n << 61n) - (1n << 54n) + 1n;
  const M61 = (1n << 61n) - 1n;
  const Q61 = {
    p61: { big: P61, hi: Number(P61 >> 32n), lo: Number(P61 & 0xffffffffn) },
    m61: { big: M61, hi: Number(M61 >> 32n), lo: Number(M61 & 0xffffffffn) },
  };
  function modq(v, q) {
    const r = v % q;
    return r < 0n ? r + q : r;
  }

  // ---------------------------------------------------------------- settlement (settle_q5_lift v2)
  const PRIMES5 = [251, 241, 239, 233, 229];
  const Q5 = 251n * 241n * 239n * 233n * 229n;
  const H5 = (Q5 - 1n) / 2n;

  function colL1Max(w, k, n) {
    const l1 = new Float64Array(n);
    for (let kk = 0; kk < k; kk++) {
      const row = kk * n;
      for (let j = 0; j < n; j++) {
        const v = w[row + j];
        l1[j] += v < 0 ? -v : v;
      }
    }
    let m = 0;
    for (let j = 0; j < n; j++) if (l1[j] > m) m = l1[j];
    return m;
  }

  const OPERAND_LEAF_ENTRIES = 65536;
  const TAG_OPERAND_LEAF = enc("dark-pouw/operand-leaf/v1");
  const TAG_OPERAND = enc("dark-pouw/operand/v1");
  const TAG_SETTLE_V2 = enc("dark-pouw/q5-lift-settlement/v2");

  function operandWidth(absMax) {
    const bits = absMax === 0n ? 0 : absMax.toString(2).length;
    return Math.min(8, Math.ceil((bits + 1) / 8));
  }
  function operandDigest(tag, vals, rows, cols, width) {
    if (width > 6) throw new Error("operand width above 6 bytes is not exact in float64");
    const leaves = [];
    for (let lo = 0, li = 0; lo < vals.length; lo += OPERAND_LEAF_ENTRIES, li++) {
      const hi = Math.min(vals.length, lo + OPERAND_LEAF_ENTRIES);
      const count = hi - lo;
      let buf;
      if (width === 1 && vals instanceof Int8Array) {
        buf = new Uint8Array(vals.buffer, vals.byteOffset + lo, count);
      } else if (width === 1) {
        buf = new Uint8Array(count);
        for (let q = 0; q < count; q++) buf[q] = vals[lo + q] & 0xff;
      } else if (width === 5) {
        buf = new Uint8Array(count * 5);
        for (let q = 0, p = 0; q < count; q++, p += 5) {
          const v = vals[lo + q];
          const hiB = Math.floor(v / 4294967296);
          const loW = (v - hiB * 4294967296) >>> 0;
          buf[p] = loW & 0xff;
          buf[p + 1] = (loW >>> 8) & 0xff;
          buf[p + 2] = (loW >>> 16) & 0xff;
          buf[p + 3] = (loW >>> 24) & 0xff;
          buf[p + 4] = hiB & 0xff;
        }
      } else {
        const span = 2 ** (8 * width);
        buf = new Uint8Array(count * width);
        for (let q = lo; q < hi; q++) {
          let u = vals[q] < 0 ? vals[q] + span : vals[q];
          for (let b = 0; b < width; b++) { buf[(q - lo) * width + b] = u % 256; u = Math.floor(u / 256); }
        }
      }
      leaves.push(new Ts(DS.FREIVALDS).absorb(TAG_OPERAND_LEAF).absorb(new Uint8Array([tag])).absorbU64(li).absorb(buf).digest());
    }
    const h = new Ts(DS.FREIVALDS).absorb(TAG_OPERAND).absorb(new Uint8Array([tag, width])).absorbU64(rows).absorbU64(cols);
    for (const d of leaves) h.absorb(d);
    return h.digest();
  }

  function settleQ5Lift(bc, w, y5, z, t, k, n, root) {
    const tm = {};
    let t0 = now();
    if (![t,k,n].every(v => Number.isSafeInteger(v) && v > 0)) return { ok: false, reason: "invalid dimensions" };
    if (bc.length !== t * k || y5.length !== t * n || z.length !== t * n || w.length !== k * n) return { ok: false, reason: "shape mismatch" };
    for (let q = 0; q < w.length; q++) if (!Number.isInteger(w[q]) || Math.abs(w[q]) > 127) return { ok: false, reason: "weight outside signed PTQ1 range" };
    const H5n = Number(H5);
    for (let q = 0; q < bc.length; q++) { const v = bc[q]; if (!Number.isSafeInteger(v) || Math.abs(v) > H5n) return { ok: false, reason: "|B_c| exceeds (Q5-1)/2" }; }
    for (let q = 0; q < y5.length; q++) { const v = y5[q]; if (!Number.isSafeInteger(v) || Math.abs(v) > H5n) return { ok: false, reason: "|Y5| exceeds (Q5-1)/2" }; }
    const l1 = BigInt(colL1Max(w, k, n));
    const zMax = (H5 * (l1 + 1n)) / Q5 + 1n;
    const zMaxN = Number(zMax);
    for (let q = 0; q < z.length; q++) { const v = z[q]; if (!Number.isSafeInteger(v) || v > 2147483647 || v < -2147483648 || Math.abs(v) > zMaxN) return { ok: false, reason: "|Z| exceeds z_max = " + zMax }; }
    const total = H5 * l1 + H5 + Q5 * zMax;
    if (2n * total >= P61 * M61) return { ok: false, reason: "bound exceeds p61*M61/2" };
    tm.range = now() - t0;

    t0 = now();
    const aDigest = operandDigest(0x41, bc, t, k, operandWidth(H5));
    const wDigest = operandDigest(0x57, w, k, n, 1);
    const h = new Ts(DS.FREIVALDS);
    h.absorb(TAG_SETTLE_V2).absorb(root).absorb(aDigest).absorb(wDigest);
    h.absorbU64(t).absorbU64(k).absorbU64(n).absorbU64(Q5).absorbU64(zMax);
    const claim = new Uint8Array(12 * t * n);
    const dv = new DataView(claim.buffer);
    for (let q = 0; q < t * n; q++) {
      const hiw = Math.floor(y5[q] / 4294967296);
      dv.setUint32(12 * q, y5[q] - hiw * 4294967296, true);
      dv.setUint32(12 * q + 4, hiw >>> 0, true);
      dv.setInt32(12 * q + 8, z[q], true);
    }
    h.absorb(claim);
    const rd = h.reader();
    const LEGS = 8;
    const mods = [Q61.p61, Q61.p61, Q61.p61, Q61.p61, Q61.p61, Q61.m61, Q61.m61, Q61.m61];
    const v = new BigUint64Array(n * LEGS);
    const v2 = new Float64Array(n * LEGS * 2);
    const draw = (j, leg, q) => {
      const lohi = rd.nextBelow61(q);
      v[j * LEGS + leg] = (BigInt(lohi[1]) << 32n) | BigInt(lohi[0]);
      v2[(j * LEGS + leg) * 2] = lohi[0] & 0x7fffffff;
      v2[(j * LEGS + leg) * 2 + 1] = (lohi[0] >>> 31) + lohi[1] * 2;
    };
    for (let j = 0; j < n; j++) for (let leg = 0; leg < 5; leg++) draw(j, leg, Q61.p61);
    for (let j = 0; j < n; j++) for (let leg = 5; leg < 8; leg++) draw(j, leg, Q61.m61);
    tm.probes = now() - t0;

    t0 = now();
    const wv = new BigUint64Array(k * LEGS);
    // Each signed partial has absolute value below 2^14 * 127 * 2^31 < 2^52.
    // Combine chunks and shift the upper limbs using exact integer arithmetic.
    const chunkSize = 16384;
    const acc = new Float64Array(LEGS * 2);
    for (let kk = 0; kk < k; kk++) {
      const sums = Array(LEGS).fill(0n);
      for (let first = 0; first < n; first += chunkSize) {
        acc.fill(0);
        const end = Math.min(n, first + chunkSize);
        for (let j = first; j < end; j++) {
          const weight = w[kk * n + j];
          if (weight === 0) continue;
          for (let i = 0; i < acc.length; i++) acc[i] += weight * v2[j * acc.length + i];
        }
        for (let leg = 0; leg < LEGS; leg++)
          sums[leg] += BigInt(acc[2 * leg]) + (BigInt(acc[2 * leg + 1]) << 31n);
      }
      for (let leg = 0; leg < LEGS; leg++) wv[kk * LEGS + leg] = modq(sums[leg], mods[leg].big);
    }
    tm.w_times_v = now() - t0;

    t0 = now();
    const badRows = { p61: [], m61: [] };
    for (let tt = 0; tt < t; tt++) {
      const lhs = Array(LEGS).fill(0n), rhs = Array(LEGS).fill(0n);
      for (let kk = 0; kk < k; kk++) {
        const b = BigInt(bc[tt * k + kk]);
        if (b === 0n) continue;
        for (let leg = 0; leg < LEGS; leg++)
          lhs[leg] += b * wv[kk * LEGS + leg];
      }
      for (let j = 0; j < n; j++) {
        const index = tt * n + j;
        const x = BigInt(y5[index]) + Q5 * BigInt(z[index]);
        if (x === 0n) continue;
        for (let leg = 0; leg < LEGS; leg++)
          rhs[leg] += x * v[j * LEGS + leg];
      }
      let okP = true, okM = true;
      for (let leg = 0; leg < LEGS; leg++) {
        const q = mods[leg].big;
        if (modq(lhs[leg], q) !== modq(rhs[leg], q)) {
          if (leg < 5) okP = false; else okM = false;
        }
      }
      if (!okP) badRows.p61.push(tt);
      if (!okM) badRows.m61.push(tt);
    }
    tm.rows = now() - t0;
    const ok = badRows.p61.length === 0 && badRows.m61.length === 0;
    return { ok, reason: ok ? null : "Freivalds", badRows, zMax, colL1: l1, timings: tm };
  }

  // ---------------------------------------------------------------- the full public check
  function now() {
    return typeof performance !== "undefined" ? performance.now() : Date.now();
  }

  function loadOpening(raw) {
    if (!raw) return null;
    const qRaw = unb64(raw.q_b64);
    return {
      blocks: unb64(raw.blocks_b64),
      q: new Int8Array(qRaw.buffer, qRaw.byteOffset, qRaw.length).slice(),
      path: splitPath(unb64(raw.path_b64)),
      bytes: raw.bytes,
    };
  }

  /** Parse the exported v2-ptq1 (or legacy v1) vector into typed public data. */
  function loadVector(js) {
    const s = js.settlement;
    let bc, w, wColOffset = 0, nSettle = js.dims.n;
    if (s.b_c_i40_b64) {
      bc = unpackI40Le(unb64(s.b_c_i40_b64));
      const wBlks = unb64(s.w_ptq1_blocks_b64);
      const wQRaw = unb64(s.w_ptq1_q_b64);
      const wQ = new Int8Array(wQRaw.buffer, wQRaw.byteOffset, wQRaw.length);
      wColOffset = s.col_offset || 0;
      nSettle = s.n_cols;
      w = decodePtq1SliceInt8(wBlks, wQ, js.dims.k, nSettle);
    } else {
      bc = s.b_c.slice();
      const wBytes = unb64(s.w_int8_b64);
      w = new Int8Array(wBytes.buffer, wBytes.byteOffset, wBytes.length).slice();
    }
    const reg = js.registered_ptq1 ? { k: js.registered_ptq1.k, n: js.registered_ptq1.n, root: unhex(js.registered_ptq1.root) } : null;
    const open = loadOpening(js.ptq1_opening);
    return {
      raw: js,
      header: { sigma: unhex(js.header.sigma), eta: BigInt(js.header.eta), root: unhex(js.header.root) },
      target: BigInt(js.target),
      dims: { ...js.dims },
      t_tok: js.t_tok,
      primes: js.primes.slice(),
      cbor: unhex(js.proof_cbor_hex),
      registered_ptq1: reg,
      ptq1_opening: open,
      bc,
      w,
      w_col_offset: wColOffset,
      n_settle: nSettle,
      y5: s.y5.slice(),
      z: s.z.slice(),
    };
  }

  /**
   * Run every public check in order and stop at the first failure (matching Rust's `&&` chain).
   * Supports full-width `5120 x 34816` `PTQ1_0`-native registered verification (`TM = 16` short row tiles)
   * plus `v2` dual-prime `p61^5 x M61^3` ciphertext settlement.
   */
  function verifyAll(pub) {
    const steps = [];
    const T0 = now();
    const perm0 = permCount;
    const step = (id, name, fn) => {
      const t0 = now();
      let res;
      try { res = fn(); } catch (e) { res = { ok: false, detail: String(e.message || e) }; }
      steps.push({ id, reason: res.reason, name, ok: res.ok, detail: res.detail, ms: now() - t0 });
      return res.ok;
    };
    const { header: h, target, dims: d, primes } = pub;
    const r = d?.r;
    let pf = pub.proof, sizes = pub.sizes;
    let headerMs = null;
    const finish = (ok, verdict) => ({
      ok, verdict, steps, totalMs: now() - T0,
      headerMs: headerMs !== null ? headerMs : (now() - T0),
      perms: permCount - perm0, sizes, proof: pf,
    });

    if (!pf) {
      if (!step("encoding", "Decode deterministic CBOR (RFC 8949 §4.2)", () => {
        const dec = decodeProof(pub.cbor);
        pf = dec.proof; sizes = dec.sizes;
        return { ok: true, detail: `${pub.cbor.length} B, 7 keys sorted, minimal heads, schema v2` };
      })) return finish(false, "REJECTED: malformed proof encoding");
    }

    const subs = r / SUB_R;
    const rowTiles = Math.ceil(d?.m / r);
    const rowsInTile = (bi) => Math.min(d.m - bi * r, r);
    const stripsInTile = (bi) => rowsInTile(bi) / SUB_R;
    if (!step("coordinates", "Coordinates, TM=16 short-tile bounds & residue ranges", () => {
      if (![d?.m, d?.k, d?.n, r, pub.t_tok].every(v => Number.isSafeInteger(v) && v > 0) ||
          r !== PTQ1_TILE || d.m % SUB_R || d.k % r || d.n % r || pub.t_tok > d.m)
        return { ok: false, detail: "invalid job dimensions" };
      if (!Array.isArray(primes) || primes.length !== PRIMES5.length || primes.some((p, i) => p !== PRIMES5[i]))
        return { ok: false, detail: `planes must be the registered primes ${PRIMES5.join(", ")}` };
      if (![pf.t, pf.i, pf.l, pf.j, pf.su, pf.sv].every(i => Number.isSafeInteger(i) && i >= 0))
        return { ok: false, detail: "invalid proof coordinates" };
      if (pf.t >= primes.length || pf.i >= rowTiles || pf.l >= d.k / r || pf.j >= d.n / r || pf.su >= stripsInTile(pf.i) || pf.sv >= subs) {
        return { ok: false, detail: "coordinates out of range" };
      }
      if (pf.m_sub.length !== SUB_R * SUB_R || pf.a_strip.length !== SUB_R * r || pf.b_strip.length !== r * SUB_R) return { ok: false, detail: "strip length" };
      const p = primes[pf.t];
      for (const arr of [pf.m_sub, pf.a_strip, pf.b_strip]) for (const x of arr) if (x >= p) return { ok: false, detail: `byte ${x} >= p = ${p}` };
      return { ok: true, detail: `plane t=${pf.t} (p=${p}), dims ${d.m}×${d.k}×${d.n}, tile (${pf.i},${pf.l},${pf.j}), sub (${pf.su},${pf.sv})` };
    })) return finish(false, "REJECTED: proof out of range");
    const p = primes[pf.t];

    if (!step("ticket", "TurboSHAKE256 ticket < difficulty target", () => {
      const ticket = ticketFrom(ticketMidstate(h), pf, pf.m_sub);
      const detail = `ticket 0x${ticket.toString(16).padStart(16, "0")} ${ticket < target ? "<" : "≥"} target 0x${target.toString(16).padStart(16, "0")}`;
      return { ok: ticket < target, detail };
    })) return finish(false, "REJECTED: ticket ≥ difficulty target");

    const spa = (d.m / SUB_R) * (d.k / r), spb = (d.k / r) * (d.n / SUB_R);
    const idxA = pf.t * spa + pf.i * subs * (d.k / r) + pf.l * stripsInTile(pf.i) + pf.su;
    const idxB = primes.length * spa + pf.t * spb + (pf.l * (d.n / r) + pf.j) * subs + pf.sv;
    for (const [label, leafFn, idx, path] of [
      ["A' (ciphertext)", () => stripLeafHash(0x41, pf.t, pf.i, pf.l, pf.su, pf.a_strip), idxA, pf.a_path],
      ["W (weights)", () => stripLeafHash(0x42, pf.t, pf.l, pf.j, pf.sv, pf.b_strip), idxB, pf.b_path],
    ]) {
      if (!step(label.startsWith("A") ? "ciphertext-path" : "weight-path", `Merkle path, ${label} strip → header.root`, () => {
        if (path.length !== Math.ceil(Math.log2(primes.length * (spa + spb)))) return { ok: false, detail: "strip path depth differs from job shape" };
        const { root: got, idxLeft } = merkleRoot(leafFn(), idx, path);
        const ok = idxLeft === 0 && bytesEq(got, h.root);
        return { ok, detail: ok ? `leaf #${idx}, depth ${path.length}, root 0x${hex(h.root).slice(0, 16)}…` : `leaf #${idx}, depth-${path.length} path recomputes 0x${hex(got).slice(0, 16)}… ≠ header.root` };
      })) return finish(false, `REJECTED: Merkle root mismatch on the ${label} strip`);
    }

    let diff = 0;
    const noiseStats = { attempts: [] };
    if (!step("noise-replay", `GL_${r}(F_${p}) noise replay & O(r²) 16×16 sub-tile product`, () => {
      const got = noisedSubtile(h, pf, r, p, pf.a_strip, pf.b_strip, noiseStats);
      for (let q = 0; q < 256; q++) if (got[q] !== pf.m_sub[q]) diff++;
      return { ok: diff === 0, detail: diff === 0 ? `256/256 entries exact; E_R, F_L ∈ GL_${r}(F_${p}) after ${noiseStats.attempts.join(" / ")} draw(s)` : `${diff}/256 entries differ from A'_strip · B'_strip mod ${p}` };
    })) return Object.assign(finish(false, `REJECTED: sub-tile ≠ A'_strip · B'_strip mod ${p}`), { diff });

    if (!pub.registered_ptq1 || !pub.ptq1_opening || !pub.bc || !pub.w || !pub.y5 || !pub.z)
      return finish(false, "REJECTED: missing registered opening or settlement operands");
    if (!Number.isSafeInteger(pub.t_tok) || pub.t_tok < 1 || pub.t_tok > d.m)
      return finish(false, "REJECTED: invalid settlement row count");
    {
      let decodedBlock = null;
      if (!step("weight-opening", "PTQ1_0 weight Merkle opening → registered root & trit decode", () => {
        const res = verifyPtq1Opening(pf, d, p, pub.registered_ptq1, pub.ptq1_opening);
        if (res.ok) decodedBlock = res.block;
        return res;
      })) return finish(false, "REJECTED: PTQ1_0 registered weight binding failed");

      let admRes = null;
      if (!step("block-rank", "Block admissibility: full 128×128 (≥127), 12× off-diag 32×32 (≥24), Kronecker 16×16 (≥12)", () => {
        admRes = blockAdmissible(decodedBlock, PTQ1_TILE, p);
        return admRes.ok
          ? { ok: true, detail: `full=${admRes.full}/128, min_off32=${admRes.minOff}/32, kron16=${admRes.kron}/16 over GF(${p})` }
          : { ok: false, reason: admRes.code, detail: admRes.reason };
      })) return Object.assign(finish(false, `REJECTED: inadmissible weight block (${admRes.reason})`), { adm: admRes });
    }
    headerMs = now() - T0;

    {
      const colStart = pf.j * r + pf.sv * SUB_R;
      const nSettle = pub.n_settle ?? d.n;
      const wOff = pub.w_col_offset ?? (nSettle === d.n ? 0 : undefined);
      if (!step("strip-operands", "Opened strips match public ciphertext B_c & PTQ1_0 weight slice (mod p)", () => {
        const t = pub.t_tok, k = d.k;
        for (let u = 0; u < SUB_R; u++) {
          const row = pf.i * r + pf.su * SUB_R + u;
          for (let kk = 0; kk < r; kk++) {
            const col = pf.l * r + kk;
            const want = row < t ? ((pub.bc[row * k + col] % p) + p) % p : 0;
            if (pf.a_strip[u * r + kk] !== want) return { ok: false, detail: `A-strip (${u},${kk}) ≠ B_c mod ${p}` };
          }
        }
        if (!Number.isSafeInteger(wOff) || !Number.isSafeInteger(nSettle) || wOff < 0 ||
            nSettle <= 0 || wOff + nSettle > d.n || colStart < wOff || colStart + SUB_R > wOff + nSettle)
          return { ok: false, detail: "winning column strip outside settlement slice" };
        {
          for (let kk = 0; kk < r; kk++) for (let v = 0; v < SUB_R; v++) {
            const wv = pub.w[(pf.l * r + kk) * nSettle + (colStart - wOff) + v];
            if (pf.b_strip[kk * SUB_R + v] !== ((wv % p) + p) % p) return { ok: false, detail: `W-strip (${kk},${v}) ≠ W mod ${p}` };
          }
        }
        return { ok: true, detail: `2048 A-strip + 2048 W-strip bytes match public ciphertext & cols [${wOff}..${wOff + nSettle})` };
      })) return finish(false, "REJECTED: opened strips mismatch public operands");
    }

    {
      const nSettle = pub.n_settle ?? d.n;
      let sres;
      if (!step("settlement-bounds", "Settlement v2 range bounds: |B_c|, |Y5| ≤ (Q5−1)/2, |Z| ≤ z_max, 2·bound < p61·M61", () => {
        sres = settleQ5Lift(pub.bc, pub.w, pub.y5, pub.z, pub.t_tok, d.k, nSettle, h.root);
        if (!sres.ok && sres.reason !== "Freivalds") return { ok: false, detail: sres.reason };
        return { ok: true, detail: `${pub.t_tok}×${nSettle} outputs (full K=${d.k}), max ‖W_col‖₁=${sres.colL1}, z_max=${sres.zMax}` };
      })) return finish(false, "REJECTED: settlement claim out of range");
      const tm = sres.timings;
      steps[steps.length - 1].ms = Math.max(0, steps[steps.length - 1].ms - (tm.probes + tm.w_times_v + tm.rows));
      const legMs = tm.probes + tm.w_times_v + tm.rows;
      const both = !sres.badRows.p61.length && !sres.badRows.m61.length;
      steps.push({
        id: "freivalds", reason: both ? undefined : "product-mismatch",
        name: "Dual-prime Freivalds (p61⁵ × M61³): B_c·(W v) ≡ (Y5 + Q5·Z)·v",
        ok: both,
        ms: legMs,
        detail: both
          ? `all ${pub.t_tok} rows exact in F_{p61⁵} and F_{M61}³ (per-probe error ≤ 2⁻¹⁸³)`
          : `p61 leg fails rows [${sres.badRows.p61.join(",")}], M61 leg fails rows [${sres.badRows.m61.join(",")}]`,
      });
      if (!both) return finish(false, "REJECTED: v2 dual-prime p61⁵ × M61³ Freivalds check failed");
    }
    return finish(true, `VERIFIED — registered PTQ1_0 proof and exact settlement of ${pub.t_tok} × ${pub.n_settle ?? d.n} outputs`);
  }

  /** Self-test against the crate's known answers (TurboSHAKE256, FieldStream, PTQ1_0 codec, operandDigest). */
  function selfTest(kats) {
    const res = [];
    for (const k of kats.turboshake256) {
      const got = hex(new Ts(k.domain).absorb(unhex(k.msg)).digest());
      res.push({ name: `TurboSHAKE256(0x${k.domain.toString(16)}, ${k.msg.length / 2}B)`, ok: got === k.digest });
    }
    const st = new Ts(DS.FREIVALDS).absorb(enc("web-kat")).reader();
    const mods = Array.from({ length: 64 }, () => st.nextMod(251));
    res.push({ name: "FieldStream.next_mod(251)", ok: mods.every((x, i) => x === kats.next_mod_251[i]) });
    const below = Array.from({ length: 16 }, () => { const [lo, hi] = st.nextBelow61(Q61.p61); return ((BigInt(hi) << 32n) | BigInt(lo)).toString(); });
    res.push({ name: "FieldStream.next_below(p61)", ok: below.every((x, i) => x === kats.next_below_p61[i]) });
    if (kats.ptq1_trits && kats.ptq1_block_hex) {
      const encBlk = ptq1EncodeBlock(kats.ptq1_trits, 0x3c00);
      const decOk = kats.ptq1_trits.every((t, i) => ptq1Trit(encBlk, 0, i) === t);
      res.push({ name: "PTQ1_0 28B codec roundtrip", ok: decOk && hex(encBlk) === kats.ptq1_block_hex });
    }
    // Cross-check `bonsai_ternary_pouw::tests::q5_lift_transcript_known_answer`
    const h5n = Number(H5);
    const aDig = hex(operandDigest(0x41, [1, -2, h5n, -h5n, 0, 77], 2, 3, operandWidth(H5)));
    const wDig = hex(operandDigest(0x57, new Int8Array([127, -127, 0, 5, -1, 3]), 3, 2, 1));
    res.push({
      name: "v2 operandDigest KAT",
      ok: aDig === "591beb2bb81141493e1eb30eb44b8c219690d8183f80f348f7e30d4bf0de40be" &&
          wDig === "c3abc0e34694f8e91b67efe8eed521710b4d24c759c84d2226bac8466d4cbc16",
    });
    return res;
  }

  // ---------------------------------------------------------------- deterministic CBOR encoder (cbor.rs)
  function cborHead(major, val) {
    const hi = major << 5;
    if (val < 24) return [hi | val];
    if (val <= 0xff) return [hi | 24, val];
    if (val <= 0xffff) return [hi | 25, val >> 8, val & 0xff];
    return [hi | 26, (val >>> 24) & 0xff, (val >>> 16) & 0xff, (val >>> 8) & 0xff, val & 0xff];
  }
  function cborEncode(v) {
    const out = [];
    const put = (x) => { for (const b of x) out.push(b); };
    switch (v.t) {
      case "uint": put(cborHead(0, v.v)); break;
      case "bytes": put(cborHead(2, v.v.length)); put(v.v); break;
      case "text": { const b = enc(v.v); put(cborHead(3, b.length)); put(b); break; }
      case "array": put(cborHead(4, v.v.length)); for (const it of v.v) put(cborEncode(it)); break;
      case "map": {
        const pairs = v.v.map(([k, x]) => [cborEncode(k), cborEncode(x)]).sort((a, b) => cmpBytes(a[0], b[0]));
        put(cborHead(5, pairs.length));
        for (const [k, x] of pairs) { put(k); put(x); }
        break;
      }
      default: throw new Error("cbor encode");
    }
    return Uint8Array.from(out);
  }
  function encodeProof(pf) {
    const T = (s) => ({ t: "text", v: s }), U = (n) => ({ t: "uint", v: n }), B = (b) => ({ t: "bytes", v: b });
    const cat = (ps) => { const o = new Uint8Array(32 * ps.length); ps.forEach((p, i) => o.set(p, 32 * i)); return o; };
    return cborEncode({ t: "map", v: [
      [T("v"), U(2)],
      [T("idx"), { t: "array", v: [pf.t, pf.i, pf.l, pf.j, pf.su, pf.sv].map(U) }],
      [T("m"), B(pf.m_sub)], [T("a"), B(pf.a_strip)], [T("b"), B(pf.b_strip)],
      [T("pa"), B(cat(pf.a_path))], [T("pb"), B(cat(pf.b_path))],
    ] });
  }

  // ---------------------------------------------------------------- five interactive tampers
  function clonePub(v) {
    return {
      ...v,
      header: { ...v.header },
      dims: { ...v.dims },
      registered_ptq1: v.registered_ptq1 ? { ...v.registered_ptq1 } : null,
      ptq1_opening: v.ptq1_opening ? {
        blocks: v.ptq1_opening.blocks.slice(),
        q: v.ptq1_opening.q.slice(),
        path: v.ptq1_opening.path.slice(),
        bytes: v.ptq1_opening.bytes,
      } : null,
      bc: v.bc, w: v.w, y5: v.y5, z: v.z,
    };
  }

  function minedHeader(tv) {
    return { sigma: unhex(tv.header.sigma), eta: BigInt(tv.header.eta), root: unhex(tv.header.root) };
  }

  // The two structured Rust fixtures are separate one-block jobs. Reconstruct their
  // centered ciphertexts from the same five committed planes, then settle their actual weights.
  function structuredTamper(v, tv, seedLabel) {
    const pub = clonePub(v);
    const { m, k, n } = tv.dims;
    const stream = new Ts(DS.SEED).absorb(enc("dark-pouw/web-tamper-a/" + seedLabel)).reader();
    const bc = new Float64Array(m * k);
    let modulus = 1;
    for (const p of v.primes) {
      const inv = invTable(p)[modulus % p];
      for (let i = 0; i < bc.length; i++) {
        const delta = (stream.nextMod(p) + p - bc[i] % p) % p;
        bc[i] += modulus * ((delta * inv) % p);
      }
      modulus *= p;
    }
    for (let i = 0; i < bc.length; i++) if (bc[i] > Number(H5)) bc[i] -= modulus;
    const opening = loadOpening(tv.ptq1_opening);
    const w = decodePtq1SliceInt8(opening.blocks, opening.q, k, n);
    const y5 = new Float64Array(m * n), z = new Int32Array(m * n);
    for (let row = 0; row < m; row++) for (let col = 0; col < n; col++) {
      let sum = 0;
      for (let j = 0; j < k; j++) sum += bc[row * k + j] * w[j * n + col];
      // Both 128-wide fixtures have unit weights, so sums and centered lifts are exact in binary64.
      const at = row * n + col;
      z[at] = Math.floor((sum + Number(H5)) / modulus);
      y5[at] = sum - z[at] * modulus;
    }
    return { ...pub, dims: { ...tv.dims }, header: minedHeader(tv), cbor: unhex(tv.proof_cbor_hex),
      target: BigInt(tv.target), registered_ptq1: { ...tv.registered_ptq1, root: unhex(tv.registered_ptq1.root) },
      ptq1_opening: opening, t_tok: m, bc, w, y5, z, n_settle: n, w_col_offset: 0 };
  }

  const tampers = {
    /** Tamper 1: the mined zero job has a valid zero product but opens against the Bonsai weight root. */
    stackedH(v) {
      const tv = v.raw.tamper_vectors.stacked_h;
      const pub = clonePub(v);
      pub.header = minedHeader(tv);
      pub.cbor = unhex(tv.proof_cbor_hex);
      pub.ptq1_opening = loadOpening(tv.ptq1_opening);
      const pf = decodeProof(pub.cbor).proof;
      pub.w_col_offset = pf.j * pub.dims.r + pf.sv * SUB_R;
      for (const key of ["bc", "w", "y5", "z"]) pub[key] = pub[key].slice().fill(0);
      return { pub, info: { eta: tv.header.eta } };
    },
    /** Tamper 2: the registered shift has off-diagonal rank one. */
    lowRankShift(v) {
      return { pub: structuredTamper(v, v.raw.tamper_vectors.lowrank_shift, "lowrank_shift"), info: v.raw.rust.t2_ranks };
    },
    /** Tamper 3: the registered Walsh-Hadamard block has unfolding rank one. */
    kroneckerH128(v) {
      return { pub: structuredTamper(v, v.raw.tamper_vectors.kronecker_h128, "walsh_hadamard_h128"), info: v.raw.rust.t3_ranks };
    },
    /** Tamper 4: Flip 1 ternary trit inside the opened winning PTQ1_0 block (re-encoding that 28 B block). */
    flipPtq1Trit(v) {
      const pub = clonePub(v);
      const pf = decodeProof(v.cbor).proof;
      const open = pub.ptq1_opening;
      let flipCol = 0, flipRow = 0, before = 0;
      outer: for (let vv = 0; vv < SUB_R; vv++) {
        const col = pf.sv * SUB_R + vv;
        const bo = col * PTQ1_BLOCK_BYTES;
        for (let row = 0; row < PTQ1_TILE; row++) {
          const tr = ptq1Trit(open.blocks, bo, row);
          if (tr !== 0) { flipCol = col; flipRow = row; before = tr; break outer; }
        }
      }
      const bo = flipCol * PTQ1_BLOCK_BYTES;
      const trits = new Int8Array(PTQ1_TILE);
      for (let row = 0; row < PTQ1_TILE; row++) trits[row] = ptq1Trit(open.blocks, bo, row);
      trits[flipRow] = -before;
      const dF16 = open.blocks[bo + 26] | (open.blocks[bo + 27] << 8);
      open.blocks.set(ptq1EncodeBlock(trits, dF16), bo);
      return { pub, info: { row: flipRow, col: flipCol, before, after: -before, scale: open.q[flipCol] } };
    },
    /** Tamper 5: Forge settlement output Y5[0, 0] + 1 with Z unchanged. */
    forgeY(v) {
      const pub = clonePub(v);
      pub.y5 = v.y5.slice();
      pub.y5[0] += 1;
      return { pub, info: { before: v.y5[0], after: pub.y5[0] } };
    },
  };

  const api = {
    encodeProof, tampers,
    Ts, FieldStream, keccakP12, hex, unhex, unb64, unpackI40Le, decodeProof, cborDecode, verifyAll, settleQ5Lift, selfTest, loadVector,
    operandDigest, operandWidth,
    ticketMidstate, ticketFrom, bareSubtile, noisedSubtile, stripLeafHash, merkleRoot,
    ptq1Trit, ptq1EncodeBlock, ptq1BlockLeafHash, decodePtq1BlockModP, decodePtq1SliceInt8, rankModP, blockAdmissible, verifyPtq1Opening, verifyRegisteredPtq1,
    PRIMES5, Q5, H5, P61, M61, SUB_R, PTQ1_TILE, PTQ1_BLOCK_BYTES,
    perms: () => permCount,
  };
  if (typeof module !== "undefined" && module.exports) module.exports = api;
  else root.DarkPoUW = api;
})(typeof self !== "undefined" ? self : this);
