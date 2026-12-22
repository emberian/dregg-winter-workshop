// GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1), an element as two 32-bit words, low word first: the field of
// dsig_binfield::gf64. A product goes through a table of the sixteen multiples x * a (deg x < 4) of one factor, which the
// invocation that built it keeps in workgroup memory and reads for every product by that factor. Nobody else reads it, so
// there is no barrier between building and use.
//
// The includer declares `GF64_LANES`, its workgroup size.

var<workgroup> gf64_tab: array<vec2<u32>, 16u * GF64_LANES>;

// lo + X^64 hi, reduced.
fn gf64_reduce(lo: vec2<u32>, hi: vec2<u32>) -> vec2<u32> {
    // hi (1 + X + X^3 + X^4), and what that carries past X^64.
    let carry = vec2(0u, hi.x);
    let mid = hi ^ (hi << vec2(1u)) ^ (carry >> vec2(31u)) ^ (hi << vec2(3u)) ^ (carry >> vec2(29u)) ^ (hi << vec2(4u)) ^ (carry >> vec2(28u));
    let over = (hi.y >> 28u) ^ (hi.y >> 29u) ^ (hi.y >> 31u);
    return lo ^ mid ^ vec2(over ^ (over << 1u) ^ (over << 3u) ^ (over << 4u), 0u);
}

// Table of the low 61 bits of `a` for `lane`; the three high bits are returned, for `gf64_mul`.
fn gf64_build(lane: u32, a: vec2<u32>) -> u32 {
    let t1 = vec2(a.x, a.y & 0x1fffffffu);
    let t2 = (t1 << vec2(1u)) | vec2(0u, t1.x >> 31u);
    let t4 = (t1 << vec2(2u)) | vec2(0u, t1.x >> 30u);
    let t8 = (t1 << vec2(3u)) | vec2(0u, t1.x >> 29u);
    var at = lane;
    for (var i = 0u; i < 16u; i++) {
        let bits = vec4<bool>((i & 1u) != 0u, (i & 2u) != 0u, (i & 4u) != 0u, (i & 8u) != 0u);
        let z = vec2(0u);
        gf64_tab[at] = select(z, t1, bits.x) ^ select(z, t2, bits.y) ^ select(z, t4, bits.z) ^ select(z, t8, bits.w);
        at += GF64_LANES;
    }
    return a.y >> 29u;
}

// The product, not reduced, of `b` and the element whose table is `lane`'s and whose high bits are `top`.
fn gf64_mul_wide(lane: u32, top: u32, b: vec2<u32>) -> vec4<u32> {
    var c = vec4(0u);
    // Nibble k of both words of b at a time, from the top.
    for (var k = 32u; k > 0u;) {
        k -= 4u;
        c = (c << vec4(4u)) | (vec4(0u, c.xyz) >> vec4(28u));
        let l = gf64_tab[((b.x >> k) & 15u) * GF64_LANES + lane];
        let h = gf64_tab[((b.y >> k) & 15u) * GF64_LANES + lane];
        c ^= vec4(l.x, l.y ^ h.x, h.y, 0u);
    }
    for (var i = 0u; i < 3u; i++) {
        let s = 29u + i;
        c ^= vec4(0u, b.x << s, (b.y << s) | (b.x >> (32u - s)), b.y >> (32u - s)) & vec4(0u - ((top >> i) & 1u));
    }
    return c;
}

fn gf64_mul(lane: u32, top: u32, b: vec2<u32>) -> vec2<u32> {
    let c = gf64_mul_wide(lane, top, b);
    return gf64_reduce(c.xy, c.zw);
}
