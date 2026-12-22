// The Lin-Chung-Han additive transform over GF(2^64): the codes of dsig_binfield::pcs, in place. A code has `columns` limbs a
// symbol (one for the committed words, three or five for a folded polynomial), interleaved and transformed apart.
//
// `code[u 2^m + c]` starts as coefficient c, for every coset u. Layer s = m - 1 .. 0 takes the pairs (e, o) of entries whose
// indices differ in bit s to (e + t o, e + t o + o), t the layer's twiddle at index >> (s + 1): the layer's offset plus a basis
// element for each bit set there. A pass does the layers lo + bits - 1 .. lo in workgroup memory, on 2^10 entries: `2^bits` rows
// 2^lo apart of `2^(10 - bits)` adjacent columns, which share their twiddles.
//
// Workgroup memory is 8 KiB of entries and 8 KiB of tables, the 16,384 bytes every WebGPU device has.

struct Pass {
    m: u32,
    columns: u32,
    lo: u32,
    bits: u32,
    // 1 in the pass that reads the coefficients.
    first: u32,
    // The coefficients given; the rest, up to 2^m, are zero.
    given: u32,
}

const GF64_LANES = 64u;
const TILE_BITS = 10u;
const PAIRS = 8u; // of an invocation, a layer

@group(0) @binding(0) var<uniform> pass_: Pass;
@group(0) @binding(1) var<storage, read> coeffs: array<vec2<u32>>;
// Row s: the offset of layer s, then its basis; 32 entries.
@group(0) @binding(2) var<storage, read> twiddles: array<vec2<u32>>;
@group(0) @binding(3) var<storage, read_write> code: array<vec2<u32>>;

var<workgroup> tile: array<vec2<u32>, 1024>;

fn twiddle(s: u32, j: u32) -> vec2<u32> {
    var t = twiddles[32u * s];
    for (var x = j; x != 0u; x &= x - 1u) {
        t ^= twiddles[32u * s + 1u + countTrailingZeros(x)];
    }
    return t;
}

@compute @workgroup_size(64)
fn encode(@builtin(workgroup_id) wid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>, @builtin(local_invocation_index) t: u32) {
    let p = pass_;
    let n = wid.y * groups.x + wid.x;
    let limb = n % p.columns;
    let g = n / p.columns;
    let w = TILE_BITS - p.bits;
    let below = p.lo - w;
    let high = g >> below;
    let base = (high << (p.lo + p.bits)) | ((g & ((1u << below) - 1u)) << w);
    if (base >= arrayLength(&code) / p.columns) {
        return;
    }
    let below_mask = (1u << w) - 1u;
    for (var k = t; k < 1024u; k += GF64_LANES) {
        let at = base | ((k >> w) << p.lo) | (k & below_mask);
        if (p.first != 0u) {
            let c = at & ((1u << p.m) - 1u);
            tile[k] = select(vec2(0u), coeffs[c * p.columns + limb], c < p.given);
        } else {
            tile[k] = code[at * p.columns + limb];
        }
    }
    for (var layer = p.bits; layer > 0u;) {
        layer--;
        workgroupBarrier();
        let q = layer + w;
        var built = 0xffffffffu;
        var top = 0u;
        for (var i = 0u; i < PAIRS; i++) {
            let pair = t * PAIRS + i;
            let j = pair >> q;
            if (j != built) {
                built = j;
                top = gf64_build(t, twiddle(p.lo + layer, (high << (p.bits - layer - 1u)) | j));
            }
            let e = (j << (q + 1u)) | (pair & ((1u << q) - 1u));
            let o = e | (1u << q);
            let odd = tile[o];
            let lo = tile[e] ^ gf64_mul(t, top, odd);
            tile[e] = lo;
            tile[o] = lo ^ odd;
        }
    }
    workgroupBarrier();
    for (var k = t; k < 1024u; k += GF64_LANES) {
        code[(base | ((k >> w) << p.lo) | (k & below_mask)) * p.columns + limb] = tile[k];
    }
}
