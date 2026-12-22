// The least nonce that opens a grinding: `Keccak-p(base with the nonce in one lane)` has `mask`'s bits of its first lane zero
// (dsig_field::duplex::PowGrindAccelerator). A dispatch searches a run of nonces from `start`; the least hit's offset in the run is
// left in `best`.

struct Grind {
    base: array<vec4<u32>, 13>,
    start: vec2<u32>,
    mask: vec2<u32>,
    lane: u32,
    rounds: u32,
}

const RUN = 16u; // nonces of an invocation

@group(0) @binding(0) var<uniform> grind: Grind;
@group(0) @binding(1) var<storage, read_write> best: atomic<u32>;

@compute @workgroup_size(64)
fn search(@builtin(workgroup_id) wid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>, @builtin(local_invocation_index) t: u32) {
    let first = ((wid.y * groups.x + wid.x) * 64u + t) * RUN;
    for (var i = 0u; i < RUN; i++) {
        let offset = first + i;
        // `start` is a multiple of 2^32 / 2^k for a run of 2^k nonces: the sum does not carry.
        let nonce = vec2(grind.start.x + offset, grind.start.y);
        var st: State;
        for (var k = 0u; k < 25u; k++) {
            let pair = grind.base[k >> 1u];
            st[k] = select(pair.xy, pair.zw, (k & 1u) != 0u);
        }
        st[grind.lane] ^= nonce;
        keccak_p(&st, grind.rounds);
        if (all((st[0] & grind.mask) == vec2(0u))) {
            atomicMin(&best, offset);
            return;
        }
    }
}
