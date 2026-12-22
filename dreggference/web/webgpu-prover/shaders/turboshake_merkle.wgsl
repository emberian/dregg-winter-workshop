// The addressed TurboSHAKE256 tree of dsig_binfield::merkle over a code's fibers. A digest is six lanes, zero from its width on;
// the tree is a heap: node 1 is the root, the leaves are nodes `leaves .. 2 leaves`.
//
//   leaf(i)    = TurboSHAKE256(fiber | le64(tree << 56 | i), 0x1a, w)
//   node(l, i) = TurboSHAKE256(left | right | le64(tree) | le64(l) | le64(i), 0x1b, w)

struct Level {
    // Nodes of this level, and the level: 0 for the leaves.
    count: u32,
    level: u32,
    // Lanes of a leaf's fiber, and of a digest (4, 5 or 6).
    fiber: u32,
    digest: u32,
    tree: u32,
}

const RATE = 17u;

@group(0) @binding(0) var<uniform> level: Level;
@group(0) @binding(1) var<storage, read> fibers: array<vec2<u32>>;
@group(0) @binding(2) var<storage, read_write> nodes: array<vec2<u32>>;

fn squeeze(st: ptr<function, State>, node: u32) {
    for (var i = 0u; i < 6u; i++) {
        nodes[6u * node + i] = select(vec2(0u), (*st)[i], i < level.digest);
    }
}

@compute @workgroup_size(64)
fn leaves(@builtin(workgroup_id) wid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>, @builtin(local_invocation_index) t: u32) {
    let i = (wid.y * groups.x + wid.x) * 64u + t;
    if (i >= level.count) {
        return;
    }
    var st: State;
    var lane = 0u;
    for (var k = 0u; k <= level.fiber; k++) {
        if (k < level.fiber) {
            st[lane] ^= fibers[i * level.fiber + k];
        } else {
            st[lane] ^= vec2(i, level.tree << 24u);
        }
        lane++;
        if (lane == RATE) {
            keccak_p(&st, 12u);
            lane = 0u;
        }
    }
    st[lane] ^= vec2(0x1au, 0u);
    st[RATE - 1u] ^= vec2(0u, 0x80000000u);
    keccak_p(&st, 12u);
    squeeze(&st, level.count + i);
}

@compute @workgroup_size(64)
fn parents(@builtin(workgroup_id) wid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>, @builtin(local_invocation_index) t: u32) {
    let i = (wid.y * groups.x + wid.x) * 64u + t;
    if (i >= level.count) {
        return;
    }
    let node = level.count + i;
    let w = level.digest;
    var st: State;
    for (var k = 0u; k < w; k++) {
        st[k] = nodes[12u * node + k];
        st[w + k] = nodes[12u * node + 6u + k];
    }
    st[2u * w] = vec2(level.tree, 0u);
    st[2u * w + 1u] = vec2(level.level, 0u);
    st[2u * w + 2u] = vec2(i, 0u);
    st[2u * w + 3u] = vec2(0x1bu, 0u);
    st[RATE - 1u] = vec2(0u, 0x80000000u);
    keccak_p(&st, 12u);
    squeeze(&st, node);
}
