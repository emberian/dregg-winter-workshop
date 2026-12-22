// The product of a matrix over a field extension, `limbs` elements of GF(2^64) an entry, by a matrix over GF(2^64):
// out[r][c] = sum_l left[r][l] right[l][c]. An invocation makes one limb of one entry, and reduces it once.

struct Shape {
    rows: u32,
    inner: u32,
    columns: u32,
    limbs: u32,
}

const GF64_LANES = 64u;

@group(0) @binding(0) var<uniform> shape: Shape;
@group(0) @binding(1) var<storage, read> left: array<vec2<u32>>;
@group(0) @binding(2) var<storage, read> right: array<vec2<u32>>;
@group(0) @binding(3) var<storage, read_write> out: array<vec2<u32>>;

@compute @workgroup_size(64)
fn product(@builtin(workgroup_id) wid: vec3<u32>, @builtin(num_workgroups) groups: vec3<u32>, @builtin(local_invocation_index) t: u32) {
    let at = (wid.y * groups.x + wid.x) * 64u + t;
    if (at >= shape.rows * shape.columns * shape.limbs) {
        return;
    }
    let limb = at % shape.limbs;
    let column = (at / shape.limbs) % shape.columns;
    let row = at / (shape.limbs * shape.columns);
    var sum = vec4(0u);
    for (var l = 0u; l < shape.inner; l++) {
        let top = gf64_build(t, left[(row * shape.inner + l) * shape.limbs + limb]);
        sum ^= gf64_mul_wide(t, top, right[l * shape.columns + column]);
    }
    out[at] = gf64_reduce(sum.xy, sum.zw);
}
