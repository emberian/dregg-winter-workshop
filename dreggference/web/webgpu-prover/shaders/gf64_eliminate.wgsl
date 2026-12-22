// Forward elimination over GF(2^64) that leaves its factors. Step c takes as its pivot the first unused row with an entry in column
// c, if there is one: `lead` keeps that row and the pivot's inverse, then `update` subtracts its multiple f from every unused row, and
// leaves f in column c. While it is there it finds the next column's pivot. No row moves: `pivots` says which was used when.

struct Step {
    rows: u32,
    columns: u32,
    column: u32,
}

const GF64_LANES = 64u;
const NONE = 0xffffffffu;

@group(0) @binding(0) var<uniform> step_: Step;
@group(0) @binding(1) var<storage, read_write> matrix: array<vec2<u32>>;
// The pivot's row, and after it the pivot's inverse.
@group(0) @binding(2) var<storage, read_write> pivot_row: array<vec2<u32>>;
// First the pivot of each column, NONE at the start, then for each row whether it was used, zero at the start.
@group(0) @binding(3) var<storage, read_write> pivots: array<atomic<u32>>;

// The bits of x at the even places.
fn spread(x: u32) -> u32 {
    var v = x & 0xffffu;
    v = (v | (v << 8u)) & 0x00ff00ffu;
    v = (v | (v << 4u)) & 0x0f0f0f0fu;
    v = (v | (v << 2u)) & 0x33333333u;
    return (v | (v << 1u)) & 0x55555555u;
}

// a^(2^n): squaring moves bits, and takes no product.
fn squared(a: vec2<u32>, n: u32) -> vec2<u32> {
    var x = a;
    for (var i = 0u; i < n; i++) {
        x = gf64_reduce(vec2(spread(x.x), spread(x.x >> 16u)), vec2(spread(x.y), spread(x.y >> 16u)));
    }
    return x;
}

// a^(2^64 - 2), the square of b(63) for b(k) = a^(2^k - 1): b(2 k) = b(k)^(2^k) b(k), b(2 k + 1) = b(2 k)^2 a.
fn inverse(t: u32, a: vec2<u32>) -> vec2<u32> {
    var b = a;
    for (var k = 1u; k < 63u; k = 2u * k + 1u) {
        b = gf64_mul(t, gf64_build(t, b), squared(b, k));
        b = gf64_mul(t, gf64_build(t, a), squared(b, 1u));
    }
    return squared(b, 1u);
}

@compute @workgroup_size(64)
fn first(@builtin(global_invocation_id) id: vec3<u32>) {
    if (id.x < step_.rows && any(matrix[id.x * step_.columns] != vec2(0u))) {
        atomicMin(&pivots[0], id.x);
    }
}

@compute @workgroup_size(64)
fn lead(@builtin(local_invocation_index) t: u32) {
    let p = atomicLoad(&pivots[step_.column]);
    if (p == NONE) {
        return;
    }
    for (var j = t; j < step_.columns; j += 64u) {
        pivot_row[j] = matrix[p * step_.columns + j];
    }
    if (t == 0u) {
        atomicStore(&pivots[step_.columns + p], 1u);
        pivot_row[step_.columns] = inverse(t, matrix[p * step_.columns + step_.column]);
    }
}

// The row's multiple of the pivot's, and what there is to do: 0 nothing, 1 look for the next pivot, 2 subtract as well.
var<workgroup> plan: vec3<u32>;

@compute @workgroup_size(64)
fn update(@builtin(workgroup_id) wid: vec3<u32>, @builtin(local_invocation_index) t: u32) {
    let c = step_.column;
    let row = wid.x * step_.columns;
    if (t == 0u) {
        if (atomicLoad(&pivots[step_.columns + wid.x]) != 0u) {
            plan = vec3(0u);
        } else if (atomicLoad(&pivots[c]) == NONE) {
            plan = vec3(0u, 0u, 1u);
        } else {
            plan = vec3(gf64_mul(t, gf64_build(t, pivot_row[step_.columns]), matrix[row + c]), 2u);
        }
    }
    let todo = workgroupUniformLoad(&plan);
    if (todo.z == 0u) {
        return;
    }
    if (todo.z == 2u) {
        let top = gf64_build(t, todo.xy);
        for (var j = t; j < step_.columns; j += 64u) {
            if (j > c) {
                matrix[row + j] ^= gf64_mul(t, top, pivot_row[j]);
            } else if (j == c) {
                matrix[row + j] = todo.xy;
            }
        }
    }
    let next = c + 1u;
    if (next < step_.columns && t == next % 64u && any(matrix[row + next] != vec2(0u))) {
        atomicMin(&pivots[next], wid.x);
    }
}
