// Exact R1 Everyday80 packed-sketch setup. One 2048-point negacyclic
// transform fits in 16 KiB. No f32 arithmetic or optional GPU features.
// Values in memory are limbs of radix 2^30, except the Rust-facing buffers.
alias F = vec2u;
const Q = F(0x30000001u, 0x0ffffffdu);
const HALF_Q = F(0x38000000u, 0x07fffffeu);
const MASK = 0x3fffffffu;
const N = 2048u;
const WG = 256u;
const R2 = F(0x3ffffeccu, 0x290u);       // (2^60)^2 mod Q
const R2_N = F(0x3ee00000u, 0x267ffffu); // (2^60)^2 / N mod Q
const R_N = F(0u, 0x80000u);            // 2^60 / N
struct Job {
    rows: u32, cols: u32, blocks: u32, first: u32, hi: u32, lo: u32,
}
@group(0) @binding(0) var<uniform> job: Job;
@group(0) @binding(1) var<storage, read> weights: array<u32>;
@group(0) @binding(2) var<storage, read_write> polys: array<F>;
@group(0) @binding(3) var<storage, read_write> probes: array<F>;
@group(0) @binding(4) var<storage, read_write> scratch: array<F>;
@group(0) @binding(5) var<storage, read_write> result: array<F>;
// Tables hold forward + inverse powers of psi times R and 5^(-k) mod 2N.
@group(0) @binding(6) var<storage, read> table: array<F>;

fn unpack(a: vec2u) -> F { return F(a.x & MASK, (a.x >> 30) | (a.y << 2)); }
fn pack(a: F) -> vec2u { return vec2u(a.x | (a.y << 30), a.y >> 2); }
fn less(a: F, b: F) -> bool { return a.y < b.y || (a.y == b.y && a.x < b.x); }
fn plus(a: F, b: F) -> F {
    let s = a.x + b.x;
    return F(s & MASK, a.y + b.y + (s >> 30));
}
fn minus(a: F, b: F) -> F {
    return F((a.x - b.x) & MASK, a.y - b.y - u32(a.x < b.x));
}
fn reduce(a: F) -> F { return select(minus(a, Q), a, less(a, Q)); }
fn add(a: F, b: F) -> F { return reduce(plus(a, b)); }
fn sub(a: F, b: F) -> F { return minus(select(a, plus(a, Q), less(a, b)), b); }
fn signed(a: i32) -> F {
    return select(F(u32(a), 0u), F(Q.x + u32(a), Q.y), a < 0);
}

// Four centered base-B digits, B=2^15. Centering limits each product
// to 2^28. With Q = 1 - 8192 B - 2 B^2 + 8192 B^3, each column below
// fits in i32, including the two 8192*m corrections and incoming carry.
fn centered(a: F) -> vec4i {
    let v = plus(a, F(0x20004000u, 0x4000u));
    return vec4i(i32(v.x & 32767u) - 16384, i32(v.x >> 15) - 16384,
                 i32(v.y & 32767u) - 16384, i32(v.y >> 15));
}
// Montgomery multiplication, returning a*b/2^60 mod Q. All multipliers
// (twiddles, public polys, probe spectra) carry a factor of 2^60.
fn mul(a: F, b: F) -> F {
    let x = centered(a);
    let y = centered(b);
    let t0 = x.x * y.x;
    let m0 = (-t0) & 32767;
    let t1 = x.x*y.y + x.y*y.x + ((t0+m0) >> 15) - 8192*m0;
    let m1 = (-t1) & 32767;
    let t2 = x.x*y.z + x.y*y.y + x.z*y.x + ((t1+m1) >> 15) - 8192*m1 - 2*m0;
    let m2 = (-t2) & 32767;
    let t3 = x.x*y.w + x.y*y.z + x.z*y.y + x.w*y.x + ((t2+m2) >> 15) + 8192*(m0-m2) - 2*m1;
    let m3 = (-t3) & 32767;
    let t4 = x.y*y.w + x.z*y.z + x.w*y.y + ((t3+m3) >> 15) + 8192*(m1-m3) - 2*m2;
    let t5 = x.z*y.w + x.w*y.z + (t4 >> 15) + 8192*m2 - 2*m3;
    let t6 = x.w*y.w + (t5 >> 15) + 8192*m3;
    return reduce(F((u32(t4) & 32767u) | ((u32(t5) & 32767u) << 15), u32(t6)));
}

var<workgroup> tile: array<F, 2048>;
fn rev(v: u32) -> u32 { return reverseBits(v) >> 21; }
// Forward transform ends in bit-reversed slot order. Inverse consumes
// exactly that order. Each stage partitions all 2048 cells into pairs.
fn forward(t: u32) {
    for (var d = N/2; d > 0u; d >>= 1) {
        workgroupBarrier();
        for (var i = t; i < N/2; i += WG) {
            let j = i/d;
            let at = i+j*d;
            let a = tile[at];
            let b = mul(tile[at+d], table[N/(d*2u)+j]);
            tile[at] = add(a,b);
            tile[at+d] = sub(a,b);
        }
    }
    workgroupBarrier();
}
fn inverse(t: u32) {
    for (var d = 1u; d <= N/2; d <<= 1) {
        workgroupBarrier();
        for (var i = t; i < N/2; i += WG) {
            let j = i/d;
            let at = i+j*d;
            let a = tile[at];
            let b = tile[at+d];
            tile[at] = add(a,b);
            tile[at+d] = mul(sub(a,b), table[N+N/(d*2u)+j]);
        }
    }
    workgroupBarrier();
    for (var i = t; i < N; i += WG) { tile[i] = mul(tile[i], R_N); }
    workgroupBarrier();
}

@compute @workgroup_size(256)
fn prepare(@builtin(local_invocation_index) t: u32, @builtin(workgroup_id) group: vec3u) {
    let base = group.x*N;
    for (var i = t; i < N; i += WG) {
        tile[i] = mul(unpack(polys[base+i]), select(R2, R2_N, group.x >= 8u));
    }
    forward(t);
    for (var i = t; i < N; i += WG) { polys[base+i] = tile[rev(i)]; }
    for (var i = group.x*WG+t; i < 2u*job.blocks*N; i += (8u+(job.rows+N-1u)/N)*WG) {
        probes[i] = mul(unpack(probes[i]), R2);
    }
}

// Compute the column mask spectra for this bounded batch of blocks.
@compute @workgroup_size(256)
fn columns(@builtin(local_invocation_index) t: u32, @builtin(workgroup_id) group: vec3u) {
    let col = job.first*N + group.x;
    var sums: array<F, 8>;
    if (col < job.cols) {
        for (var tb = 0u; tb*N < job.rows; tb++) {
            workgroupBarrier();
            for (var i = t; i < N; i += WG) {
                let row = tb*N + ((N-i)&(N-1u));
                var w = 0i;
                if (row < job.rows) {
                    let p = row*job.cols + col;
                    w = extractBits(i32(weights[p/4u]), 8u*(p%4u), 8u);
                }
                tile[i] = signed(select(-w, w, i == 0u));
            }
            forward(t);
            for (var i = t; i < N; i += WG) {
                sums[i/WG] = add(sums[i/WG], mul(tile[rev(i)], polys[(8u+tb)*N+i]));
            }
        }
    }
    for (var i = t; i < N; i += WG) {
        scratch[(group.x/N*N+i)*N+group.x%N] = sums[i/WG];
    }
}

// Under R=1 only a single row contributes to each input. Keep its entire
// spectrum on device so the two signs can read different rotations in place.
@compute @workgroup_size(256)
fn rows(@builtin(local_invocation_index) t: u32, @builtin(workgroup_id) group: vec3u) {
    let base = group.x*N;
    for (var i = t; i < N; i += WG) { tile[i] = scratch[base+i]; }
    forward(t);
    for (var i = t; i < N; i += WG) { scratch[base+i] = tile[rev(i)]; }
}

fn rotated(i: u32, h: u32) -> u32 { return (((2u*i+1u)*h) & (2u*N-1u)) >> 1; }
fn signed_slot(i: u32, neg: bool) -> u32 { return select(i, N-1u-i, neg); }

// One group per (block, sign). Steps run backwards. The first step has
// no incoming mask, hence no digits and no contribution to the adjoint.
// Each invocation owns the same slots in result across every step.
@compute @workgroup_size(256)
fn chain(@builtin(local_invocation_index) t: u32, @builtin(workgroup_id) group: vec3u) {
    let block = job.first + group.x/2u;
    let sign = group.x & 1u;
    let neg = sign != 0u;
    let mask = (sign*job.blocks+block)*N;
    let adj = (job.blocks + (block*2u+sign)*8u)*N*2u;
    let base = group.x/2u*N*N;
    if (job.hi < N/2) {
        for (var i = t; i < N; i += WG) { tile[i] = unpack(result[mask+i]); }
    }
    for (var k = job.hi; k > job.lo;) {
        k--;
        let h = table[2u*N+k].x;
        var acc: array<F, 8>;
        for (var s = t; s < N; s += WG) {
            let so = signed_slot(s,neg);
            acc[s/WG] = scratch[base+so*N+signed_slot(rotated(so,h),neg)];
        }
        if (k+1u < N/2) {
            workgroupBarrier();
            var digits: array<vec2u, 8>;
            for (var i = t; i < N; i += WG) {
                let e = (i*3277u) & (2u*N-1u); // 5^-1 mod 4096
                let raw = tile[e%N];
                let a = select(raw, sub(F(0u),raw), e >= N);
                let v = select(a, minus(a,Q), less(HALF_Q,a));
                // Add 128 in the first seven bytes. Carries implement the
                // centered radix-256 decomposition, including negative v.
                let b = plus(v, F(0x00808080u,0x02020202u));
                digits[i/WG] = pack(b);
            }
            for (var l = 0u; l < 8u; l++) {
                workgroupBarrier();
                for (var i = t; i < N; i += WG) {
                    let word = digits[i/WG][l/4u];
                    let digit = select(i32((word >> (8u*(l%4u))) & 255u)-128,
                                        i32(word << 4) >> 28, l == 7u);
                    tile[i] = signed(digit);
                }
                forward(t);
                for (var s = t; s < N; s += WG) {
                    let so = signed_slot(s,neg);
                    let d = tile[rev(s)];
                    acc[s/WG] = add(acc[s/WG], mul(d,polys[l*N+so]));
                    let p = (block*N+rotated(s,h))*2u;
                    let off = adj + (l*N+so)*2u;
                    for (var j = 0u; j < 2u; j++) {
                        result[off+j] = pack(add(unpack(result[off+j]), mul(d,probes[p+j])));
                    }
                }
            }
        }
        workgroupBarrier();
        for (var s = t; s < N; s += WG) { tile[rev(s)] = acc[s/WG]; }
        inverse(t);
    }
    for (var i = t; i < N; i += WG) { result[mask+i] = pack(tile[i]); }
}
