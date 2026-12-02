// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Three-custodian service for the nonlinear ops of a dark forward pass (`RMS_NORM`, `RMS_SCALE`, `SILU`, `SWIGLU`,
//! `GEGLU`, `SOFT_MAX`, `SOFT_MAX_TREE`).
//!
//! One OS process per custodian (`--custodian i --dir D`). The three form the `UnixStream` mesh of
//! `bonsai27b_full_layer0_3proc/net.rs` under `D` and connect to the client at `D/client.sock`; the client is the
//! llama.cpp `Dark-PoUW` hook (`tools/dark-pouw/dark-nonlin-client.cpp` on the llama.cpp branch) or `--selftest`.
//! The default DNL4 interface accepts RHOS-masked inputs on two residue planes. The
//! custodians evaluate with quadratic extension tags in both planes and flush their
//! checks before the client validates MAC2 and releases the output.
//! DNL3 and DNL2 support the earlier single-plane clients.
//!
//! Frame header (little-endian): version, `op: u8`, `rows: u32`, `cols: u32`.
//! DNL4 carries public array lengths and masks; the parties exchange the input masks
//! on the sockets. Ops: 1 RMS_NORM (input at
//! `2^24`, `x'` at `2^20`, `c`), 2 `SILU` (`g`), 3 `SWIGLU` (`g`, `u`), 4 `SOFT_MAX` (`s`, mask), 5 `RMS_SCALE` (`x'` at
//! `2^20`, `c`; the output is the `rows` per-row scalars, which the client multiplies in after its projection), 6
//! `GEGLU` (`g`, `u`), 7 `SOFT_MAX_TREE` (`s`, then `b: u32` and `b` parent indices `u32`, `u32::MAX` for a node on the
//! cached prefix: the custodians build the tree-attention mask themselves, [`ops::tree_mask`]), 0 quit (reply: stats
//! JSON).
//!
//! `--selftest [--weaken C] [--tamper CLASS:CUSTODIAN]` runs the client side here: random inputs in the op windows,
//! all seven ops, outputs against an `f64` reference.

use dark_pouw as protocol_api;
#[allow(dead_code, unused_imports)]
#[path = "bonsai27b_full_layer0_3proc/mpc.rs"]
mod mpc;
#[allow(dead_code)]
#[path = "bonsai27b_full_layer0_3proc/net.rs"]
mod net;
#[allow(dead_code)]
#[path = "dark_custodiand/ops.rs"]
mod ops;

use dark_nonlin::field61::{fp61_add, fp61_mul, P61};
use mpc::*;
use net::*;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

pub const OP_QUIT: u8 = 0;
pub const OP_RMS_NORM: u8 = 1;
pub const OP_SILU: u8 = 2;
pub const OP_SWIGLU: u8 = 3;
pub const OP_SOFT_MAX: u8 = 4;
pub const OP_RMS_SCALE: u8 = 5;
pub const OP_GEGLU: u8 = 6;
pub const OP_SOFT_MAX_TREE: u8 = 7;
const OP_NAMES: [&str; 8] = ["quit", "rms_norm", "silu", "swiglu", "soft_max", "rms_scale", "geglu", "soft_max_tree"];

fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

fn urandom32() -> [u8; 32] {
    use std::io::Read;
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    b
}

struct Reader<'a> {
    b: &'a [u8],
    o: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.o.checked_add(n).ok_or("invalid request length")?;
        let bytes = self.b.get(self.o..end).ok_or("request frame truncated")?;
        self.o = end;
        Ok(bytes)
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u32s(&mut self) -> Result<Vec<u32>, String> {
        let n = self.u32()? as usize;
        Ok(self.take(n.checked_mul(4).ok_or("invalid count")?)?.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect())
    }
    fn arr(&mut self) -> Result<Vec<u64>, String> {
        let n = u64::from_le_bytes(self.take(8)?.try_into().unwrap());
        if n > (net::MAX_FRAME / 8) as u64 { return Err("oversized array".into()); }
        let v = dec_u64(self.take(8 * n as usize)?)?;
        if v.iter().any(|&x| x >= P61) { return Err("share outside Fp61".into()); }
        Ok(v)
    }
}

// ------------------------------------------------------------------------------------------------------
// Custodian
// ------------------------------------------------------------------------------------------------------

fn custodian_main(args: &[String]) -> Result<(), String> {
    let id: usize = arg(args, "--custodian").unwrap().parse().map_err(|_| "bad --custodian")?;
    let dir = PathBuf::from(arg(args, "--dir").ok_or("--dir missing")?);
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    dark_pouw::par::set_num_threads(threads);
    let mut net = Mesh::start(id, &dir, false).map_err(|e| format!("mesh: {e}"))?;
    let pair = net.pair_seeds()?;
    let mut p = Party::new(net, pair, urandom32());
    p.trunc_dual = args.iter().any(|a| a == "--trunc-dual");
    p.spline_dual = args.iter().any(|a| a == "--spline-dual");
    #[cfg(feature = "fault-injection")]
    { p.tamper = arg(args, "--tamper"); }
    #[cfg(feature = "fault-injection")]
    if let Some(ws) = arg(args, "--weaken") {
        for w in ws.split(',') {
            match w {
                "mac" => p.checks.mac = false,
                "sacrifice" => p.checks.sacrifice = false,
                "dual" => p.checks.dual = false,
                "range" => p.checks.range = false,
                "bind" => p.checks.bind = false,
                "bits" => p.checks.bits = false,
                _ => return Err(format!("unknown --weaken {w}")),
            }
        }
    }
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    let allow_legacy = args.iter().any(|a| a == "--allow-legacy-dnl");
    let mut ops_done = [0u64; 8];
    let mut elems = [0u64; 8];
    let mut op_ms = [0f64; 8];
    loop {
        let req = p.net.client.recv().map_err(|e| format!("client: {e}"))?;
        let mut r = Reader { b: &req, o: 0 };
        let magic = r.take(4)?;
        let (two_plane, masked_in) = match magic {
            b"DNL4" => (true, true),
            b"DNL3" if allow_legacy => (false, true),
            b"DNL2" if allow_legacy => (false, false),
            _ => return Err("bad request magic".into()),
        };
        let op = r.take(1)?[0];
        let (rows, cols) = (r.u32()? as usize, r.u32()? as usize);
        if op != OP_QUIT && (rows == 0 || cols == 0) {
            return Err("empty shape".into());
        }
        if rows.checked_mul(cols).is_none_or(|n| n > net::MAX_FRAME / 16) {
            return Err("request dimensions exceed frame limit".into());
        }
        // RMS_NORM and SOFT_MAX rows: the rsqrt keeps >= 18 fraction bits up to 8192 entries
        if matches!(op, OP_RMS_NORM | OP_RMS_SCALE | OP_SOFT_MAX | OP_SOFT_MAX_TREE) && cols > 8192 {
            return Err("rows longer than 8192 entries".into());
        }
        let t0 = Instant::now();
        let name = OP_NAMES.get(op as usize).copied().ok_or("unknown op")?;
        if op == OP_QUIT {
            p.stage("done");
            let stages: Vec<String> =
                p.net.stats.iter().map(|(k, s)| format!("\"{k}\":{{\"ms\":{:.1},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{}}}", s.ms, s.online_sent, s.offline_sent, s.rounds)).collect();
            let per: Vec<String> = (1..OP_NAMES.len()).map(|o| format!("\"{}\":{{\"calls\":{},\"elements\":{},\"ms\":{:.1}}}", OP_NAMES[o], ops_done[o], elems[o], op_ms[o])).collect();
            let peer = p.net.peer_bytes();
            let json = format!(
                "{{\"id\":{id},\"threads\":{threads},\"ops\":{{{}}},\"spline_gates\":{},\"mac_checked\":{},\"sacrificed\":{},\"range_checked\":{},\"tamper_fired\":{},\"peer_bytes\":[{}],\"client_bytes\":{{\"sent\":{},\"recv\":{}}},\"stages\":{{{}}}}}",
                per.join(","),
                p.spline_gates,
                p.mac_checked,
                p.sacrificed,
                p.range_checked,
                p.tamper_fired(),
                peer.iter().map(|(s, r)| format!("{{\"sent\":{s},\"recv\":{r}}}")).collect::<Vec<_>>().join(","),
                p.net.client.sent,
                p.net.client.recv,
                stages.join(","),
            );
            p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
            return Ok(());
        }
        p.stage(&format!("{name}_in"));
        if two_plane {
            use mpc::ring::{Arith, Aw, ZmExt2};
            let masked_arrays_zm = |p: &mut Party, r: &mut Reader<'_>, want: &[usize]| -> Result<Vec<Aw<ZmExt2>>, String> {
                let k = r.u32()? as usize;
                if k != want.len() {
                    return Err(format!("{name}: array count {k}, expected {}", want.len()));
                }
                let mut lens = Vec::with_capacity(k);
                let mut total = 0usize;
                for &w in want {
                    let n = u64::from_le_bytes(r.take(8)?.try_into().unwrap()) as usize;
                    if n != w {
                        return Err(format!("{name}: shape {n}, expected {w}"));
                    }
                    lens.push(n);
                    total += n;
                }
                if total > net::MAX_FRAME / 16 { return Err("masked input exceeds frame limit".into()); }
                let all = p.recv_masked_input_r::<ZmExt2>(total, name)?;
                let mut out = Vec::with_capacity(k);
                let mut off = 0;
                for n in lens {
                    out.push(all.range(off..off + n));
                    off += n;
                }
                Ok(out)
            };
            let y: Aw<ZmExt2> = match op {
                OP_RMS_NORM => {
                    let mut a = masked_arrays_zm(&mut p, &mut r, &[rows * cols, rows * cols, rows])?;
                    let (xa, x20a, ca) = (a.remove(0), a.remove(0), a.remove(0));
                    p.stage(name);
                    ops::rms_norm_zm(&mut p, &xa, &x20a, &ca, cols)
                }
                OP_RMS_SCALE => {
                    let mut a = masked_arrays_zm(&mut p, &mut r, &[rows * cols, rows])?;
                    let (x20a, ca) = (a.remove(0), a.remove(0));
                    p.stage(name);
                    ops::rms_scale_zm(&mut p, &x20a, &ca, cols)
                }
                OP_GEGLU => {
                    let mut a = masked_arrays_zm(&mut p, &mut r, &[rows * cols, rows * cols])?;
                    let (ga, ua) = (a.remove(0), a.remove(0));
                    p.stage(name);
                    ops::geglu_op_zm(&mut p, &ga, &ua)
                }
                OP_SOFT_MAX_TREE => {
                    let sa = masked_arrays_zm(&mut p, &mut r, &[rows * cols])?.remove(0);
                    let parents = r.u32s()?;
                    if parents.is_empty() || cols < parents.len() {
                        return Err("soft_max_tree: shape".into());
                    }
                    let masked = ops::tree_mask(&parents, cols - parents.len(), rows, cols)?;
                    p.stage(name);
                    ops::soft_max_zm(&mut p, &sa, &masked, cols)
                }
                OP_SILU => {
                    let ga = masked_arrays_zm(&mut p, &mut r, &[rows * cols])?.remove(0);
                    p.stage(name);
                    ops::silu_op_zm(&mut p, &ga)
                }
                OP_SWIGLU => {
                    let mut a = masked_arrays_zm(&mut p, &mut r, &[rows * cols, rows * cols])?;
                    let (ga, ua) = (a.remove(0), a.remove(0));
                    p.stage(name);
                    ops::swiglu_op_zm(&mut p, &ga, &ua)
                }
                OP_SOFT_MAX => {
                    let sa = masked_arrays_zm(&mut p, &mut r, &[rows * cols])?.remove(0);
                    let masked = dec_bits(r.take((rows * cols).div_ceil(8))?, rows * cols);
                    if masked.chunks_exact(cols).any(|row| row.iter().all(|&m| m)) {
                        return Err("soft_max: a fully masked row".into());
                    }
                    p.stage(name);
                    ops::soft_max_zm(&mut p, &sa, &masked, cols)
                }
                _ => return Err(format!("unknown op {op}")),
            };
            p.stage("out");
            let mut yv = y.v.clone();
            if p.fire("output") && !yv.is_empty() {
                yv[0] = ZmExt2::add(yv[0], ZmExt2::from_i128(TAMPER_DELTA as i128));
            }
            p.open_to_client_r::<ZmExt2>(name, ops::OUT_FRAC, &yv);
            p.send_output_macs_r::<ZmExt2>(&y);
            ops_done[op as usize] += 1;
            elems[op as usize] += (rows * cols) as u64;
            op_ms[op as usize] += t0.elapsed().as_secs_f64() * 1e3;
            continue;
        }
        // DNL3: receive all op input arrays via pair-seeded RHOS masked input (prevents input mauling before auth3).
        let masked_arrays = |p: &mut Party, r: &mut Reader<'_>, want: &[usize]| -> Result<Vec<Au>, String> {
            let k = r.u32()? as usize;
            if k != want.len() {
                return Err(format!("{name}: array count {k}, expected {}", want.len()));
            }
            let mut lens = Vec::with_capacity(k);
            let mut total = 0usize;
            for &w in want {
                let n = u64::from_le_bytes(r.take(8)?.try_into().unwrap()) as usize;
                if n != w {
                    return Err(format!("{name}: shape {n}, expected {w}"));
                }
                lens.push(n);
                total += n;
            }
            if total > net::MAX_FRAME / 8 { return Err("masked input exceeds frame limit".into()); }
            let all = p.recv_masked_input(total, name)?;
            let mut out = Vec::with_capacity(k);
            let mut off = 0;
            for n in lens {
                out.push(all.range(off..off + n));
                off += n;
            }
            Ok(out)
        };
        let y = match op {
            OP_RMS_NORM => {
                let (xa, x20a, ca) = if masked_in {
                    let mut a = masked_arrays(&mut p, &mut r, &[rows * cols, rows * cols, rows])?;
                    (a.remove(0), a.remove(0), a.remove(0))
                } else {
                    let (x, x20, c) = (r.arr()?, r.arr()?, r.arr()?);
                    if x.len() != rows * cols || x20.len() != rows * cols || c.len() != rows {
                        return Err("rms_norm: shape".into());
                    }
                    (p.auth3(&x), p.auth3(&x20), p.auth3(&c))
                };
                p.stage(name);
                ops::rms_norm(&mut p, &xa, &x20a, &ca, cols)
            }
            OP_RMS_SCALE => {
                let (x20a, ca) = if masked_in {
                    let mut a = masked_arrays(&mut p, &mut r, &[rows * cols, rows])?;
                    (a.remove(0), a.remove(0))
                } else {
                    let (x20, c) = (r.arr()?, r.arr()?);
                    if x20.len() != rows * cols || c.len() != rows {
                        return Err("rms_scale: shape".into());
                    }
                    (p.auth3(&x20), p.auth3(&c))
                };
                p.stage(name);
                ops::rms_scale(&mut p, &x20a, &ca, cols)
            }
            OP_GEGLU => {
                let (ga, ua) = if masked_in {
                    let mut a = masked_arrays(&mut p, &mut r, &[rows * cols, rows * cols])?;
                    (a.remove(0), a.remove(0))
                } else {
                    let (g, u) = (r.arr()?, r.arr()?);
                    if g.len() != rows * cols || u.len() != rows * cols {
                        return Err("geglu: shape".into());
                    }
                    (p.auth3(&g), p.auth3(&u))
                };
                p.stage(name);
                ops::geglu_op(&mut p, &ga, &ua)
            }
            OP_SOFT_MAX_TREE => {
                let sa = if masked_in {
                    masked_arrays(&mut p, &mut r, &[rows * cols])?.remove(0)
                } else {
                    let s = r.arr()?;
                    if s.len() != rows * cols {
                        return Err("soft_max_tree: shape".into());
                    }
                    p.auth3(&s)
                };
                let parents = r.u32s()?;
                if parents.is_empty() || cols < parents.len() {
                    return Err("soft_max_tree: shape".into());
                }
                let masked = ops::tree_mask(&parents, cols - parents.len(), rows, cols)?;
                p.stage(name);
                ops::soft_max(&mut p, &sa, &masked, cols)
            }
            OP_SILU => {
                let ga = if masked_in {
                    masked_arrays(&mut p, &mut r, &[rows * cols])?.remove(0)
                } else {
                    let g = r.arr()?;
                    if g.len() != rows * cols {
                        return Err("silu: shape".into());
                    }
                    p.auth3(&g)
                };
                p.stage(name);
                ops::silu_op(&mut p, &ga)
            }
            OP_SWIGLU => {
                let (ga, ua) = if masked_in {
                    let mut a = masked_arrays(&mut p, &mut r, &[rows * cols, rows * cols])?;
                    (a.remove(0), a.remove(0))
                } else {
                    let (g, u) = (r.arr()?, r.arr()?);
                    if g.len() != rows * cols || u.len() != rows * cols {
                        return Err("swiglu: shape".into());
                    }
                    (p.auth3(&g), p.auth3(&u))
                };
                p.stage(name);
                ops::swiglu_op(&mut p, &ga, &ua)
            }
            OP_SOFT_MAX => {
                let sa = if masked_in {
                    masked_arrays(&mut p, &mut r, &[rows * cols])?.remove(0)
                } else {
                    let s = r.arr()?;
                    if s.len() != rows * cols {
                        return Err("soft_max: shape".into());
                    }
                    p.auth3(&s)
                };
                let masked = dec_bits(r.take((rows * cols).div_ceil(8))?, rows * cols);
                if masked.chunks_exact(cols).any(|row| row.iter().all(|&m| m)) {
                    return Err("soft_max: a fully masked row".into());
                }
                p.stage(name);
                ops::soft_max(&mut p, &sa, &masked, cols)
            }
            _ => return Err(format!("unknown op {op}")),
        };
        // every opening and zero test of this op is MAC-checked before the output leaves
        p.stage("out");
        let mut yv = y.v.clone();
        if p.fire("output") {
            yv[0] = fp61_add(yv[0], TAMPER_DELTA);
        }
        p.open_to_client(name, ops::OUT_FRAC, &yv);
        p.send_output_macs(&y);
        ops_done[op as usize] += 1;
        elems[op as usize] += (rows * cols) as u64;
        op_ms[op as usize] += t0.elapsed().as_secs_f64() * 1e3;
    }
}

// ------------------------------------------------------------------------------------------------------
// Self-test client (the same protocol as the llama.cpp hook's client)
// ------------------------------------------------------------------------------------------------------

struct Client {
    /// Client-side output MAC check (off only in a weakened `mac` run of the suite).
    check_mac: bool,
    /// Two-plane `ZmExt2` (`DNL4`: `trunc_rns` + `spline_v2` + 2-step exponent-seeded `rsqrt_exp_zm`, default) vs legacy `DNL3` (`Fp61`).
    two_plane: bool,
    links: Vec<Link>,
    children: Vec<Child>,
    dir: PathBuf,
}

fn fp_of(v: f64, frac: u32) -> u64 {
    fp_from_i128((v * (2f64).powi(frac as i32)).round() as i128)
}

impl Client {
    fn start(threads: usize, cfg: &[(usize, Vec<String>)]) -> Result<Self, String> {
        let dir = std::env::temp_dir().join(format!("dnl-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
        std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
        let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
        let exe = std::env::current_exe().map_err(|e| e.to_string())?;
        let two_plane = !cfg.iter().any(|(_, a)| a.iter().any(|x| x == "--trunc-bits" || x == "--trunc-dual" || x == "--spline-dual"));
        let mut children = Vec::new();
        for i in 0..3 {
            let mut c = Command::new(&exe);
            c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(["--threads", &threads.to_string()]);
            if !two_plane { c.arg("--allow-legacy-dnl"); }
            for (who, extra) in cfg {
                if *who == i || *who == usize::MAX {
                    c.args(extra);
                }
            }
            c.stderr(std::fs::File::create(dir.join(format!("custodian{i}.err"))).map_err(|e| e.to_string())?);
            children.push(c.spawn().map_err(|e| e.to_string())?);
        }
        let mut links: Vec<Option<Link>> = vec![None, None, None];
        for _ in 0..3 {
            let (s, _) = listener.accept().map_err(|e| e.to_string())?;
            let mut l = Link::new(s).map_err(|e| e.to_string())?;
            let hello = l.recv().map_err(|e| e.to_string())?;
            let [id] = hello.as_slice() else { return Err("invalid custodian hello".into()); };
            let id = usize::from(*id);
            if id >= links.len() || links[id].is_some() { return Err("unexpected custodian id".into()); }
            links[id] = Some(l);
        }
        let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
        for l in links.iter_mut() {
            if l.recv().map_err(|e| e.to_string())? != b"READY" {
                return Err("custodian did not send READY".into());
            }
        }
        let check_mac = !cfg.iter().any(|(_, a)| a.windows(2).any(|w| w[0] == "--weaken" && w[1].split(',').any(|c| c == "mac")));
        Ok(Self { check_mac, two_plane, links, children, dir })
    }

    /// Send one op, receive the opened output and check its MAC. `Err` on a custodian abort or a MAC mismatch.
    fn call(&mut self, op: u8, rows: usize, cols: usize, arrays: &[Vec<u64>], mask: Option<&[bool]>) -> Result<Vec<f64>, String> {
        let tail = mask.map(enc_bits);
        self.call_raw(op, rows, cols, arrays, tail.as_deref())
    }

    /// [`Client::call`] with the op's public tail (mask bits, tree parents) already encoded, using `DNL4` (two-plane
    /// `ZmExt2` `trunc_rns` + `spline_v2` + 2-step `rsqrt_exp_zm`, default) or `DNL3` (`Fp61`) pair-seeded `RHOS` input.
    fn call_raw(&mut self, op: u8, rows: usize, cols: usize, arrays: &[Vec<u64>], tail: Option<&[u8]>) -> Result<Vec<f64>, String> {
        let mut flat: Vec<u64> = Vec::with_capacity(arrays.iter().map(|a| a.len()).sum());
        for a in arrays {
            flat.extend_from_slice(a);
        }
        let mut hdr = if self.two_plane { b"DNL4".to_vec() } else { b"DNL3".to_vec() };
        hdr.push(op);
        hdr.extend_from_slice(&(rows as u32).to_le_bytes());
        hdr.extend_from_slice(&(cols as u32).to_le_bytes());
        hdr.extend_from_slice(&(arrays.len() as u32).to_le_bytes());
        for a in arrays {
            hdr.extend_from_slice(&(a.len() as u64).to_le_bytes());
        }
        if let Some(tl) = tail {
            hdr.extend_from_slice(tl);
        }
        for i in 0..3 {
            self.links[i].send(&hdr).map_err(|e| e.to_string())?;
        }
        let n = if op == OP_RMS_SCALE { rows } else { rows * cols };
        if self.two_plane {
            use mpc::ring::{Arith, AuthRing, ZmExt2};
            let flat_zm: Vec<(u64, u64)> = flat.iter().map(|&x| ZmExt2::from_i128(fp_signed(x))).collect();
            let rho_ok = mpc::client_masked_input_r::<ZmExt2>(&mut self.links, &flat_zm)?;
            let outs: Result<Vec<Vec<u8>>, _> = self.links.iter_mut().map(|l| l.recv()).collect();
            let outs = outs.map_err(|e| format!("CUSTODIAN_ABORT ({e})"))?;
            let parse = |m: &[u8]| -> Option<(u32, Vec<(u64, u64)>)> {
                let tl = u32::from_le_bytes(m.get(..4)?.try_into().ok()?) as usize;
                if m.len() < 8 + tl || (m.len() - 8 - tl) % 16 != 0 {
                    return None;
                }
                Some((u32::from_le_bytes(m[4 + tl..8 + tl].try_into().ok()?), ZmExt2::dec(&m[8 + tl..]).ok()?))
            };
            let parts: Vec<_> = outs.iter().map(|m| parse(m)).collect::<Option<Vec<_>>>().ok_or("CLIENT_FRAME_REJECT")?;
            if parts.iter().any(|p| p.1.len() != n) {
                return Err("CLIENT_SHAPE_REJECT".into());
            }
            let y: Vec<(u64, u64)> = (0..n).map(|i| ZmExt2::add(ZmExt2::add(parts[0].1[i], parts[1].1[i]), parts[2].1[i])).collect();
            let macs: Result<Vec<Vec<u8>>, _> = self.links.iter_mut().map(|l| l.recv()).collect();
            let macs = macs.map_err(|e| format!("CUSTODIAN_ABORT ({e})"))?;
            if self.check_mac && !(rho_ok && mpc::client_verify_output_macs_r::<ZmExt2>(&y, &macs)) {
                return Err("CLIENT_MAC_REJECT".into());
            }
            if parts.iter().any(|p| p.0 != ops::OUT_FRAC) {
                return Err("CLIENT_FRAC_REJECT".into());
            }
            let pinv = dark_nonlin::rns_trunc::p61_inv_mod_m61();
            return Ok(y.iter().map(|&(a, b)| dark_nonlin::rns_trunc::crt_centered(a, b, pinv) as f64 / (2f64).powi(ops::OUT_FRAC as i32)).collect());
        }
        let rho_ok = mpc::client_masked_input_r::<mpc::ring::Fp61>(&mut self.links, &flat)?;
        let outs: Result<Vec<Vec<u8>>, _> = self.links.iter_mut().map(|l| l.recv()).collect();
        let outs = outs.map_err(|e| format!("CUSTODIAN_ABORT ({e})"))?;
        let parse = |m: &[u8]| -> Option<(u32, Vec<u64>)> {
            let tl = u32::from_le_bytes(m.get(..4)?.try_into().ok()?) as usize;
            if m.len() < 8 + tl || (m.len() - 8 - tl) % 8 != 0 {
                return None;
            }
            Some((u32::from_le_bytes(m[4 + tl..8 + tl].try_into().ok()?), dec_u64(&m[8 + tl..]).ok()?))
        };
        let parts: Vec<_> = outs.iter().map(|m| parse(m)).collect::<Option<Vec<_>>>().ok_or("CLIENT_FRAME_REJECT")?;
        if parts.iter().any(|p| p.1.len() != n) {
            return Err("CLIENT_SHAPE_REJECT".into());
        }
        let y: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(parts[0].1[i], parts[1].1[i]), parts[2].1[i])).collect();
        let macs: Result<Vec<Vec<u8>>, _> = self.links.iter_mut().map(|l| l.recv()).collect();
        let macs = macs.map_err(|e| format!("CUSTODIAN_ABORT ({e})"))?;
        if self.check_mac && !(rho_ok && client_mac_check(&y, &macs)) {
            return Err("CLIENT_MAC_REJECT".into());
        }
        if parts.iter().any(|p| p.0 != ops::OUT_FRAC) {
            return Err("CLIENT_FRAC_REJECT".into());
        }
        Ok(y.iter().map(|&v| fp_signed(v) as f64 / (2f64).powi(ops::OUT_FRAC as i32)).collect())
    }

    fn quit(mut self) -> Result<Vec<String>, String> {
        let mut stats = Vec::new();
        for l in self.links.iter_mut() {
            let mut m = (if self.two_plane { b"DNL4" } else { b"DNL3" }).to_vec();
            m.push(OP_QUIT);
            m.extend_from_slice(&[0u8; 8]);
            l.send(&m).map_err(|e| e.to_string())?;
        }
        for l in self.links.iter_mut() {
            let s = l.recv().map_err(|e| e.to_string())?;
            stats.push(String::from_utf8_lossy(&s[5..]).to_string());
        }
        for c in self.children.iter_mut() {
            let st = c.wait().map_err(|e| e.to_string())?;
            if !st.success() {
                return Err(format!("custodian exited with {st}"));
            }
        }
        let _ = std::fs::remove_dir_all(&self.dir);
        Ok(stats)
    }

    /// Stop the custodians after a failed call; returns their stderr.
    fn abort(mut self) -> String {
        for c in self.children.iter_mut() {
            if c.try_wait().ok().flatten().is_none() {
                let _ = c.kill();
            }
            let _ = c.wait();
        }
        let err: String = (0..3).map(|i| std::fs::read_to_string(self.dir.join(format!("custodian{i}.err"))).unwrap_or_default()).collect();
        let _ = std::fs::remove_dir_all(&self.dir);
        err
    }
}

/// Zero-`Delta`-leak client output verification (`MAC2`).
fn client_mac_check(y: &[u64], macs: &[Vec<u8>]) -> bool {
    mpc::client_verify_output_macs_r::<mpc::ring::Fp61>(y, macs)
}

/// Deterministic test inputs.
struct Lcg(u64);
impl Lcg {
    fn f(&mut self) -> f64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 11) as f64) / ((1u64 << 53) as f64)
    }
}

/// The client's RMS_NORM / RMS_SCALE encoding of `rows x d` values: per row `x' = x 2^-e` at `2^24` and at `2^20`, and
/// `c = d eps 2^-2e` at `2^32`, with `e = max(e_x, e_c)` as in the llama.cpp client (`max |x'|` in `(1/2, 1]`, or the
/// smallest `e` with `c < d / 2`).
fn rms_encode(x: &[f64], d: usize, eps: f64) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    let (mut xs, mut x20, mut cs) = (Vec::new(), Vec::new(), Vec::new());
    for row in x.chunks_exact(d) {
        let amax = row.iter().fold(0f64, |m, v| m.max(v.abs()));
        // an all-zero row: no exponent from x, e_c alone sets the scale
        let ex = if amax > 0.0 { amax.log2().ceil() as i32 } else { i32::MIN };
        let mut ec = (eps.log2() / 2.0).floor() as i32 + 1;
        while d as f64 * eps * (2f64).powi(-2 * (ec - 1)) < d as f64 / 2.0 {
            ec -= 1;
        }
        while d as f64 * eps * (2f64).powi(-2 * ec) >= d as f64 / 2.0 {
            ec += 1;
        }
        let e = ex.max(ec);
        let sc = (2f64).powi(-e);
        xs.extend(row.iter().map(|&v| fp_of(v * sc, ops::X_FRAC)));
        x20.extend(row.iter().map(|&v| fp_of(v * sc, 20)));
        cs.push(fp_of(d as f64 * eps * sc * sc, 32));
    }
    (xs, x20, cs)
}

/// Every op named in `sel` on one batch: per op the max abs error against `f64`, and every output (concatenated).
fn run_ops(c: &mut Client, seed: u64, sel: &[String]) -> Result<(Vec<(&'static str, f64, usize)>, Vec<f64>), String> {
    let on = |n: &str| sel.iter().any(|x| x == n);
    let mut g = Lcg(seed);
    let mut res = Vec::new();
    let mut outs: Vec<f64> = Vec::new();
    // RMS_NORM and RMS_SCALE: 3 rows of 5120 with an outlier, one row of tiny values
    if on("rms_norm") || on("rms_scale") {
        let (rows, d) = (3usize, 5120usize);
        let eps: f64 = 1e-6;
        let mut x = vec![0f64; rows * d];
        for (i, v) in x.iter_mut().enumerate() {
            let r = i / d;
            *v = (g.f() * 2.0 - 1.0) * [3.0, 0.05, 900.0][r];
        }
        x[2 * d + 17] = 4800.0;
        // a fourth row of near-zero values, where the eps term dominates (seen in real q/k norm inputs), and a fifth with
        // a single nonzero entry (output sqrt(d) = 71.6, the largest RMS_NORM output)
        let rows = 5usize;
        x.extend((0..d).map(|_| (g.f() * 2.0 - 1.0) * 2.5e-4));
        x.extend((0..d).map(|j| if j == 77 { 1024.0 } else { 0.0 }));
        let (xs, x20, cs) = rms_encode(&x, d, eps);
        let err_of = |y: &[f64], name: &str| {
            let mut err = 0f64;
            for r in 0..rows {
                let row = &x[r * d..(r + 1) * d];
                let inv = 1.0 / (row.iter().map(|v| v * v).sum::<f64>() / d as f64 + eps).sqrt();
                let (mut ra, mut big) = (0f64, 0f64);
                for j in 0..d {
                    ra = ra.max((y[r * d + j] - row[j] * inv).abs());
                    big = big.max((row[j] * inv).abs());
                }
                if std::env::var("DNL_VERBOSE").is_ok() {
                    eprintln!("{name} row {r}: max abs err {ra:.3e}, max |y| {big:.2}, scale ratio y/ref at j=0: {:.6}", y[r * d] / (row[0] * inv));
                }
                err = err.max(ra);
            }
            err
        };
        if on("rms_norm") {
            let y = c.call(OP_RMS_NORM, rows, d, &[xs.clone(), x20.clone(), cs.clone()], None)?;
            res.push(("rms_norm", err_of(&y, "rms_norm"), rows * d));
            outs.extend(&y);
        }
        if on("rms_scale") {
            // the deferred norm: the custodians return s' = 2^e / rms(x) per row and the client multiplies its own x'
            // (exact, it is the client's value) by it, here before a projection, in a model after one
            let s = c.call(OP_RMS_SCALE, rows, d, &[x20, cs], None)?;
            let y: Vec<f64> = (0..rows * d).map(|i| fp_signed(xs[i]) as f64 / (2f64).powi(ops::X_FRAC as i32) * s[i / d]).collect();
            res.push(("rms_scale", err_of(&y, "rms_scale"), rows));
            outs.extend(&s);
        }
    }
    // SILU, SWIGLU and GEGLU over the gate window
    if on("silu") || on("swiglu") || on("geglu") {
        let n = 4096usize;
        // the whole client window (|g| < GATE_WINDOW), its edges included
        let w = ops::GATE_WINDOW - 1e-3;
        let mut gv: Vec<f64> = (0..n).map(|_| (g.f() * 2.0 - 1.0) * w).collect();
        gv[0] = w;
        gv[1] = -w;
        gv[2] = 0.0;
        let uv: Vec<f64> = (0..n).map(|_| (g.f() * 2.0 - 1.0) * 255.0).collect();
        let gs: Vec<u64> = gv.iter().map(|&v| fp_of(v, ops::GATE_FRAC)).collect();
        let us: Vec<u64> = uv.iter().map(|&v| fp_of(v, ops::UP_FRAC)).collect();
        if on("silu") {
            let y = c.call(OP_SILU, 1, n, &[gs.clone()], None)?;
            let err = (0..n).fold(0f64, |m, i| m.max((y[i] - ops::silu(gv[i])).abs()));
            res.push(("silu", err, n));
            outs.extend(&y);
        }
        if on("swiglu") {
            let y = c.call(OP_SWIGLU, 1, n, &[gs.clone(), us.clone()], None)?;
            let err = (0..n).fold(0f64, |m, i| m.max((y[i] - ops::silu(gv[i]) * uv[i]).abs()));
            res.push(("swiglu", err, n));
            outs.extend(&y);
        }
        if on("geglu") {
            let y = c.call(OP_GEGLU, 1, n, &[gs, us], None)?;
            let err = (0..n).fold(0f64, |m, i| m.max((y[i] - ops::gelu_tanh(gv[i]) * uv[i]).abs()));
            res.push(("geglu", err, n));
            outs.extend(&y);
        }
    }
    // SOFT_MAX_TREE: 2 heads over a 9-node draft tree after 24 cached tokens. The reference walks each node's parent
    // chain to the prefix and takes softmax over the cached tokens and that path only, so a mask that let a row see a
    // sibling branch (or missed a node of its own path) would fail it.
    if on("soft_max_tree") {
        let parents: [u32; 9] = [ops::TREE_ROOT, 0, 0, 1, 1, 2, 3, ops::TREE_ROOT, 7];
        let (heads, b, cached) = (2usize, parents.len(), 24usize);
        let (rows, len) = (heads * b, cached + b);
        let sv: Vec<f64> = (0..rows * len).map(|_| (g.f() * 2.0 - 1.0) * 12.0).collect();
        let sees = |i: usize| -> Vec<usize> {
            let mut v: Vec<usize> = (0..cached).collect();
            let mut k = i as u32;
            loop {
                v.push(cached + k as usize);
                k = parents[k as usize];
                if k == ops::TREE_ROOT {
                    break;
                }
            }
            v
        };
        let mut sh = Vec::new();
        for r in 0..rows {
            let vis = sees(r % b);
            let m = vis.iter().fold(f64::MIN, |a, &j| a.max(sv[r * len + j]));
            // entries outside the path are the client's to fill; they are masked, so any in-window value works
            sh.extend((0..len).map(|j| fp_of((sv[r * len + j] - m).clamp(ops::SCORE_MIN, 0.0), ops::SCORE_FRAC)));
        }
        let mut tail = (b as u32).to_le_bytes().to_vec();
        for p in parents {
            tail.extend_from_slice(&p.to_le_bytes());
        }
        let y = c.call_raw(OP_SOFT_MAX_TREE, rows, len, &[sh], Some(&tail))?;
        let mut err = 0f64;
        for r in 0..rows {
            let vis = sees(r % b);
            let m = vis.iter().fold(f64::MIN, |a, &j| a.max(sv[r * len + j]));
            let z: f64 = vis.iter().map(|&j| (sv[r * len + j] - m).exp()).sum();
            for j in 0..len {
                let want = if vis.contains(&j) { (sv[r * len + j] - m).exp() / z } else { 0.0 };
                err = err.max((y[r * len + j] - want).abs());
            }
        }
        res.push(("soft_max_tree", err, rows * len));
        outs.extend(&y);
    }
    // SOFT_MAX: 8 rows of 40 with a causal mask
    if on("soft_max") {
        let (rows, len) = (8usize, 40usize);
        let mut s = vec![0f64; rows * len];
        let mut mask = vec![false; rows * len];
        for r in 0..rows {
            let valid = 33 + r;
            for j in 0..len {
                s[r * len + j] = (g.f() * 2.0 - 1.0) * 12.0;
                mask[r * len + j] = j >= valid;
            }
        }
        let mut sh = Vec::new();
        for r in 0..rows {
            let row = &s[r * len..(r + 1) * len];
            let m = (0..len).filter(|&j| !mask[r * len + j]).fold(f64::MIN, |a, j| a.max(row[j]));
            sh.extend((0..len).map(|j| fp_of((row[j] - m).max(ops::SCORE_MIN), ops::SCORE_FRAC)));
        }
        let y = c.call(OP_SOFT_MAX, rows, len, &[sh], Some(&mask))?;
        let mut err = 0f64;
        for r in 0..rows {
            let row = &s[r * len..(r + 1) * len];
            let m = (0..len).filter(|&j| !mask[r * len + j]).fold(f64::MIN, |a, j| a.max(row[j]));
            let z: f64 = (0..len).filter(|&j| !mask[r * len + j]).map(|j| (row[j] - m).exp()).sum();
            for j in 0..len {
                let want = if mask[r * len + j] { 0.0 } else { (row[j] - m).exp() / z };
                err = err.max((y[r * len + j] - want).abs());
            }
        }
        res.push(("soft_max", err, rows * len));
        outs.extend(&y);
    }
    Ok((res, outs))
}

/// Gemma 3 decoder shapes for `--bench`: `(name, d, query heads, KV heads, head dim, MLP width)`.
const GEMMA3: [(&str, usize, usize, usize, usize, usize); 2] = [("gemma3-270m", 640, 4, 1, 256, 2048), ("gemma3-12b", 3840, 16, 8, 256, 15360)];

/// Parents of a `b`-node draft tree: `chain`, or `tree:W` (the root has `W` children, every later node at most 2,
/// filled breadth-first; Sequoia-like trees are wide at the top and narrow below).
fn bench_tree(kind: &str, b: usize) -> Result<Vec<u32>, String> {
    if kind == "chain" {
        return Ok((0..b).map(|i| if i == 0 { ops::TREE_ROOT } else { (i - 1) as u32 }).collect());
    }
    let w: usize = kind.strip_prefix("tree:").and_then(|v| v.parse().ok()).filter(|&w| w >= 1).ok_or(format!("--tree {kind}: chain or tree:W with W >= 1"))?;
    let mut par = vec![ops::TREE_ROOT];
    let mut kids = vec![0usize];
    let mut next = 0usize;
    while par.len() < b {
        let cap = if next == 0 { w } else { 2 };
        if kids[next] >= cap {
            next += 1;
            continue;
        }
        kids[next] += 1;
        par.push(next as u32);
        kids.push(0);
    }
    Ok(par)
}

/// `--bench`: the nonlinear ops of one Gemma 3 decoder layer for `b` draft nodes verified in one pass against `cached`
/// tokens, through the three custodian processes: input, q, k, post-attention, pre-MLP and post-MLP norms (`full`:
/// RMS_NORM, `deferred`: RMS_SCALE, the client applying `s` after or before its own projection), the tree-masked
/// softmax and GEGLU. The linear maps are the client's (or the delegated miner's) and are not here. One fresh set of
/// custodians per configuration; per op the client wall time and the custodians' rounds and bytes.
fn bench_main(args: &[String]) -> Result<(), String> {
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let model = arg(args, "--bench").unwrap();
    let &(_, d, nq, nkv, hd, im) = GEMMA3.iter().find(|m| m.0 == model).ok_or(format!("--bench {model}: one of gemma3-270m, gemma3-12b"))?;
    let bs: Vec<usize> = arg(args, "--b").unwrap_or("1,8,64".into()).split(',').map(|v| v.parse().unwrap()).collect();
    let cached: usize = arg(args, "--cached").map(|s| s.parse().unwrap()).unwrap_or(512);
    let tree = arg(args, "--tree").unwrap_or("tree:8".into());
    let norm = arg(args, "--norm").unwrap_or("full".into());
    let reps: usize = arg(args, "--reps").map(|s| s.parse().unwrap()).unwrap_or(1);
    if norm != "full" && norm != "deferred" {
        return Err("--norm full|deferred".into());
    }
    let mut rows_json = Vec::new();
    for &b in &bs {
        let parents = if b == 1 { vec![ops::TREE_ROOT] } else { bench_tree(&tree, b)? };
        let mut c = Client::start(threads, &[])?;
        let mut g = Lcg(b as u64 * 7919 + 1);
        let mut op_ms: Vec<(&str, f64)> = Vec::new();
        let mut add = |k: &'static str, ms: f64| match op_ms.iter_mut().find(|e| e.0 == k) {
            Some(e) => e.1 += ms,
            None => op_ms.push((k, ms)),
        };
        let t_all = Instant::now();
        let r = (|| -> Result<(), String> {
            for _ in 0..reps {
                // (rows, width) of the six norms of one layer
                for (rows, w) in [(b, d), (b * nq, hd), (b * nkv, hd), (b, d), (b, d), (b, d)] {
                    let x: Vec<f64> = (0..rows * w).map(|_| (g.f() * 2.0 - 1.0) * 4.0).collect();
                    let (xs, x20, cs) = rms_encode(&x, w, 1e-6);
                    let t = Instant::now();
                    if norm == "full" {
                        c.call(OP_RMS_NORM, rows, w, &[xs, x20, cs], None)?;
                        add("rms_norm", t.elapsed().as_secs_f64() * 1e3);
                    } else {
                        c.call(OP_RMS_SCALE, rows, w, &[x20, cs], None)?;
                        add("rms_scale", t.elapsed().as_secs_f64() * 1e3);
                    }
                }
                let (rows, len) = (nq * b, cached + b);
                // scores already shifted by the row maximum (the op's precondition): every row's own node scores 0
                let mut sv: Vec<u64> = (0..rows * len).map(|_| fp_of(-g.f() * 20.0, ops::SCORE_FRAC)).collect();
                for r in 0..rows {
                    sv[r * len + cached + r % b] = 0;
                }
                let mut tail = (b as u32).to_le_bytes().to_vec();
                for p in &parents {
                    tail.extend_from_slice(&p.to_le_bytes());
                }
                let t = Instant::now();
                c.call_raw(OP_SOFT_MAX_TREE, rows, len, &[sv], Some(&tail))?;
                add("soft_max_tree", t.elapsed().as_secs_f64() * 1e3);
                let gs: Vec<u64> = (0..b * im).map(|_| fp_of((g.f() * 2.0 - 1.0) * 8.0, ops::GATE_FRAC)).collect();
                let us: Vec<u64> = (0..b * im).map(|_| fp_of((g.f() * 2.0 - 1.0) * 8.0, ops::UP_FRAC)).collect();
                let t = Instant::now();
                c.call(OP_GEGLU, b, im, &[gs, us], None)?;
                add("geglu", t.elapsed().as_secs_f64() * 1e3);
            }
            Ok(())
        })();
        if let Err(e) = r {
            let err = c.abort();
            return Err(format!("bench b={b}: {e}\n{err}"));
        }
        let wall = t_all.elapsed().as_secs_f64() * 1e3 / reps as f64;
        let stats = c.quit()?;
        let unmasked: usize = (0..b).map(|i| {
            let (mut k, mut n) = (parents[i], 1usize);
            while k != ops::TREE_ROOT {
                n += 1;
                k = parents[k as usize];
            }
            cached + n
        }).sum::<usize>() * nq;
        let per: Vec<String> = op_ms.iter().map(|(k, ms)| format!("\"{k}\":{:.2}", ms / reps as f64)).collect();
        println!("bench {model} b={b:>3} tree={} norm={norm}: {wall:.1} ms per layer ({}), exp entries {unmasked}", if b == 1 { "single" } else { &tree }, per.join(", "));
        rows_json.push(format!("{{\"b\":{b},\"parents\":[{}],\"layer_wall_ms\":{wall:.2},\"client_ms\":{{{}}},\"exp_entries\":{unmasked},\"custodians\":[{}]}}", parents.iter().map(|p| if *p == ops::TREE_ROOT { "-1".to_string() } else { p.to_string() }).collect::<Vec<_>>().join(","), per.join(","), stats.join(",")));
    }
    if let Some(p) = arg(args, "--json") {
        let json = format!("{{\"benchmark\":\"dark_custodiand_bench\",\"model\":\"{model}\",\"shape\":{{\"d\":{d},\"q_heads\":{nq},\"kv_heads\":{nkv},\"head_dim\":{hd},\"mlp\":{im}}},\"cached\":{cached},\"tree\":\"{tree}\",\"norm\":\"{norm}\",\"reps\":{reps},\"threads_per_process\":{threads},\"rows\":[{}]}}\n", rows_json.join(","));
        std::fs::write(&p, json).map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// GEGLU's absolute error budget, SWIGLU's derivation with the GELU table: its two-window sup error `5.06e-4`
/// (`--tables`), the input's rounding to the tick (`2^-18` times GELU's largest slope `1.13`) and the output's
/// (`2^-25`), times `|up| <= 256`, plus up's rounding (`2^-19` times `|gelu| < 64`): `0.131`.
const GEGLU_TOL: f64 = 0.131;

fn selftest_main(args: &[String]) -> Result<(), String> {
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let json_path = arg(args, "--json").map(PathBuf::from);
    // tolerances: max abs error per op (outputs of O(1); RMS_NORM outputs reach sqrt(D))
    // Absolute error budgets. SILU: the table's two-window worst case 2.0e-4, the input's rounding to the tick
    // (2^-18 times the slope <= 1.1) and the output's (2^-25): 2.05e-4. SWIGLU: that times |up| <= 256 plus up's
    // rounding (2^-19 times |silu| < 64): 5.3e-2. RMS_NORM: the 2^-25 constant, Newton at 2^-fy (fy >= 19) and the
    // 2^-20 encoding of x' behind the sum of squares, on outputs up to sqrt(5120) = 71.6 (the sparse row): 1.5e-4;
    // outputs of O(1) see about 1e-6. SOFT_MAX: exp table and its rounding (2e-6 relative), 1/sum at
    // 2^-23 (relative 2.4e-7) on probabilities <= 1: 2.5e-6.
    // RMS_SCALE: the client's product x' s' in f64 adds no rounding, so RMS_NORM's budget holds. GEGLU: SWIGLU's budget
    // with the GELU table's sup error (`--tables`) in place of SiLU's. SOFT_MAX_TREE: SOFT_MAX's.
    let tol = [("rms_norm", 1.5e-4), ("rms_scale", 1.5e-4), ("silu", 2.05e-4), ("swiglu", 5.3e-2), ("geglu", GEGLU_TOL), ("soft_max", 2.5e-6), ("soft_max_tree", 2.5e-6)];
    let sel: Vec<String> = match arg(args, "--ops") {
        Some(v) => v.split(',').map(String::from).collect(),
        None => tol.iter().map(|t| t.0.to_string()).collect(),
    };
    if let Some(bad) = sel.iter().find(|n| !tol.iter().any(|t| t.0 == n.as_str())) {
        return Err(format!("--ops: unknown op {bad}"));
    }
    // (RMS_NORM: the sum of squares from a 2^-20 copy of x' and one carry give relative 2^-19 on the sparse row's
    // sqrt(d) = 71.6 output, 1.4e-4, the bound above; dense rows see about 1e-6.)
    let trunc_bits = args.iter().any(|a| a == "--trunc-bits");
    let base_cfg: Vec<(usize, Vec<String>)> = if trunc_bits { vec![(usize::MAX, vec!["--trunc-bits".into()])] } else { Vec::new() };
    let t = Instant::now();
    let mut c = Client::start(threads, &base_cfg)?;
    let res = match run_ops(&mut c, 7, &sel) {
        Ok(r) => r.0,
        Err(e) => {
            let err = c.abort();
            return Err(format!("honest run failed: {e}\n{err}"));
        }
    };
    let stats = c.quit()?;
    let honest_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut ok = true;
    let honest_only = !cfg!(feature = "fault-injection") || args.iter().any(|a| a == "--honest-only");
    for (name, err, n) in &res {
        let lim = tol.iter().find(|t| t.0 == *name).unwrap().1;
        println!("selftest: {name:>9}: {n:>6} elements, max |err| {err:.3e} (tolerance {lim:.2e}) {}", if *err <= lim { "ok" } else { "FAIL" });
        ok &= *err <= lim;
    }
    let classes: Vec<(&str, &str)> = if trunc_bits {
        vec![
            ("input_auth", "mac"),
            ("input_rho", "mac"),
            ("mac_corr", "mac"),
            ("mul_open", "mac"),
            ("square_out", "mac"),
            ("mul_out", "mac"),
            ("mul_triple", "sacrifice"),
            ("trunc_open", "mac"),
            ("trunc_dealer", "dual"),
            ("spline_open", "mac,dual"),
            ("spline_dealer", "dual"),
            ("spline_eval", "mac"),
            ("output", "mac"),
        ]
    } else {
        vec![
            ("input_auth", "mac"),
            ("input_rho", "mac"),
            ("mac_corr", "mac"),
            ("mul_open", "mac"),
            ("square_out", "mac"),
            ("mul_out", "mac"),
            ("mul_triple", "sacrifice"),
            ("rns_open", "mac,range"),
            ("rns_open_q", "mac,range"),
            ("rns_pair_mask", "mac"),
            ("rs_blend", "bind,mac"),
            ("rs_mac", "bind,mac"),
            ("rs_eval_q", "mac,range"),
            ("output", "mac"),
        ]
    };
    let only: Option<Vec<String>> = std::env::var("DNL_TAMPER_CLASSES").ok().map(|v| v.split(',').map(String::from).collect());
    let has_spline = sel.iter().any(|op| matches!(op.as_str(), "silu" | "swiglu" | "geglu" | "soft_max" | "soft_max_tree" | "rms_norm" | "rms_scale"));
    let mut tamper_rows = Vec::new();
    for (class, weaken) in classes
        .iter()
        .copied()
        .filter(|c| !honest_only && (has_spline || (!c.0.starts_with("spline_") && !c.0.starts_with("rs_"))) && only.as_ref().map_or(true, |o| o.iter().any(|x| x == c.0)))
    {
        let run = |extra: Vec<(usize, Vec<String>)>| -> (bool, bool, bool, f64) {
            let mut full = base_cfg.clone();
            full.extend(extra);
            let Ok(mut c) = Client::start(threads, &full) else { return (false, false, false, f64::NAN) };
            match run_ops(&mut c, 11, &sel) {
                Ok((res, _)) => {
                    let st = c.quit().unwrap_or_default();
                    let ratio = res.iter().map(|(n, e, _)| e / tol.iter().find(|t| t.0 == *n).unwrap().1).fold(0f64, f64::max);
                    (true, st.iter().any(|s| s.contains("\"tamper_fired\":true")), false, ratio)
                }
                Err(e) => {
                    let err = c.abort();
                    if std::env::var("DNL_VERBOSE").is_ok() {
                        let tail: String = err.lines().filter(|l| l.contains("panicked") || l.contains("assert") || l.contains("failed") || l.contains("TAMPER")).take(6).collect::<Vec<_>>().join(" | ");
                        eprintln!("    rejected: {e} :: {tail}");
                    }
                    let by_check = e.contains("CLIENT_MAC_REJECT") || e.contains("CLIENT_FRAC_REJECT") || err.contains("MAC check with custodian");
                    (false, false, by_check, f64::NAN)
                }
            }
        };
        let mut mode_flags: Vec<String> = Vec::new();
        if trunc_bits && class == "trunc_dealer" {
            mode_flags.push("--trunc-dual".to_string());
        }
        if trunc_bits && (class == "spline_dealer" || class == "spline_open") {
            mode_flags.push("--spline-dual".to_string());
        }
        let (mut who, mut weak_ok, mut weak_fired, mut weak_dy) = (1usize, false, false, f64::NAN);
        for cand in [1usize, 2, 0] {
            who = cand;
            let mut weak = vec![(cand, vec!["--tamper".to_string(), class.to_string()]), (usize::MAX, vec!["--weaken".to_string(), weaken.to_string()])];
            if !mode_flags.is_empty() {
                weak.push((usize::MAX, mode_flags.clone()));
            }
            (weak_ok, weak_fired, _, weak_dy) = run(weak);
            if std::env::var("DNL_VERBOSE").is_ok() {
                eprintln!("  {class}: custodian {cand} weakened (-{weaken}): accepted {weak_ok}, fired {weak_fired}, error / budget {weak_dy:.3e}");
            }
            if weak_ok && weak_fired {
                break;
            }
        }
        let mut real_cfg = vec![(who, vec!["--tamper".to_string(), class.to_string()])];
        if !mode_flags.is_empty() {
            real_cfg.push((usize::MAX, mode_flags));
        }
        let (real_ok, _, real_by_check, _) = run(real_cfg);
        let detected = !real_ok && real_by_check && weak_ok && weak_fired;
        println!("selftest: tamper {class:>14} (custodian {who}): real {} / weakened (-{weaken}) {} (error / budget {weak_dy:.2e}) {}", if real_ok { "ACCEPTS" } else if real_by_check { "rejects" } else { "fails (not a check)" }, if weak_ok && weak_fired { "accepts" } else { "rejects" }, if detected { "detected" } else { "FAIL" });
        ok &= detected;
        tamper_rows.push(format!("{{\"class\":\"{class}\",\"custodian\":{who},\"weakened\":\"{weaken}\",\"real_rejects_by_check\":{real_by_check},\"real_rejects\":{},\"weakened_accepts\":{weak_ok},\"weakened_fired\":{weak_fired},\"weakened_error_over_budget\":{},\"detected\":{detected}}}", !real_ok, if weak_dy.is_finite() { format!("{weak_dy:.3e}") } else { "null".into() }));
    }
    if let Some(p) = json_path {
        let ring = if trunc_bits { "fp61" } else { "zm_ext2" };
        let rows: Vec<String> = res.iter().map(|(n, e, k)| format!("{{\"op\":\"{n}\",\"elements\":{k},\"max_abs_err\":{e:.4e}}}")).collect();
        let json = format!("{{\"benchmark\":\"dark_custodiand_selftest\",\"mac_ring\":\"{ring}\",\"threads_per_process\":{threads},\"honest_wall_ms\":{honest_ms:.1},\"ops\":[{}],\"tamper\":[{}],\"custodians\":[{}],\"pass\":{ok}}}\n", rows.join(","), tamper_rows.join(","), stats.join(","));
        std::fs::write(&p, json).map_err(|e| e.to_string())?;
    }
    if ok { Ok(()) } else { Err("selftest failed".into()) }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let r = if net::fault_flags_disabled(&args) {
        Err("diagnostic flags require the fault-injection feature".into())
    } else if args.iter().any(|a| a == "--threshold-q5" || a == "--threshold-client") {
        dark_pouw::threshold_service::run(&args)
    } else if args.iter().any(|a| a == "--custodian") {
        run_wire_session(|| custodian_main(&args))
    } else if args.iter().any(|a| a == "--tables") {
        // worst-case error over the whole domain, both window cases, of candidate tables
        use dark_nonlin::vec_spline3pc::VecSplineTable;
        for (k, f, deg, ob) in [(11usize, 13usize, 2usize, 46u32), (10, 14, 2, 46), (9, 15, 2, 46), (8, 16, 2, 46)] {
            let t = VecSplineTable::from_fn(k, f, deg, ob, -64.0, 128.0, ops::silu);
            println!("silu [-64, 64) k_bits {k:>2} frac {f} degree {deg} Q{ob}: sup err {:.3e}", t.sup_error(ops::silu));
        }
        let t = ops::gelu_table();
        println!("gelu [-64, 64) k_bits 9 frac 15 degree 2 Q46 (GEGLU's table): sup err {:.3e}", t.sup_error(ops::gelu_tanh));
        for (k, f, deg, ob) in [(11usize, 13usize, 2usize, 46u32), (8, 16, 3, 52), (7, 17, 3, 54)] {
            let t = VecSplineTable::from_fn(k, f, deg, ob, -63.0, 64.0, f64::exp);
            println!("exp  [-63, 1)  k_bits {k:>2} frac {f} degree {deg} Q{ob}: sup err {:.3e}", t.sup_error(f64::exp));
        }
        Ok(())
    } else if args.iter().any(|a| a == "--selftest") {
        selftest_main(&args)
    } else if args.iter().any(|a| a == "--bench") {
        bench_main(&args)
    } else {
        Err("usage: dark_custodiand --custodian I --dir D [--threads N] | --selftest [--threads N] [--ops LIST] [--json PATH] | --bench gemma3-270m|gemma3-12b [--b 1,8,64] [--cached T] [--tree chain|tree:W] [--norm full|deferred] [--reps N] [--json PATH]".into())
    };
    if let Err(e) = r {
        eprintln!("dark_custodiand: {e}");
        std::process::exit(1);
    }
    let _ = (Path::new("."), fp61_mul(0, 0));
}
