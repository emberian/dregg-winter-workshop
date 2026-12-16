//! Explicit buyer-local acceleration. The helper and GPU are part of the
//! trusted verifier. Never delegate this work to a service or log the pipes.
use dark_pouw::{
    bonsai_ternary_pouw::IntWeight,
    stream_reinspire::{LocalR1Adjoint, StreamError, StreamParams},
    xof::{Digest, SeedSource},
};
use dreggference_node::{
    bonsai_engine::BonsaiGgufModel,
    dsketch::{build_dsketch_local, DsketchBuildSpec, SketchMacKey},
    paid_service::config,
};
use std::{
    env, fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};
use zeroize::Zeroizing;

struct Local {
    helper: super::Worker,
    elapsed: Duration,
    bytes: usize,
}
impl Local {
    fn request(
        &mut self,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        probes: &[u64],
        out: &mut [u64],
    ) -> io::Result<()> {
        let child = &mut self.helper.0;
        let writer = child.stdin.as_mut().unwrap();
        let mut header = [0u8; 32];
        header[..8].copy_from_slice(b"DRGADJ01");
        for (dst, n) in header[8..]
            .chunks_exact_mut(8)
            .zip([layer, w.k as u64, w.n as u64])
        {
            dst.copy_from_slice(&n.to_le_bytes());
        }
        writer.write_all(&header)?;
        writer.write_all(seed)?;
        // SAFETY: i8 and u8 are one-byte, alignment-one types with no invalid bit patterns.
        let raw = unsafe { std::slice::from_raw_parts(w.w.as_ptr().cast::<u8>(), w.w.len()) };
        writer.write_all(raw)?;
        // Size for the reply up front so resizing cannot leave a freed copy
        // of the private probes behind.
        let mut buf = Zeroizing::new(Vec::with_capacity(8 * out.len().max(probes.len())));
        for v in probes {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        writer.write_all(&buf)?;
        writer.flush()?;
        buf.resize(8 * out.len(), 0);
        let reader = child.stdout.as_mut().unwrap();
        let mut reply = [0; 32];
        reader.read_exact(&mut reply)?;
        if reply != header {
            return Err(io::Error::other("unexpected adjoint reply"));
        }
        reader.read_exact(&mut buf)?;
        for (v, b) in out.iter_mut().zip(buf.chunks_exact(8)) {
            *v = u64::from_le_bytes(b.try_into().unwrap());
        }
        self.bytes += 96 + w.w.len() + 8 * (probes.len() + out.len());
        Ok(())
    }
}
impl LocalR1Adjoint for Local {
    fn contract(
        &mut self,
        p: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        probes: &[u64],
        out: &mut [u64],
    ) -> Result<(), StreamError> {
        if *p != config().stream_params() {
            return Err(StreamError::Params);
        }
        let t = Instant::now();
        self.request(seed, layer, w, probes, out).map_err(|e| {
            eprintln!("local adjoint layer {layer}: {e}");
            StreamError::Shape
        })?;
        self.elapsed += t.elapsed();
        Ok(())
    }
}

pub(super) fn prepare(
    path: &Path,
    model: &BonsaiGgufModel,
) -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(2);
    let exe = PathBuf::from(
        args.next()
            .ok_or("supply an absolute path to the trusted local helper")?,
    );
    if !exe.is_absolute() {
        return Err("local helper path must be absolute".into());
    }
    let (audit, gate) = match args
        .next()
        .map(|s| s.into_string())
        .transpose()
        .map_err(|_| "invalid option")?
        .as_deref()
    {
        None => (false, false),
        Some("--audit") => (true, false),
        Some("--audit-gate") => (true, true),
        _ => return Err("expected prepare-vulkan HELPER [--audit | --audit-gate]".into()),
    };
    if args.next().is_some() {
        return Err("extra arguments".into());
    }
    let dir = PathBuf::from(env::var_os("PRIVATE_SKETCH_DIR").ok_or("missing PRIVATE_SKETCH_DIR")?);
    let guard = fs::File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(dir.join("lease.lock"))?;
    guard.try_lock()?;
    let cache = dir.join("packed");
    if cache.exists() {
        return Err("use a fresh private directory for preprocessing".into());
    }
    let mac = dir.join("mac");
    let key = if mac.try_exists()? {
        SketchMacKey::load(&mac)?
    } else {
        SketchMacKey::create(&mac)?
    };
    let stage = tempfile::tempdir_in(&dir)?;
    let staged = stage.path().join("packed");
    let cfg = config();
    let spec = DsketchBuildSpec {
        crs: cfg.crs_seed,
        params: cfg.stream_params(),
        packed_rows: 1,
        tensors: model
            .trunk_only_weights()
            .iter()
            .enumerate()
            .filter(|(_, w)| !gate || w.name == super::GATE)
            .map(|(i, w)| (w.name.clone(), i as u64))
            .collect(),
    };
    assert_eq!(spec.tensors.len(), if gate { 1 } else { 96 });
    let t = Instant::now();
    let mut device = Local {
        helper: super::Worker(
            Command::new(exe)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?,
        ),
        elapsed: Duration::ZERO,
        bytes: 0,
    };
    let mut hello = [0u8; 8];
    device
        .helper
        .0
        .stdout
        .as_mut()
        .unwrap()
        .read_exact(&mut hello)?;
    if &hello != b"DRGADJ01" {
        return Err("unexpected helper".into());
    }
    let report = build_dsketch_local(
        path,
        &staged,
        &key,
        &spec,
        &SeedSource::OsEntropy,
        Some(&mut device),
        audit,
        Some(stage.path()),
    )?;
    drop(device.helper.0.stdin.take());
    if device.helper.0.stdout.as_mut().unwrap().read(&mut [0])? != 0 {
        return Err("trailing local adjoint data".into());
    }
    if !device.helper.0.wait()?.success() {
        return Err("local helper failed".into());
    }
    // Only a clean helper exit and complete, validated container may
    // publish. A lost memo is harmless; the buyer validates it again.
    for (_, layer) in &spec.tensors {
        let file = format!("registration-{layer}");
        let _ = fs::hard_link(stage.path().join(&file), dir.join(&file));
    }
    fs::hard_link(&staged, &cache)?;
    fs::File::open(&dir)?.sync_all()?;
    eprintln!(
        "R1 Everyday80 records={} audit={audit} elapsed={:?} helper={:?} pipe_bytes={} cache_bytes={}",
        report.entries.len(), t.elapsed(), device.elapsed, device.bytes, report.file_bytes
    );
    Ok(())
}
