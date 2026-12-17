//! Browser protocol fixture for scripts/buyer-runtime-check.mjs. Compiled
//! separately with rustc, never linked into the installed buyer. No network,
//! cryptographic receipts or payments. Exercise the same WASI and stream APIs.
#[path = "src/stream.rs"]
mod stream;
#[path = "src/custody.rs"]
mod custody;

use std::{
    env, fs,
    io::{self, Read, Seek, SeekFrom, Write},
    net::Shutdown,
    path::Path,
    time::{Duration, Instant},
};
use stream::Stream;

#[link(wasm_import_module = "wasi_snapshot_preview1")]
extern "C" {
    fn random_get(p: *mut u8, len: usize) -> i32;
}

fn prepare(dir: &Path) -> io::Result<()> {
    if dir.join("packed").try_exists()? {
        return Ok(());
    }
    assert!(fs::symlink_metadata(dir)?.is_dir());
    assert!(fs::write("/model", b"replace").is_err());
    assert!(fs::write("/prompt", b"replace").is_err());
    assert!(fs::write("/outside", b"create").is_err());
    let mut key = vec![0u8; 70_000];
    // SAFETY: exclusive access to the whole buffer. Exceeds getRandomValues'
    // per-call limit so both chunks have to be filled.
    unsafe { assert_eq!(random_get(key.as_mut_ptr(), key.len()), 0) }
    assert!(key[..65536].iter().any(|&x| x != 0));
    assert!(key[65536..].iter().any(|&x| x != 0));
    let tmp = dir.join("tmp");
    let mut packed = fs::File::create_new(&tmp)?;
    assert!(fs::File::create_new(&tmp).is_err());
    for _ in 0..32 {
        packed.write_all(&key)?;
    }
    packed.sync_all()?;
    fs::rename(tmp, dir.join("packed"))?;
    fs::File::open(dir)?.sync_all()?;
    fs::write(dir.join("key"), key)
}

fn connect(case: &str) -> io::Result<Stream> {
    let mut lease = [0; 256];
    io::stdin().read_exact(&mut lease)?;
    assert_eq!(&lease[..224], &[77; 224]);
    let mut stream = Stream::connect()?;
    if case == "reopen" {
        Stream::connect()?;
    }
    let timeout = Some(Duration::from_secs(30));
    stream.set_write_timeout(timeout)?;
    stream.set_read_timeout(timeout)?;
    stream.write_all(&lease[224..])?;
    let mut reply = [0; 2];
    stream.read_exact(&mut reply)?;
    assert_eq!(reply, [12, 4]);
    Ok(stream)
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().collect();
    let dir = env::var("PRIVATE_SKETCH_DIR").unwrap();
    let dir = Path::new(&dir);
    let start = Instant::now();
    let model = fs::read(env::var("DREGG_BONSAI_2B_GGUF").unwrap())?;
    assert_eq!(model.len(), 8_500_000);
    assert_eq!(model[8_400_000], 4);
    assert!(Instant::now() >= start);
    let case = fs::read_to_string(&args[2])?;
    if case == "early-open" {
        Stream::connect()?;
    }
    if case == "gpu-fault" && env::var("DREGG_WEBGPU").as_deref() == Ok("1") {
        return Err(io::Error::other("synthetic GPU failure"));
    }
    if args[1] == "prepare" {
        return prepare(dir);
    }
    let key = fs::read(dir.join("key"))?;
    let mut packed = fs::File::open(dir.join("packed"))?;
    assert_eq!(packed.metadata()?.len(), 70_000 * 32);
    packed.seek(SeekFrom::End(-70_000))?;
    let mut tail = vec![];
    packed.read_to_end(&mut tail)?;
    assert_eq!(tail, key);

    fs::create_dir(&args[3])?;
    let count: usize = args[5].parse().unwrap();
    for j in 1..=count.div_ceil(4) {
        let dir = format!("{}/lease-{j}", args[3]);
        fs::create_dir(&dir)?;
        let mut stream = connect(&case)?;
        for tick in 1..=(count - 4 * (j - 1)).min(4) * 4 {
            if tick == 4 && count == 1 {
                assert_eq!(env::var("DWW_SAVE_PRIVATE").as_deref(), Ok("1"));
                custody::save_query(&[63; 532]).map_err(io::Error::other)?;
                custody::save_reply(&[27; 17000]).map_err(io::Error::other)?;
            }
            for n in (tick * 24 - 23)..=tick * 24 {
                let len = if case == "short-pair" && n == 24 {
                    4449
                } else {
                    4450
                };
                fs::write(format!("{dir}/receipt-{n}"), vec![n as u8; len])?;
            }
            if tick % 4 == 0 && case != "no-result" {
                let paid = (j - 1) * 4 + tick / 4;
                let path = format!("{}/step-{paid}", args[3]);
                fs::create_dir(&path)?;
                let record = format!(r#"{{"tokens":{:?},"text":"ok"}}"#, vec![1; paid + 1]);
                fs::write(format!("{path}/result.json"), record)?;
                fs::write(format!("{path}/result.pin"), [1; 32])?;
            }
            // Deliberately break at a non-frame boundary with newlines in the body.
            let mut wire = [b'\n'; 108];
            wire[..8].copy_from_slice(b"DTIK0001");
            let index = tick as u32 + u32::from(case == "skip");
            wire[72..76].copy_from_slice(&index.to_le_bytes());
            io::stdout().write_all(&wire[..5])?;
            io::stdout().flush()?;
            if case == "short-tick" {
                return Ok(());
            }
            io::stdout().write_all(&wire[5..])?;
            io::stdout().flush()?;
            let mut ack = [0];
            io::stdin().read_exact(&mut ack)?;
            assert_eq!(ack[0], tick as u8);
        }
        stream.shutdown(Shutdown::Both)?;
        if case == "short-end" {
            return Ok(());
        }
        io::stdout().write_all(b"LEASEOK1")?;
        io::stdout().flush()?;
    }
    Ok(())
}
