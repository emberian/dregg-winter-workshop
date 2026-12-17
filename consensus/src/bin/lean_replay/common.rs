//! Private scratch inputs and bounded subprocesses for the two Lean replay drivers.
use std::{
    error::Error,
    fs::File,
    io::{Read, Seek},
    path::Path,
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};

pub type Result<T> = std::result::Result<T, Box<dyn Error>>;

pub fn require(ok: bool, why: &'static str) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(why.into())
    }
}

pub fn read(path: impl AsRef<Path>, limit: u64) -> Result<Vec<u8>> {
    let file = File::open(path)?;
    let mut bytes = Vec::new();
    file.take(limit + 1).read_to_end(&mut bytes)?;
    require(bytes.len() as u64 <= limit, "oversized input")?;
    Ok(bytes)
}

// Bound the two Lean readers and native certificate checks. Use a private
// file for child output so a full pipe cannot prevent a child from exiting.
pub fn run(dir: &Path, binary: &Path, args: &[&str], expected: i32) -> Result<String> {
    let mut stdout = tempfile::tempfile_in(dir)?;
    let mut child = Command::new(binary)
        .current_dir(dir)
        .args(args)
        .stdin(Stdio::null())
        .stderr(if expected == 0 {
            Stdio::inherit()
        } else {
            Stdio::null()
        })
        .stdout(stdout.try_clone()?)
        .spawn()?;
    let seconds = if args.first() == Some(&"verify") {
        10
    } else {
        60
    };
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if start.elapsed() >= Duration::from_secs(seconds) {
            let _ = child.kill();
            child.wait()?;
            return Err(format!("{} timed out", binary.display()).into());
        }
        thread::sleep(Duration::from_millis(2));
    };
    if status.code() != Some(expected) {
        return Err(format!(
            "{} returned {status}, expected {expected}",
            binary.display()
        )
        .into());
    }
    stdout.rewind()?;
    let mut text = String::new();
    stdout.take(1_000_001).read_to_string(&mut text)?;
    require(text.len() <= 1_000_000, "oversized verifier output")?;
    Ok(text)
}

pub fn fixed<const N: usize>(s: &str) -> Result<[u8; N]> {
    let mut bytes = [0; N];
    hex::decode_to_slice(s, &mut bytes)?;
    Ok(bytes)
}
