//! A manifest commits to the exact framed byte stream, in 128 KiB blocks.
//! Projection equations and the transcript still need an independent verifier.
use super::*;
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};

const MAX_BYTES: u64 = 96 << 20;
pub(super) const COUNT: usize = 97;
const DOMAIN: &[u8] = b"dreggference/owp1-manifest/v1";

pub(super) fn private_file(path: &Path, partial: bool) -> Result<File> {
    let file = File::options()
        .read(true)
        .write(partial)
        .create(partial)
        .mode(0o600)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file()
        || meta.nlink() != 1
        || meta.mode() & 0o777 != 0o600
        || meta.len() > MAX_BYTES
    {
        return Err("expected a private 0600 audit archive up to 96 MiB".into());
    }
    if partial {
        file.try_lock()?;
    } else {
        file.try_lock_shared()?;
    }
    Ok(file)
}

fn framing(file: &File, size: u64) -> Result<()> {
    let mut offset = 0;
    for _ in 0..COUNT {
        let mut header = [0; 8];
        file.read_exact_at(&mut header, offset)?;
        let len = u32::from_le_bytes(header[..4].try_into()?) as u64;
        if !(4..=9 << 20).contains(&len) || &header[4..] != b"OWP1" {
            return Err("invalid OWP1 frame header".into());
        }
        offset += 4 + len;
    }
    if offset != size {
        return Err("expected exactly 97 complete OWP1 frames and EOF".into());
    }
    Ok(())
}

impl Manifest {
    pub(super) fn index(file: &File) -> Result<Self> {
        let len = file.metadata()?.len();
        if len > MAX_BYTES {
            return Err("oversized audit archive".into());
        }
        framing(file, len)?;
        let blocks = len.div_ceil(BLOCK as u64) as usize;
        let mut hashes = Vec::with_capacity(blocks);
        for i in 0..blocks {
            hashes.push(sha256(&[&read_block(file, len, i)?]));
        }
        Ok(Self { len, hashes })
    }
    pub(super) fn pin(&self) -> Word {
        sha256(&[DOMAIN, &self.len.to_le_bytes(), self.hashes.as_flattened()])
    }
    pub(super) fn validate(&self, pin: Word) -> Result<()> {
        if self.len == 0
            || self.len > MAX_BYTES
            || self.hashes.len() != self.len.div_ceil(BLOCK as u64) as usize
            || self.pin() != pin
        {
            return Err("audit manifest differs from trusted pin".into());
        }
        Ok(())
    }
    pub(super) fn prefix(&self, start: usize) -> Option<Word> {
        Some(sha256(&[self.hashes.get(..start)?.as_flattened()]))
    }
    pub(super) fn check(&self, i: usize, bytes: &[u8]) -> bool {
        self.hashes
            .get(i)
            .is_some_and(|h| bytes.len() == block_len(self.len, i) && sha256(&[bytes]) == *h)
    }
}

fn block_len(len: u64, i: usize) -> usize {
    (len as usize - i * BLOCK).min(BLOCK)
}

pub(super) fn read_block(file: &File, len: u64, i: usize) -> std::io::Result<Vec<u8>> {
    let mut bytes = vec![0; block_len(len, i)];
    file.read_exact_at(&mut bytes, (i * BLOCK) as u64)?;
    Ok(bytes)
}

// Resume at the last full block. Never overwrite an existing prefix. Compare
// even the torn tail to the retransmitted block before appending its suffix.
pub(super) struct Pending {
    pub file: File,
    path: PathBuf,
    pub start: usize,
    pub prefix: Word,
    tail: Vec<u8>,
}
impl Pending {
    pub(super) fn path(output: &Path) -> PathBuf {
        let mut name = output.as_os_str().to_owned();
        name.push(".part");
        PathBuf::from(name)
    }
    pub(super) fn open(output: &Path) -> Result<Self> {
        let path = Self::path(output);
        let mut file = private_file(&path, true)?;
        let len = file.metadata()?.len();
        let start = len as usize / BLOCK;
        let mut hashes = Vec::with_capacity(start);
        for i in 0..start {
            hashes.push(sha256(&[&read_block(&file, len, i)?]));
        }
        let prefix = sha256(&[hashes.as_flattened()]);
        let tail = read_block(&file, len, start)?;
        file.seek(SeekFrom::End(0))?;
        Ok(Self {
            file,
            path,
            start,
            prefix,
            tail,
        })
    }
    pub(super) fn append(&mut self, bytes: &[u8]) -> Result<()> {
        let rest = bytes
            .strip_prefix(self.tail.as_slice())
            .ok_or("partial audit block differs")?;
        self.file.write_all(rest)?;
        self.tail.clear();
        Ok(())
    }
    pub(super) fn sync(&self) -> Result<()> {
        self.file.sync_all()?;
        File::open(parent(&self.path))?.sync_all()?;
        Ok(())
    }
    pub(super) fn publish(self, output: &Path, pin: Word) -> Result<()> {
        self.sync()?;
        Manifest::index(&self.file)?.validate(pin)?;
        let held = self.file.metadata()?;
        let current = self.path.symlink_metadata()?;
        if !current.is_file()
            || current.nlink() != 1
            || current.dev() != held.dev()
            || current.ino() != held.ino()
            || current.mode() & 0o777 != 0o600
        {
            return Err("partial archive replaced before publication".into());
        }
        let mut path = tempfile::TempPath::try_from_path(self.path)?;
        path.disable_cleanup(true);
        path.persist_noclobber(output)?;
        File::open(parent(output))?.sync_all()?;
        Ok(())
    }
}

pub(super) fn parent(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}
