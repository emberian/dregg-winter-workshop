//! The journal reader keeps one frame and a running chain head. Only complete
//! authenticated frames advance the truncation point. No writes during scan.
use super::{
    Digest50, JOURNAL_MAGIC, JOURNAL_MAGIC_V1, JOURNAL_TAG_BYTES, JournalFormat, MAX_FRAME_BYTES,
    SpinedError, journal_frame_tag,
};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, BufReader, Read, Write},
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
};

/// Publish only a synced genesis, with create-new semantics even under a
/// concurrent creator. Hard links keep the destination absent until success.
pub(super) fn publish(path: &Path, frame: &[u8]) -> io::Result<()> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let (temporary, mut file) = loop {
        let name = format!(
            ".spined-init-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        );
        let temporary = dir.join(name);
        if temporary.file_name() == path.file_name() {
            continue;
        }
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)
        {
            Ok(file) => break (temporary, file),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    };
    let result = (|| {
        file.write_all(JOURNAL_MAGIC)?;
        file.write_all(frame)?;
        file.sync_all()?;
        fs::hard_link(&temporary, path)
    })();
    drop(file);
    let cleanup = fs::remove_file(&temporary);
    result?;
    #[cfg(unix)]
    File::open(dir)?.sync_all()?;
    cleanup
}

pub(super) struct Scan {
    input: BufReader<File>,
    remaining: u64,
    body: Vec<u8>,
    pub(super) format: JournalFormat,
    pub(super) head: Digest50,
    pub(super) count: u64,
    pub(super) valid: u64,
}

impl Scan {
    pub(super) fn new(file: File) -> Result<Self, SpinedError> {
        let len = file.metadata()?.len();
        let mut input = BufReader::new(file);
        let mut magic = [0; JOURNAL_MAGIC.len()];
        let invalid = SpinedError::Malformed("not a DRGSPNJ1 or DRGSPNJ2 state file");
        if len < magic.len() as u64 {
            return Err(invalid);
        }
        input.read_exact(&mut magic)?;
        let format = match &magic {
            JOURNAL_MAGIC => JournalFormat::Tagged,
            JOURNAL_MAGIC_V1 => JournalFormat::Untagged,
            _ => return Err(invalid),
        };
        Ok(Self {
            input,
            remaining: len - magic.len() as u64,
            body: Vec::new(),
            format,
            head: [0; JOURNAL_TAG_BYTES],
            count: 0,
            valid: magic.len() as u64,
        })
    }

    pub(super) fn next(&mut self) -> Result<Option<&[u8]>, SpinedError> {
        if self.remaining < 4 {
            return Ok(None);
        }
        let mut size = [0; 4];
        self.input.read_exact(&mut size)?;
        let n = u32::from_le_bytes(size) as usize;
        if n > MAX_FRAME_BYTES {
            return Err(SpinedError::Malformed(
                "state file frame exceeds MAX_FRAME_BYTES",
            ));
        }
        let tagged = self.format == JournalFormat::Tagged;
        let len = (4 + n + if tagged { JOURNAL_TAG_BYTES } else { 0 }) as u64;
        if len > self.remaining {
            self.remaining = 0;
            return Ok(None);
        }
        self.body.resize(n, 0);
        self.input.read_exact(&mut self.body)?;
        let head = journal_frame_tag(&self.head, &self.body);
        self.remaining -= len;
        if tagged {
            let mut tag = [0; JOURNAL_TAG_BYTES];
            self.input.read_exact(&mut tag)?;
            if tag != head {
                if self.remaining == 0 {
                    return Ok(None);
                }
                return Err(SpinedError::Malformed("state file frame fails its tag"));
            }
        }
        self.count += 1;
        self.valid += len;
        self.head = head;
        Ok(Some(&self.body))
    }

    pub(super) fn finish(self) -> File {
        self.input.into_inner()
    }
}

#[cfg(test)]
mod tests {
    use super::super::journal_frame;
    use super::*;

    #[test]
    fn publication_rejects_racing_creator_and_preserves_genesis() {
        let dir = std::env::temp_dir().join(format!("spined-publish-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("journal");
        let frame = journal_frame(JournalFormat::Tagged, &[0; 50], b"genesis")
            .unwrap()
            .0;
        std::thread::scope(|s| {
            let a = s.spawn(|| publish(&path, &frame));
            let b = s.spawn(|| publish(&path, &frame));
            let mut outcomes = [a.join().unwrap(), b.join().unwrap()];
            outcomes.sort_by_key(Result::is_err);
            assert!(outcomes[0].is_ok());
            assert_eq!(
                outcomes[1].as_ref().unwrap_err().kind(),
                io::ErrorKind::AlreadyExists
            );
        });
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
        let mut scan = Scan::new(File::open(&path).unwrap()).unwrap();
        assert_eq!(scan.next().unwrap(), Some(&b"genesis"[..]));
        assert_eq!(scan.next().unwrap(), None);
        drop(scan);
        fs::remove_file(path).unwrap();
        fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn journal_stream_reuses_buffer_and_distinguishes_torn_tail() {
        for format in [JournalFormat::Tagged, JournalFormat::Untagged] {
            let path =
                std::env::temp_dir().join(format!("spined-scan-{}-{format:?}", std::process::id()));
            let mut file = OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&path)
                .unwrap();
            file.write_all(if format == JournalFormat::Tagged {
                JOURNAL_MAGIC
            } else {
                JOURNAL_MAGIC_V1
            })
            .unwrap();
            let mut head = [0; 50];
            let mut len = 8;
            for i in 0u32..4096 {
                let (frame, next) = journal_frame(format, &head, &i.to_le_bytes()).unwrap();
                file.write_all(&frame).unwrap();
                head = next;
                len += frame.len() as u64;
            }
            file.write_all(&[4, 0, 0, 0, 1]).unwrap();
            drop(file);
            let mut scan = Scan::new(File::open(&path).unwrap()).unwrap();
            for i in 0u32..4096 {
                assert_eq!(scan.next().unwrap().unwrap(), i.to_le_bytes());
            }
            assert_eq!(scan.next().unwrap(), None);
            assert_eq!((scan.valid, scan.count, scan.head), (len, 4096, head));
            assert!(scan.body.capacity() < 64);
            drop(scan);
            fs::remove_file(path).unwrap();
        }
    }
}
