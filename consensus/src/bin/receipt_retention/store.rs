//! Local ordering model. All writers lock the same durable directory and
//! replace one complete Borsh record. The receiver keeps its pin separately.
use super::*;
use tempfile::NamedTempFile;

#[derive(BorshSerialize, BorshDeserialize, Clone, Debug, PartialEq, Eq)]
pub struct Store {
    pub head: Head,
    pub archive: Vec<Hash>,
}

fn install(dir: &Path, path: &Path, data: &[u8], replace: bool) {
    let mut tmp = NamedTempFile::new_in(dir).unwrap();
    tmp.write_all(data).unwrap();
    tmp.as_file().sync_all().unwrap();
    if replace {
        tmp.persist(path).unwrap();
    } else {
        tmp.persist_noclobber(path).unwrap();
    }
    File::open(dir).unwrap().sync_all().unwrap();
}

impl Store {
    pub fn initialize(&self, dir: &Path) {
        fs::create_dir(dir).unwrap();
        install(
            dir,
            &dir.join("current"),
            &borsh::to_vec(self).unwrap(),
            false,
        );
    }

    pub fn read(dir: &Path) -> Self {
        borsh::from_slice(&fs::read(dir.join("current")).unwrap()).unwrap()
    }

    pub fn lose_ack(&self, dir: &Path, next: &Head, extra: &[Hash]) -> bool {
        use std::time::{Duration, Instant};
        let mut child = Command::new(std::env::current_exe().unwrap())
            .env_clear()
            .arg("publish")
            .arg(dir)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        borsh::to_writer(child.stdin.take().unwrap(), &(self, next, extra)).unwrap();
        let start = Instant::now();
        while Self::read(dir).head != *next {
            assert!(child.try_wait().unwrap().is_none(), "publication failed");
            if start.elapsed() > Duration::from_secs(10) {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("publication timed out")
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        // Wait until the writer has synced the directory and released its lock.
        let lock = File::open(dir).unwrap();
        lock.lock_shared().unwrap();
        child.kill().unwrap();
        assert!(!child.wait().unwrap().success());
        true
    }

    pub fn publish(&self, dir: &Path, next: &Head, extra: &[Hash]) -> bool {
        assert_eq!(next.revision, self.head.revision + 1);
        assert_eq!(next.prior, self.head.pin());
        let target = Store {
            head: next.clone(),
            archive: [self.archive.as_slice(), extra].concat(),
        };
        let lock = File::open(dir).unwrap();
        lock.lock().unwrap();
        let live = Self::read(dir);
        if live == target {
            return true;
        }
        if live != *self {
            return false;
        }
        install(
            dir,
            &dir.join("current"),
            &borsh::to_vec(&target).unwrap(),
            true,
        );
        true
    }
}

pub fn protect(
    table: &Program,
    stage: &Path,
    proposal: Option<&[Hash]>,
    readback: impl Fn(&[Hash]) -> bool,
    publish: impl Fn(&[Hash]) -> bool,
    interrupt: &str,
) -> Status {
    table.run(|op| {
        let ok = match op {
            "covered" => proposal.is_some(),
            "checkpoint" => {
                let bytes = proposal.unwrap().as_flattened();
                if !stage.exists() {
                    install(stage.parent().unwrap(), stage, bytes, false)
                }
                fs::read(stage).unwrap() == bytes
            }
            "readback" => {
                let data = fs::read(stage).unwrap();
                data == proposal.unwrap().as_flattened() && readback(proposal.unwrap())
            }
            "replace" => publish(proposal.unwrap()),
            _ => panic!("unexpected retention operation"),
        };
        if interrupt == op {
            None
        } else {
            Some(ok)
        }
    })
}
