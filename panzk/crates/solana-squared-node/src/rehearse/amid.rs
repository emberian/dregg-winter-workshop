// SPDX-License-Identifier: AGPL-3.0-or-later
//! A node killed in the middle of a batch. Each node says in its log when it has handed out something of a batch that L1 has not settled ([`Part`]). This stands on the node's own machine and reads the
//! logs as they grow, since the middle of a settlement is over in a fraction of a second, which is no time for a word between two machines.

use std::fs::File;
use std::io::{Read as _, Seek as _, SeekFrom};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use serde::Serialize;

/// What a node has handed out of a batch, by the words that its log has for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, clap::ValueEnum)]
#[serde(rename_all = "kebab-case")]
pub(crate) enum Part {
    /// All of a settlement but the transaction that settles.
    Settlement,
    /// A member's vote.
    Vote,
    /// A prover's proof.
    Proof,
}

impl Part {
    /// The line of a log that says it of `batch`. `more` is what else there is to say.
    pub(crate) fn line(self, batch: u64, more: &str) -> String {
        format!("{}{batch}{more}", self.words())
    }

    fn words(self) -> &'static str {
        match self {
            Part::Settlement => "amid the settlement of batch ",
            Part::Vote => "amid the votes on batch ",
            Part::Proof => "amid the proofs of batch ",
        }
    }

    /// The batch, if `line` is such a line.
    pub(crate) fn batch(self, line: &str) -> Option<u64> {
        let after = line.split_once(self.words())?.1;
        after[..after.find(|c: char| !c.is_ascii_digit()).unwrap_or(after.len())].parse().ok()
    }
}

/// Kill the first of `nodes`, whose directories are in `root`, that says from now on that it is in the middle of a batch: its name and the line. `None` when none does `within` that time.
pub(super) fn kill(root: &Path, nodes: &[String], part: Part, within: Duration) -> Result<Option<(String, String)>, String> {
    let begun = Instant::now();
    let mut logs = nodes.iter().map(|n| Log::at_its_end(root.join(n).join("log")).map(|l| (n, l))).collect::<Result<Vec<_>, _>>()?;
    while begun.elapsed() < within {
        for (n, log) in &mut logs {
            if let Some(line) = log.lines()?.into_iter().find(|l| part.batch(l).is_some()) {
                let run = root.join(&**n).join("run");
                let killed = Command::new(&run).arg("kill").status().map_err(|e| format!("{}: {e}", run.display()))?;
                return if killed.success() { Ok(Some((n.to_string(), line))) } else { Err(format!("{n} was not killed")) };
            }
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    Ok(None)
}

struct Log {
    path: PathBuf,
    file: File,
    /// The beginning of a line whose end is not written yet.
    rest: Vec<u8>,
}

impl Log {
    fn at_its_end(path: PathBuf) -> Result<Self, String> {
        let mut file = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        file.seek(SeekFrom::End(0)).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Log { path, file, rest: vec![] })
    }

    /// The lines that were ended since.
    fn lines(&mut self) -> Result<Vec<String>, String> {
        self.file.read_to_end(&mut self.rest).map_err(|e| format!("{}: {e}", self.path.display()))?;
        let Some(end) = self.rest.iter().rposition(|b| *b == b'\n') else { return Ok(vec![]) };
        let rest = self.rest.split_off(end + 1);
        let whole = std::mem::replace(&mut self.rest, rest);
        Ok(String::from_utf8_lossy(&whole).lines().map(str::to_owned).collect())
    }
}
