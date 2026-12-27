// SPDX-License-Identifier: AGPL-3.0-or-later
//! What each node keeps in memory while a network is used. A node that grows is ended by its machine sooner or later, and a run that is shorter than that says nothing of it: so every node is looked at
//! twice a minute, and one that has more than the plan allows is a failure while it still runs.

use super::*;

/// How often.
const EVERY: Duration = Duration::from_secs(30);

/// Of each process of `names` in `root`: its name, and the kilobytes that it and what it started have for themselves. One that does not run has no line.
pub(in crate::rehearse) fn asked(root: &str, names: &[&String]) -> String {
    let all = names.iter().map(|n| n.as_str()).collect::<Vec<_>>().join(" ");
    format!(
        "cd '{root}' || exit 0; for n in {all}; do g=$(cat \"$n/pid\" 2> /dev/null) || continue; k=0; for p in $(ps -eo pid=,pgid= | awk -v g=\"$g\" '$2 == g {{ print $1 }}'); do \
         a=$(awk '/^RssAnon/ {{ print $2 }}' \"/proc/$p/status\" 2> /dev/null); k=$((k + ${{a:-0}})); done; echo \"$n $k\"; done"
    )
}

/// The answer to that, in megabytes.
pub(in crate::rehearse) fn read(said: &str) -> BTreeMap<String, u64> {
    said.lines().filter_map(|l| l.split_once(' ')).filter_map(|(n, k)| Some((n.to_string(), k.trim().parse::<u64>().ok()? >> 10))).filter(|n| n.1 > 0).collect()
}

/// The most that each node had, when L1 had settled how many batches, and what it had last.
#[derive(Default)]
pub(in crate::rehearse) struct Held(BTreeMap<String, Most>);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub(in crate::rehearse) struct Most {
    pub most_mb: u64,
    pub at_batch: Option<u64>,
    pub last_mb: u64,
}

impl Held {
    /// Take in a look. Whoever has more than `bound` megabytes for the first time is said.
    pub fn look(&mut self, now: &BTreeMap<String, u64>, settled: Option<u64>, bound: Option<u64>) -> Vec<String> {
        let mut over = vec![];
        for (n, mb) in now {
            let m = self.0.entry(n.clone()).or_default();
            if let Some(b) = bound.filter(|b| m.most_mb <= *b && mb > b) {
                over.push(format!("{n} has {mb} MB of memory for itself, and the plan allows {b}; L1 has settled {}", settled.map_or("nobody knows how many batches".into(), |s| format!("{s} batches"))));
            }
            if *mb > m.most_mb {
                (m.most_mb, m.at_batch) = (*mb, settled);
            }
            m.last_mb = *mb;
        }
        over
    }

    pub fn said(&self) -> Value {
        json!(self.0)
    }
}

/// Look until `done`, and write each look into `path`.
pub(super) fn watch(r: &Running<'_>, path: &Path, done: &AtomicBool) -> Held {
    let mut held = Held::default();
    let bound = r.p.node_mb;
    // A prover needs what its proofs take, and Solana is not ours.
    let bounded = |n: &str| !n.contains("prover-");
    while !done.load(Ordering::SeqCst) {
        let begun = Instant::now();
        let settled = r.settled().ok();
        let mut line = format!("{}\t{}", now().as_secs(), settled.map_or("-".into(), |s| s.to_string()));
        for m in &r.p.machines {
            let nodes: Vec<&String> = m.runs.iter().filter(|n| r.net.urls.contains_key(*n) || n.starts_with(OUTSIDE)).collect();
            // One that does not answer is looked at the next time: whether it is away is said elsewhere.
            let Ok(all) = m.sh(&asked(&r.p.root(m), &nodes)).map(|s| read(&s)) else { continue };
            all.iter().for_each(|(n, mb)| line += &format!("\t{n}={mb}"));
            let (own, provers): (BTreeMap<_, _>, BTreeMap<_, _>) = all.into_iter().partition(|(n, _)| bounded(n));
            held.look(&own, settled, bound).into_iter().for_each(|w| r.fails(w));
            held.look(&provers, settled, None);
        }
        let wrote = fs::OpenOptions::new().create(true).append(true).open(path).and_then(|mut f| f.write_all(format!("{line}\n").as_bytes()));
        if let Err(e) = wrote {
            r.fails(format!("{}: {e}", path.display()));
            break;
        }
        while begun.elapsed() < EVERY && !done.load(Ordering::SeqCst) {
            std::thread::sleep(Duration::from_millis(500));
        }
    }
    held
}
