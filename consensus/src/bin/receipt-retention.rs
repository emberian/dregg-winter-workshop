//! Native Run10 subscriber retention. The Lean tables choose operations,
//! the host verifies openings, and the receiver supplies both trusted pins.
use borsh::{BorshDeserialize, BorshSerialize};
use sha3::{Digest, Keccak256};
use std::{
    fs::{self, File},
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};
#[path = "receipt_retention/activity.rs"]
mod activity;
#[path = "receipt_retention/history.rs"]
mod history;
#[path = "receipt_retention/store.rs"]
mod store;
use activity::{Program, Request, Source, Status};
use history::{Hash, Head, Receipt};
use store::{protect, Store};

const OWED: [u8; 7] = [0, 2, 3, 4, 5, 6, 7];

struct Gate {
    old: Hash,
    receipts: Vec<Receipt>,
    out: PathBuf,
    reader: Program,
    retain: Program,
}

fn expiry_matches(record: &[u8; 197]) -> bool {
    record[136] == 2
        && Keccak256::new()
            .chain_update(b"JSP2REV1/ACCOUNT/v1")
            .chain_update(record)
            .finalize()[..]
            == history::unhex::<32>(
                "0d7e18cedc09506232ffa389bb2f57664e8d9f486af791f5a7e620a79a2f9918",
            )
}

fn main() {
    let args = std::env::args_os().collect::<Vec<_>>();
    if args[1] == "publish" {
        let (prior, next, extra): (Store, Head, Vec<Hash>) =
            borsh::from_reader(&mut io::stdin().lock()).unwrap();
        assert!(prior.publish(Path::new(&args[2]), &next, &extra));
        // Simulate a stalled reply after local publication. The controller
        // watches the store independently and kills this child.
        loop {
            std::thread::park();
        }
    }
    if args[1] == "reader" {
        let table = Program::load(Path::new(&args[2]), "ReceiptActivity.Op.");
        let request: Request = borsh::from_reader(&mut io::stdin().lock()).unwrap();
        borsh::to_writer(io::stdout().lock(), &request.renew(&table)).unwrap();
        return;
    }
    let out = PathBuf::from(&args[1]);
    // Receiver-selected Run10/observations/v1 pin for the expire order,
    // its registration, original block pair and public policy.
    let pin = "f2cc77f143da45178da7d591da5e841525896abca8e4f872d46d023f3e769bb9";
    let response = Command::new(&args[2])
        .arg("resume")
        .arg(&args[3])
        .arg(pin)
        .args(["--names", "expire"])
        .output()
        .unwrap();
    assert!(
        response.status.success(),
        "{}",
        String::from_utf8_lossy(&response.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&response.stdout).unwrap();
    assert_eq!(
        report["facts"],
        serde_json::json!([
            "accepted:0d7e18cedc09506232ffa389bb2f57664e8d9f486af791f5a7e620a79a2f9918"
        ])
    );
    let record = history::unhex::<197>(report["records"][0].as_str().unwrap());
    assert!(
        expiry_matches(&record),
        "question 4 requires the certified expiry"
    );
    let mut changed = record;
    changed[137] ^= 1;
    assert!(
        !expiry_matches(&changed),
        "changed time preserved expiry pin"
    );
    fs::write(out.join("expire.json"), response.stdout).unwrap();

    let (old, receipts, base, append) = history::issue();
    let gate = Gate {
        old,
        receipts,
        reader: Program::load(&out.join("receipt.table"), "ReceiptActivity.Op."),
        retain: Program::load(&out.join("retain.table"), "RetainActivity.Op."),
        out,
    };
    let a = gate.exercise(&base, 15, 1, append);
    let b = gate.exercise(&base, 1, 15, append);
    assert_ne!(a.0, b.0);
    assert_eq!(a.1, b.1);
    assert_eq!(a.2, b.2);
    println!("Both schedules returned identical verified openings for all seven subscribers.");
}

const POLICIES: [u8; 3] = [0, 1, 127]; // forward, holder 0 silent, isolated
type Row = (Vec<Hash>, Vec<usize>);

fn csv(values: &[usize]) -> String {
    values
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

fn bundles(head: &Head, append: bool) -> Vec<Vec<Hash>> {
    // Charge a shared hash just once. Only the outgoing retry can contribute
    // new words. The second replacement also offers its right subtree.
    let mut words = vec![];
    for i in OWED {
        let upper = head.last.upper(head, i);
        words.push(upper[0]);
        if append {
            words.push(*upper.last().unwrap())
        }
    }
    words.sort();
    words.dedup();
    assert!(words.len() <= 4);
    (0..1usize << words.len())
        .map(|mask| {
            words
                .iter()
                .enumerate()
                .filter_map(|(j, &h)| (mask >> j & 1 == 1).then_some(h))
                .collect()
        })
        .collect()
}

fn required(futures: &[usize]) -> Vec<usize> {
    futures
        .iter()
        .flat_map(|&f| OWED.map(|i| 16 * f + usize::from(i)))
        .collect()
}

impl Gate {
    fn coverage(&self, head: &Head, data: &[Hash], silent: u8, cold: bool) -> Vec<Receipt> {
        let mut peers = vec![];
        let mut recovered = vec![];
        for (j, r) in self.receipts.iter().enumerate() {
            let req = Request {
                old: self.old,
                receipt: r.clone(),
                source: Source::Preview(head.clone(), data.to_vec(), peers.clone()),
            };
            let answer = if cold {
                req.cold(&self.out.join("receipt.table"))
            } else {
                req.renew(&self.reader)
            };
            if let Some(answer) = answer {
                let mut expected = r.clone();
                expected.path.clone_from(&answer.path);
                assert_eq!(expected, answer);
                assert_eq!(answer.root(head.count, true), head.root);
                if silent >> j & 1 == 0 {
                    peers.push(answer.clone())
                }
                recovered.push(answer);
            }
        }
        recovered
    }

    fn rows(&self, before: &Store, after: &Head, policies: &[u8]) -> Vec<Row> {
        bundles(&before.head, after.count == 17)
            .into_iter()
            .map(|offer| {
                let data = [before.archive.as_slice(), &offer].concat();
                let covered = policies
                    .iter()
                    .enumerate()
                    .flat_map(|(f, &silent)| {
                        self.coverage(after, &data, silent, false)
                            .into_iter()
                            .map(move |r| 16 * f + usize::from(r.index))
                    })
                    .collect();
                (offer, covered)
            })
            .collect()
    }

    fn select<'a>(&self, rows: &'a [Row], futures: &[usize], limit: usize) -> Option<&'a [Hash]> {
        let required = required(futures);
        let offers: Vec<_> = rows
            .iter()
            .filter(|(data, _)| 32 * data.len() <= limit)
            .collect();
        let mut cmd = Command::new(self.out.join("select"));
        cmd.arg(csv(&required));
        for (data, covered) in &offers {
            let mut values = vec![32 * data.len()];
            values.extend(covered);
            cmd.arg(csv(&values));
        }
        let result = cmd.output().unwrap();
        assert!(result.status.success());
        let message = String::from_utf8(result.stdout).unwrap();
        match message.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["hold"] => None,
            ["keep", id, bytes] => {
                let (data, covered) = offers[id.parse::<usize>().unwrap()];
                assert_eq!(32 * data.len(), bytes.parse::<usize>().unwrap());
                assert!(required.iter().all(|i| covered.contains(i)));
                Some(data)
            }
            _ => panic!("bad selector verdict"),
        }
    }

    fn reopened(&self, dir: &Path, head: &Head) -> Vec<Receipt> {
        self.receipts
            .iter()
            .map(|r| {
                let request = Request {
                    old: self.old,
                    receipt: r.clone(),
                    source: Source::Installed(dir.to_str().unwrap().to_owned(), head.pin()),
                };
                let returned = request.cold(&self.out.join("receipt.table")).unwrap();
                let mut expected = r.clone();
                expected.path.clone_from(&returned.path);
                assert_eq!(returned, expected);
                assert_eq!(returned.root(head.count, true), head.root);
                returned
            })
            .collect()
    }

    // Compare the subscriber-independent broadcast to the compiler's
    // chosen archive. For each changed interval, test exactly who stalls.
    fn broadcast(&self, head: &Head, words: [Hash; 4], archive: &[Hash]) {
        let mut sorted = words;
        sorted.sort();
        let mut chosen = archive.to_vec();
        chosen.sort();
        assert_eq!(chosen, sorted);
        let check = |mask: usize, data: &[Hash]| {
            let recovered = self.coverage(head, data, 127, false);
            let expected = OWED.into_iter().filter(|i| {
                let level = (*i ^ 1).ilog2();
                mask & 8 != 0 && mask & (1 << level) != 0
            });
            assert!(recovered.iter().map(|r| r.index).eq(expected));
        };
        for mask in 0..16 {
            let data: Vec<_> = words
                .iter()
                .enumerate()
                .filter_map(|(j, &w)| (mask & (1 << j) != 0).then_some(w))
                .collect();
            check(mask, &data);
        }
        for j in 0..4 {
            let mut bad = words;
            bad[j][0] ^= 1;
            check(15 ^ (1 << j), &bad);
        }
        println!(
            "Broadcast from two fill paths matched the archive, 16 subsets and four flips checked"
        );
    }

    fn exercise(
        &self,
        base: &Head,
        first: u8,
        last: u8,
        append: Hash,
    ) -> (Hash, Vec<Receipt>, Vec<Receipt>) {
        let dir = self.out.join(format!("last-{last}"));
        let before = Store {
            head: base.fill(first),
            archive: vec![],
        };
        before.initialize(&dir);
        let mut broadcast = [None; 4];
        before.head.collect(&mut broadcast);
        let after = before.head.fill(last);
        after.collect(&mut broadcast);
        let rows = self.rows(&before, &after, &POLICIES);
        let options = [0, 1, 2].map(|f| self.select(&rows, &[f], 96).unwrap());
        let costs = options.map(|o| 32 * o.len());
        assert_eq!(costs, if last == 15 { [32, 64, 96] } else { [0; 3] });
        let chosen = self.select(&rows, &[0, 1, 2], 96).unwrap();
        assert_eq!(chosen.len() * 32, costs[2]);
        let readback = |data: &[Hash]| {
            POLICIES
                .iter()
                .all(|&silent| self.coverage(&after, data, silent, true).len() == OWED.len())
        };
        let publish = |data: &[Hash]| before.publish(&dir, &after, data);
        if last == 15 {
            let schedules: Vec<_> = (0..128).collect();
            let cases = self.rows(&before, &after, &schedules);
            let prices: Vec<_> = (0..8)
                .map(|n| {
                    let futures: Vec<_> = (0usize..128).filter(|f| f.count_ones() <= n).collect();
                    self.select(&cases, &futures, 96).unwrap().len() * 32
                })
                .collect();
            assert_eq!(prices, [32, 64, 64, 96, 96, 96, 96, 96]);
            println!("128 forwarding schedules, bytes by maximum silent holders {prices:?}");

            let short = self.select(&rows, &[0, 1, 2], 95);
            assert_eq!(
                protect(
                    &self.retain,
                    &dir.join("short"),
                    short,
                    readback,
                    publish,
                    ""
                ),
                Status::Refuse
            );
            assert!(!dir.join("short").exists());
            let lies = vec![(vec![], required(&[0, 1, 2]))];
            let lie = self.select(&lies, &[0, 1, 2], 0);
            assert_eq!(lie, Some(&[][..]));
            assert_eq!(
                protect(&self.retain, &dir.join("lie"), lie, readback, publish, ""),
                Status::Refuse
            );
            fs::write(dir.join("torn"), &chosen.as_flattened()[..95]).unwrap();
            assert_eq!(
                protect(
                    &self.retain,
                    &dir.join("torn"),
                    Some(chosen),
                    readback,
                    publish,
                    ""
                ),
                Status::Refuse
            );
            let mut bad = chosen.to_vec();
            bad[0][0] ^= 1;
            assert_eq!(
                protect(
                    &self.retain,
                    &dir.join("bad"),
                    Some(&bad),
                    readback,
                    publish,
                    ""
                ),
                Status::Refuse
            );
            let alone = self.coverage(&after, options[0], 1, false);
            assert_eq!(alone.iter().map(|r| r.index).collect::<Vec<_>>(), [0]);
            let one = before.head.last.upper(&before.head, 7);
            let test = |data: Vec<Hash>| {
                Request {
                    old: self.old,
                    receipt: self.receipts.last().unwrap().clone(),
                    source: Source::Preview(after.clone(), data, vec![]),
                }
                .cold(&self.out.join("receipt.table"))
            };
            assert!(test(vec![]).is_none());
            assert!(test(vec![one[0]]).is_some());
            let mut changed = one[0];
            changed[0] ^= 1;
            assert!(test(vec![changed]).is_none());
        }
        let stage = dir.join("stage");
        let run = |interrupt| {
            protect(
                &self.retain,
                &stage,
                Some(chosen),
                readback,
                |data| {
                    if interrupt == "replace" {
                        before.lose_ack(&dir, &after, data)
                    } else {
                        publish(data)
                    }
                },
                interrupt,
            )
        };
        assert_eq!(run("checkpoint"), Status::Interrupted);
        assert_eq!(Store::read(&dir), before);
        let competing = dir.join("competing");
        before.initialize(&competing);
        let rival = before.head.append(append);
        assert!(before.publish(&competing, &rival, &[]));
        assert_eq!(
            protect(
                &self.retain,
                &stage,
                Some(chosen),
                readback,
                |data| before.publish(&competing, &after, data),
                ""
            ),
            Status::Refuse
        );
        assert_eq!(Store::read(&competing).head, rival);
        assert_eq!(run("replace"), Status::Interrupted);
        assert_eq!(Store::read(&dir).head, after);
        assert_eq!(run(""), Status::Done);
        let installed = Store::read(&dir);
        assert_eq!(installed.archive, chosen);
        for (policy, bundle) in POLICIES.into_iter().zip(options) {
            assert_eq!(self.coverage(&after, bundle, policy, true).len(), 7);
        }
        let at16 = self.reopened(&dir, &after);
        for (old, pin) in [(self.old, before.head.pin()), (after.root, after.pin())] {
            let wrong = Request {
                old,
                receipt: self.receipts[0].clone(),
                source: Source::Installed(dir.to_str().unwrap().to_owned(), pin),
            };
            assert!(wrong.cold(&self.out.join("receipt.table")).is_none());
        }
        println!("Revision 18 last={last}, bytes [forward, silent0, isolated] {costs:?}, seven cold openings");

        let next = after.append(append);
        assert!(self.coverage(&next, chosen, 127, false).is_empty());
        let rows = self.rows(&installed, &next, &[127]);
        let extra = self.select(&rows, &[0], 128).unwrap();
        assert_eq!((chosen.len() + extra.len()) * 32, 128);
        assert_eq!(
            protect(
                &self.retain,
                &dir.join("append-stage"),
                Some(extra),
                |data| self
                    .coverage(&next, &[chosen, data].concat(), 127, true)
                    .len()
                    == 7,
                |data| installed.publish(&dir, &next, data),
                ""
            ),
            Status::Done
        );
        let final_store = Store::read(&dir);
        assert_eq!(final_store.archive, [chosen, extra].concat());
        self.broadcast(&next, broadcast.map(Option::unwrap), &final_store.archive);
        let at17 = self.reopened(&dir, &next);
        // A reader can use an independent copy with the same expected pin.
        // The helper receives only the surviving path.
        let replica = dir.join("replica");
        final_store.initialize(&replica);
        assert_eq!(self.reopened(&replica, &next), at17);
        println!(
            "Revision 19 added {} B, 128 B total, seven cold openings",
            32 * extra.len()
        );
        (after.pin(), at16, at17)
    }
}
