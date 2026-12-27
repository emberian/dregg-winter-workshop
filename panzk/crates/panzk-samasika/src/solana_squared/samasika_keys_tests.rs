// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a key keeps, what it can still lead, and what a crash leaves of it.
use super::*;
use std::cell::RefCell;
use std::rc::Rc;
use std::time::Instant;

/// A hash for comparing the schedule with Lean's, call by call (Lean `Keys.Vectors.toy`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Toy;

impl Compress for Toy {
    fn h(a: Root, b: Root) -> Root {
        const C: [u64; 8] = [0x9e3779b97f4a7c15, 0xbf58476d1ce4e5b9, 0x94d049bb133111eb, 0x2545f4914f6cdd1d, 0xd6e8feb86659fd93, 0xa0761d6478bd642f, 0xe7037ed1a0b428db, 0x8ebc6af09c88c6e3];
        let t = a.iter().chain(&b).zip(C).fold(1u64, |t, (x, c)| (t ^ x).wrapping_mul(c).rotate_left(23));
        [t, t.wrapping_mul(C[0]) ^ 1, t.wrapping_mul(C[1]) ^ 2, t.wrapping_mul(C[2]) ^ 3]
    }
}

const K: Root = [11, 22, 33, 44];

fn key<C: Compress>(depth: u32) -> Kept<C> {
    Kept::new(depth, K).expect("a depth in range")
}

fn at<C: Compress>(depth: u32, n: u64) -> Kept<C> {
    let mut k = key(depth);
    k.advance(n);
    k
}

/// Lean's `Keys.Vectors.vectors`, line by line: the blocks of the labels, and with [`Toy`] what is kept at each place of a key
/// of sixteen, every place's secret, one-time key and leaf, the root, and every place's siblings.
#[test]
fn the_schedule_is_leans() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm/samasika_key_vectors.txt");
    let text = std::fs::read_to_string(path).expect("scripts/emit-all panzk/sem-vm-state writes the vectors");
    let mut seen = [0; 5];
    let tree = KeyTree::<Toy>::build(&key(4), 2).unwrap();
    for line in text.lines() {
        let mut words = line.split(' ');
        let tag = words.next().unwrap();
        let n: Vec<u64> = words.map(|w| w.parse().unwrap()).collect();
        let roots = |from: usize| n[from..].chunks(4).map(|c| c.try_into().unwrap()).collect::<Vec<Root>>();
        match tag {
            "l" => {
                let label = match n[0] {
                    0 => Label::Ggm { ht: n[1] as u32, lo: n[2] },
                    1 => Label::Rho { place: n[1] },
                    2 => Label::Sec { place: n[1], chain: n[2] },
                    3 => Label::Step { chain: n[1], step: n[2] },
                    _ => Label::Zero,
                };
                assert_eq!(label.block()[..], n[3..], "{line}");
            }
            "f" => {
                let kept = at::<Toy>(n[0] as u32, n[1]);
                let nodes: Vec<u64> = kept.nodes.iter().flat_map(|x| [x.ht as u64, x.lo].into_iter().chain(x.seed)).collect();
                assert_eq!(nodes, n[2..], "{line}");
            }
            "s" => {
                let seed = key::<Toy>(n[0] as u32).seed_of(n[1]).unwrap();
                assert_eq!(vec![seed.rho(), seed.one_time_key(), seed.leaf()], roots(2), "{line}");
            }
            "r" => assert_eq!(vec![tree.root()], roots(1), "{line}"),
            "p" => {
                let mut t = tree.clone();
                assert!(t.hold(&key(4), n[1]));
                assert_eq!(t.siblings(n[1]).unwrap(), roots(2), "{line}");
            }
            _ => panic!("{line}"),
        }
        seen["lfsrp".find(tag).unwrap()] += 1;
    }
    assert_eq!(seen, [9, 17, 16, 1, 16]);
}

/// Lean `advance_frontier`: what is kept at a later place, from what is kept at an earlier one.
#[test]
fn later_from_what_is_kept() {
    for a in 0..=64 {
        for b in a..=64 {
            let mut k = at::<Toy>(6, a);
            k.advance(b);
            assert!(k == at(6, b), "{a} then {b}");
        }
    }
}

/// Lean `frontier_covers`, `frontier_length`, `frontier_reach`: every place from `n` on is led as by the whole key, no place
/// before it is, and a record that says otherwise is refused.
#[test]
fn kept_leads_the_rest_and_nothing_behind() {
    let whole = key::<Turbo>(6);
    for n in 0..=64u64 {
        let k = at::<Turbo>(6, n);
        assert!(k.seeds() <= 7 && k.next() == n);
        for p in 0..64 {
            match k.seed_of(p) {
                Some(s) => assert!(p >= n && s.leaf() == whole.seed_of(p).unwrap().leaf()),
                None => assert!(p < n),
            }
        }
        assert!(k.nodes.iter().all(|x| x.lo >= n));
        let bytes = k.to_bytes();
        assert!(Kept::<Turbo>::from_bytes(&bytes).is_some_and(|back| back == k));
        assert!(Kept::<Turbo>::from_bytes(&bytes[..bytes.len() - 1]).is_none());
        // The seeds of an earlier place under the number of a later one: seeds over erased places.
        if n > 0 {
            let mut stale = at::<Turbo>(6, n - 1).to_bytes();
            stale[4..12].copy_from_slice(&n.to_le_bytes());
            assert!(Kept::<Turbo>::from_bytes(&stale).is_none(), "{n}");
        }
    }
    // Past the last place there is nothing more to erase.
    assert!(at::<Turbo>(6, 64).seeds() == 0 && at::<Turbo>(6, 1000) == at(6, 64) && Kept::<Turbo>::new(MAX_DEPTH + 1, K).is_none());
}

/// Lean `climb_siblings`: a place's siblings take its leaf to the root, slot after slot, over slots that are skipped and from
/// one chunk into the next, with every place behind erased.
#[test]
fn every_place_opens_to_the_root() {
    let mut kept = key::<Toy>(6);
    let mut tree = KeyTree::<Toy>::build(&kept, 2).unwrap();
    let root = tree.root();
    assert!(tree == KeyTree::from_chunks(6, 2, tree.chunks().to_vec()).unwrap());
    for place in [0, 1, 2, 5, 6, 7, 8, 20, 21, 22, 23, 63] {
        assert!(tree.hold(&kept, place));
        let seed = kept.take(place).unwrap();
        let siblings = tree.siblings(place).unwrap();
        assert!(siblings.len() == 6 && climb::<Toy>(&siblings, place, seed.leaf()) == root, "{place}");
        // Another place's leaf does not.
        assert!(climb::<Toy>(&siblings, place ^ 1, seed.leaf()) != root);
        assert!(kept.seed_of(place).is_none() && kept.take(place).is_none());
    }
    // A chunk with an erased place is not made again from the seeds, only put back from its leaves.
    let mut kept = key::<Toy>(6);
    let (_, leaves) = (tree.hold(&kept, 9), tree.held_leaves().unwrap().1.to_vec());
    kept.take(9).unwrap();
    let mut again = KeyTree::<Toy>::from_chunks(6, 2, tree.chunks().to_vec()).unwrap();
    assert!(!again.hold(&kept, 10) && again.siblings(10).is_none());
    assert!(!again.put(3, leaves.clone()) && again.put(2, leaves) && again.hold(&kept, 10));
    assert!(climb::<Toy>(&again.siblings(10).unwrap(), 10, kept.seed_of(10).unwrap().leaf()) == root);
}

/// What a taken seed shows for a message's digits reads to its one-time key, and to another for digits it was not shown for.
#[test]
fn a_signature_reads_to_the_key() {
    let seed = key::<Turbo>(3).seed_of(5).unwrap();
    let digits: [u64; CHAINS] = std::array::from_fn(|j| (j as u64 * 7 + 3) % 4);
    let shown = seed.sign(&digits);
    assert!(read_key::<Turbo>(&shown, &digits) == Some(seed.one_time_key()));
    let mut lower = digits;
    lower[9] -= 1;
    assert!(digits[9] > 0 && read_key::<Turbo>(&shown, &lower).is_some_and(|k| k != seed.one_time_key()));
    assert!(read_key::<Turbo>(&shown[1..], &digits).is_none());
    assert!(seed.leaf() == Turbo::h(seed.rho(), seed.one_time_key()));
}

// --- Crashes ---

#[derive(Default)]
struct Platters {
    durable: [Vec<u8>; 2],
    /// Written and not yet made durable.
    pending: [Option<Vec<u8>>; 2],
    ops: usize,
    crash_at: Option<usize>,
}

/// A disk that stops at a chosen operation.
#[derive(Clone, Default)]
struct MemDisk(Rc<RefCell<Platters>>);

impl MemDisk {
    fn holding(records: [Vec<u8>; 2]) -> Self {
        MemDisk(Rc::new(RefCell::new(Platters { durable: records, ..Default::default() })))
    }

    fn tick(&self) -> io::Result<()> {
        let mut p = self.0.borrow_mut();
        if p.crash_at == Some(p.ops) {
            return Err(io::Error::other("the power went"));
        }
        p.ops += 1;
        Ok(())
    }

    /// Everything the two records may hold after the power went: a record written and not made durable is the old one, the
    /// new one, or the new one up to some byte and the old one after it.
    fn after_the_crash(&self) -> Vec<[Vec<u8>; 2]> {
        let p = self.0.borrow();
        let ways = |r: usize| -> Vec<Vec<u8>> {
            let old = p.durable[r].clone();
            let Some(new) = &p.pending[r] else { return vec![old] };
            let torn = [1, 8, 19, 21, 64, 400, RECORD - 33, RECORD - 1].into_iter().map(|cut| {
                let mut t = new[..cut].to_vec();
                t.extend(old.iter().skip(cut));
                t
            });
            [old.clone(), new.clone()].into_iter().chain(torn).collect()
        };
        let (a, b) = (ways(0), ways(1));
        a.iter().flat_map(|x| b.iter().map(|y| [x.clone(), y.clone()])).collect()
    }
}

impl Disk for MemDisk {
    fn read(&mut self, record: usize) -> io::Result<Vec<u8>> {
        let p = self.0.borrow();
        Ok(p.pending[record].clone().unwrap_or_else(|| p.durable[record].clone()))
    }

    fn write(&mut self, record: usize, bytes: &[u8]) -> io::Result<()> {
        // A write that is interrupted may have reached the disk in part.
        self.0.borrow_mut().pending[record] = Some(bytes.to_vec());
        self.tick()
    }

    fn sync(&mut self) -> io::Result<()> {
        self.tick()?;
        let mut p = self.0.borrow_mut();
        for r in 0..2 {
            if let Some(new) = p.pending[r].take() {
                p.durable[r] = new;
            }
        }
        Ok(())
    }
}

fn seed_bytes(x: &Node) -> Vec<u8> {
    x.seed.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// The power goes at every operation of a run of slots, and the records are left every way they can be. The key opens again as
/// it was before the interrupted slot or after it, never behind a slot whose seed was handed out; and from the moment a seed is
/// handed out no record holds a seed that could remake it, torn records included.
#[test]
fn a_crash_leaves_before_or_after() {
    let places = [0u64, 1, 5, 6, 40, 41, 200];
    let whole = key::<Turbo>(8);
    let mut crashes = 0;
    for crash_at in 0.. {
        let disk = MemDisk::default();
        let mut store = Store::create(disk.clone(), whole.clone()).unwrap();
        let start = disk.0.borrow().ops;
        disk.0.borrow_mut().crash_at = Some(start + crash_at);
        // The place past the last seed handed out, and the one the interrupted call was erasing up to.
        let (mut done, mut trying) = (0, None);
        for place in places {
            match store.take(place) {
                Ok(seed) => {
                    assert!(seed.is_some_and(|s| s.leaf() == whole.seed_of(place).unwrap().leaf()));
                    done = place + 1;
                }
                Err(_) => {
                    trying = Some(place + 1);
                    // A store that failed hands out nothing more.
                    assert!(store.take(place + 1).is_err() && store.advance(place + 2).is_err());
                    break;
                }
            }
        }
        let Some(trying) = trying else {
            assert!(store.kept() == &at(8, 201) && crash_at == 4 * places.len());
            break;
        };
        crashes += 1;
        // The seeds over places behind `done`: held at some time before, and by no state from `done` on.
        let gone: Vec<Vec<u8>> = (0..done).flat_map(|n| at::<Turbo>(8, n).nodes.iter().filter(|x| x.lo < done).map(seed_bytes).collect::<Vec<_>>()).collect();
        for image in disk.after_the_crash() {
            for record in &image {
                assert!(gone.iter().all(|s| !record.windows(32).any(|w| w == &s[..])), "an erased seed is on the disk");
            }
            let again = MemDisk::holding(image);
            let store = Store::open(again.clone()).expect("a whole record");
            let n = store.kept().next();
            assert!((n == done || n == trying) && store.kept() == &at(8, n), "{done} {trying} {n}");
            // Opening leaves both records at the one state.
            let p = again.0.borrow();
            assert!(p.durable[0] == p.durable[1] && decode(&p.durable[0]).is_some_and(|r| r.1 == at(8, n)));
        }
    }
    assert_eq!(crashes, 4 * places.len());
}

/// A disk with no key is no key, a disk with one takes no second, and a record of another key's bytes is not read as whole.
#[test]
fn a_store_is_made_once_and_never_guessed() {
    assert!(Store::open(MemDisk::default()).is_err());
    let disk = MemDisk::default();
    let mut store = Store::create(disk.clone(), key(8)).unwrap();
    assert!(Store::create(disk.clone(), key(8)).is_err());
    assert!(store.take(3).unwrap().is_some() && store.take(3).unwrap().is_none() && store.take(2).unwrap().is_none());
    store.advance(100).unwrap();
    store.advance(50).unwrap();
    assert!(Store::open(disk.clone()).unwrap().kept() == &at(8, 100));
    // One flipped bit in either record: the other is the key. In both: none.
    let flip = |r: &[u8], at: usize| r.iter().enumerate().map(|(i, b)| if i == at { b ^ 1 } else { *b }).collect::<Vec<u8>>();
    let d = disk.0.borrow().durable.clone();
    for i in [0, 9, 17, 30, 500, RECORD - 1] {
        assert!(Store::open(MemDisk::holding([flip(&d[0], i), d[1].clone()])).unwrap().kept() == &at(8, 100));
        assert!(Store::open(MemDisk::holding([d[0].clone(), flip(&d[1], i)])).unwrap().kept() == &at(8, 100));
        assert!(Store::open(MemDisk::holding([flip(&d[0], i), flip(&d[1], i)])).is_err());
    }
}

/// What a key costs: making its tree, and a slot. Run with `--ignored --nocapture`.
#[test]
#[ignore = "a measurement"]
fn what_a_key_costs() {
    let kept = key::<Turbo>(26);
    let t = Instant::now();
    let digest = KeyTree::<Turbo>::chunk_digest(&kept, 10, 12345).unwrap();
    let chunk = t.elapsed();
    let t = Instant::now();
    let mut k = kept.clone();
    for place in 0..1000 {
        std::hint::black_box(k.take(place * 3).unwrap().rho());
    }
    let slot = t.elapsed() / 1000;
    let t = Instant::now();
    let seed = kept.seed_of(777).unwrap();
    let (key, shown) = (seed.one_time_key(), seed.sign(&[1; CHAINS]));
    let sign = t.elapsed();
    println!("a chunk of 1024 leaves: {chunk:?} (so 2^26 leaves: {:.0} core-seconds); a slot's take and secret: {slot:?}; a one-time key and a signature: {sign:?}; {digest:?} {key:?} {}", chunk.as_secs_f64() * 65536.0, shown.len());
}
