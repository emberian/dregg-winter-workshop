//! Public-agent history/v1 restricted to the 8, 16 and 17 leaf fixtures.
//! Each receipt owns one answer and its opening. No source tree on renewal.
use super::*;
use sha2::{Digest, Sha256};

pub type Hash = [u8; 32];
const DOMAIN: &[u8] = b"PanZK/public-agent/history/v1\0";
const WATCH: &str = "51951e60db6a352eff311be354b5320f19b4043fe98f2ee09e21414b876c0511";

pub fn digest(parts: &[&[u8]]) -> Hash {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p)
    }
    h.finalize().into()
}

pub fn unhex<const N: usize>(s: &str) -> [u8; N] {
    assert_eq!(s.len(), 2 * N);
    assert!(s
        .bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)));
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

// Request 4 projects only the expiry outcome, released at slot 12.
// Keep the sorted canonical public-agent JSON encoding and four-waiter scope.
pub fn answer() -> Hash {
    digest(&[format!(r#"{{"field":"outcome","id":4,"kind":"expiry","order":"expire","released":12,"scope":"{WATCH}","value":"expiry"}}"#).as_bytes()])
}

fn leaf(index: u8, audience: Hash, resolved: bool) -> Hash {
    let scope = digest(&[format!(r#"["PanZK/public-demand/v2","{WATCH}",4]"#).as_bytes()]);
    let fact = answer();
    digest(&[
        DOMAIN,
        b"L",
        &(index as u64).to_be_bytes(),
        &scope,
        &[4],
        &audience,
        &[resolved as u8],
        if resolved { &fact } else { &[] },
    ])
}

fn node(level: usize, left: Hash, right: Hash) -> Hash {
    digest(&[DOMAIN, b"N", &[level as u8 + 1], &left, &right])
}

fn bag(count: u8, peaks: &[Hash]) -> Hash {
    digest(&[DOMAIN, b"R", &[0; 8], &[count], peaks.as_flattened()])
}

#[derive(BorshSerialize, BorshDeserialize, Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub index: u8,
    audience: Hash,
    // Bottom-up siblings, followed by the other peak if count is 17.
    pub path: Vec<Hash>,
}

impl Receipt {
    fn branch(&self, level: usize, resolved: bool) -> Hash {
        let mut h = leaf(self.index, self.audience, resolved);
        for (i, &s) in self.path[..level].iter().enumerate() {
            h = if self.index >> i & 1 == 0 {
                node(i, h, s)
            } else {
                node(i, s, h)
            };
        }
        h
    }

    pub fn root(&self, count: u8, resolved: bool) -> Hash {
        assert!(self.index < count);
        let (height, words) = match (count, self.index) {
            (8, _) => (3, 3),
            (16, _) => (4, 4),
            (17, 16) => (0, 1),
            (17, _) => (4, 5),
            _ => panic!("unsupported history shape"),
        };
        assert_eq!(self.path.len(), words);
        let own = self.branch(height, resolved);
        if count == 17 {
            if self.index == 16 {
                bag(count, &[self.path[0], own])
            } else {
                bag(count, &[own, self.path[4]])
            }
        } else {
            bag(count, &[own])
        }
    }

    pub fn upper(&self, head: &Head, target: u8) -> Vec<Hash> {
        assert_eq!(self.root(head.count, true), head.root);
        assert!(target < 8);
        if self.index == 16 {
            return vec![self.branch(0, true)];
        }
        if self.index == target {
            return self.path.clone();
        }
        let fork = (self.index ^ target).ilog2() as usize;
        let mut suffix = vec![self.branch(fork, true)];
        suffix.extend_from_slice(&self.path[fork + 1..]);
        suffix
    }

    pub fn graft(&self, head: &Head, suffix: &[Hash]) -> Option<Self> {
        let words = if head.count == 17 { 5 } else { 4 };
        let fork = words - suffix.len();
        let mut candidate = self.clone();
        candidate.path = self.path.get(..fork)?.to_vec();
        candidate.path.extend_from_slice(suffix);
        (candidate.root(head.count, true) == head.root).then_some(candidate)
    }
}

#[derive(BorshSerialize, BorshDeserialize, Clone, Debug, PartialEq, Eq)]
pub struct Head {
    pub revision: u64,
    pub prior: Hash,
    pub count: u8,
    pub root: Hash,
    pub last: Receipt,
    waiting: Vec<Receipt>,
}

impl Head {
    // All sibling intervals adjacent to the initial eight positions.
    // The first fill changes the left three levels or the right half.
    // The second changes the complementary levels. No subscriber registry.
    pub fn collect(&self, bundle: &mut [Option<Hash>; 4]) {
        assert_eq!(self.count, 16);
        assert_eq!(self.last.root(16, true), self.root);
        for (level, slot) in bundle.iter_mut().enumerate() {
            let sibling_start = ((self.last.index >> level) ^ 1) << level;
            if sibling_start < 8 {
                assert!(slot.replace(self.last.branch(level, true)).is_none());
            }
        }
    }

    pub fn pin(&self) -> Hash {
        digest(&[b"dww/retention/head/v1\0", &borsh::to_vec(self).unwrap()])
    }

    // Reopen the outstanding request under the predecessor and change
    // only that leaf. Repair the sibling of each remaining pending request.
    pub fn fill(&self, index: u8) -> Head {
        assert_eq!(self.count, 16);
        let mut waiting = self.waiting.clone();
        let last = waiting.remove(waiting.iter().position(|r| r.index == index).unwrap());
        assert_eq!(last.root(16, false), self.root);
        let root = last.root(16, true);
        for r in &mut waiting {
            assert_eq!(r.root(16, false), self.root);
            let fork = (index ^ r.index).ilog2() as usize;
            r.path[fork] = last.branch(fork, true);
            assert_eq!(r.root(16, false), root);
        }
        Head {
            revision: self.revision + 1,
            prior: self.pin(),
            count: 16,
            root,
            last,
            waiting,
        }
    }

    pub fn append(&self, audience: Hash) -> Head {
        assert_eq!(self.count, 16);
        assert_eq!(self.last.root(16, true), self.root);
        let last = Receipt {
            index: 16,
            audience,
            path: vec![self.last.branch(4, true)],
        };
        let root = last.root(17, true);
        let mut waiting = self.waiting.clone();
        for r in &mut waiting {
            assert_eq!(r.root(16, false), self.root);
            r.path.push(last.branch(0, true));
            assert_eq!(r.root(17, false), root);
        }
        Head {
            revision: self.revision + 1,
            prior: self.pin(),
            count: 17,
            root,
            last,
            waiting,
        }
    }
}

// Only issuance has the initial leaves. Subscribers hold one receipt at
// count 8. The service at count 16 retains only the two pending openings.
pub fn issue() -> (Hash, Vec<Receipt>, Head, Hash) {
    let mut random = File::open("/dev/urandom").unwrap();
    let mut fresh = || {
        let mut a = [0; 32];
        random.read_exact(&mut a).unwrap();
        a
    };
    let mut rs: Vec<_> = (0..16)
        .map(|index| Receipt {
            index,
            audience: fresh(),
            path: vec![],
        })
        .collect();
    let mut layer: Vec<_> = rs
        .iter()
        .map(|r| leaf(r.index, r.audience, !matches!(r.index, 1 | 15)))
        .collect();
    for level in 0..4 {
        for r in &mut rs {
            r.path.push(layer[(usize::from(r.index) >> level) ^ 1]);
        }
        layer = layer
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[left, right]| node(level, left, right))
            .collect();
    }
    let old = bag(8, &[rs[0].branch(3, true)]);
    let owed = OWED
        .iter()
        .map(|&i| {
            let mut r = rs[i as usize].clone();
            r.path.truncate(3);
            assert_eq!(r.root(8, true), old);
            r
        })
        .collect();
    let head = Head {
        revision: 16,
        prior: [0; 32],
        count: 16,
        root: bag(16, &layer),
        last: rs[15].clone(),
        waiting: vec![rs[1].clone(), rs[15].clone()],
    };
    (old, owed, head, fresh())
}

#[cfg(test)]
mod tests {
    use super::*;
    // Both archived Python public-agent revision 18 fixtures, distinct last
    // replies. Check their pending predecessors as well as completed leaves.
    #[test]
    fn prior_public_agent_openings() {
        let root = unhex("93f64444689d4eb5d6d50b88248ceb0a27431e4667f64b7ef3364cca1bc64e25");
        for (i, audience, path, prior) in [
            (
                1,
                "2f73d107fc2647a9dfd181b3d333b55698367b07fa72c34a8ea83da93a479700",
                [
                    "d96e96a5aafd3d3792f3a35cb7805481b460761bcc5292c9ecc0a988ea4efabc",
                    "f3bee0f1760e908731531f9ae1e3be212f2a51fe1f01bfdfbdebf931e8696ee4",
                    "129f25ff5c8b019330e558c035b7e3b87755dbf05199c60f66232995d0265a17",
                    "1ed3ad9a2b60e74185c18b901eb17135c30e5d29cb3c485f764f1923d08a23ac",
                ],
                "ed02b4715ee13469e088391462dcd15d8dbfdeb2df6a35e260e4d0009e5079c1",
            ),
            (
                15,
                "6e98539b1a7abf23a8889522eea292b1d286cb41b4c30c114d10d783c7a72dc1",
                [
                    "e852ffb62a6aa26d53e06da4dc6f07b00af90428a66787662f0b4b80ff891f81",
                    "42668d2e64a9c5fb4b2411bb828bbafa69eb1ec3ae1a714a7f0a43e7d833eb87",
                    "8d7eebd6ab58ade9d7af849d42aeab99b8568aa698064ae52a165df7a0f64bed",
                    "66fea3a33f005e724b70a788d64907e643797acdf36dc572920c2c1f5c910de5",
                ],
                "5e67b1eff0117b6979ae4a953a681405fa1b6b0d6bea1ab3bb9df6ac81bf299a",
            ),
        ] {
            let r = Receipt {
                index: i,
                audience: unhex(audience),
                path: path.map(unhex).to_vec(),
            };
            assert_eq!(r.root(16, true), root);
            assert_eq!(r.root(16, false), unhex(prior));
        }
    }
}
