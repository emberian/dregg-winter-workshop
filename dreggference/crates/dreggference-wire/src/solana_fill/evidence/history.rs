//! Descend from one retained execution hash. No archive key or consensus
//! decision here. The first header supplies its own hash-bound height and time.
use super::{array, integer, keccak256_hash, Check, Checkpoint, Item, Word};

pub const TAG: &[u8; 8] = b"DRGXHS01";
pub const SIZE: usize = 149;
pub const MAX_LINKS: u8 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cursor {
    pub spine: Word,
    pub pin: Checkpoint,
    pub height: u64,
    before: u64,
    links: u8,
}

// Read the Osaka fields without allocating a vector per header on the SBF heap.
fn fields(item: Item) -> Check<(Word, u64, u64)> {
    if !item.list || item.raw.len() > 4096 {
        return Err("bad archive header");
    }
    let mut b = item.body;
    let parent = array(Item::take(&mut b)?.bytes()?)?;
    let mut height = 0;
    let mut time = 0;
    for i in 1..21 {
        let field = Item::take(&mut b)?.bytes()?;
        match i {
            8 => height = integer(field)?,
            11 => time = integer(field)?,
            _ => {}
        }
    }
    if !b.is_empty() {
        return Err("wrong Osaka header arity");
    }
    Ok((parent, height, time))
}

/// Extract the execution header shared by positive and absence evidence.
/// The bytes remain untrusted until checked against an authenticated hash.
pub fn execution_header(proof: &[u8]) -> Check<&[u8]> {
    let bundle = super::bundle(proof)?;
    if !bundle.list {
        return Err("expected historical evidence");
    }
    let mut b = bundle.body;
    Item::take(&mut b)?;
    Item::take(&mut b)?;
    Item::take(&mut b)?.bytes()
}

impl Cursor {
    pub fn new(spine: Word, pin: Checkpoint) -> Self {
        Self {
            spine,
            pin,
            height: 0,
            before: 0,
            links: 0,
        }
    }

    pub fn encode(&self) -> [u8; SIZE] {
        let mut out = [0; SIZE];
        out[..8].copy_from_slice(TAG);
        out[8..40].copy_from_slice(&self.spine);
        out[40..72].copy_from_slice(&self.pin.block_hash);
        out[72..80].copy_from_slice(&self.pin.chain_id.to_be_bytes());
        out[80..100].copy_from_slice(&self.pin.vault);
        out[100..132].copy_from_slice(&self.pin.code_hash);
        out[132..140].copy_from_slice(&self.height.to_be_bytes());
        out[140..148].copy_from_slice(&self.before.to_be_bytes());
        out[148] = self.links;
        out
    }

    /// Only meaningful for an account owned by the configured adapter.
    pub fn decode(b: &[u8]) -> Option<Self> {
        if b.len() != SIZE || &b[..8] != TAG || !(1..=MAX_LINKS).contains(&b[148]) {
            return None;
        }
        Some(Self {
            spine: b[8..40].try_into().ok()?,
            pin: Checkpoint::decode(&b[40..132])?,
            height: u64::from_be_bytes(b[132..140].try_into().ok()?),
            before: u64::from_be_bytes(b[140..148].try_into().ok()?),
            links: b[148],
        })
    }

    fn check_order(&self, height: u64, time: u64) -> Check<()> {
        if self.links != 0 && (height != self.height || time >= self.before) {
            return Err("unordered history");
        }
        Ok(())
    }

    /// Exactly one archive response. A reader which stores the tip
    /// timestamp separately may check that redundant binding too.
    pub fn advance_at(self, header: &[u8], height: u64, timestamp: Option<u64>) -> Check<Self> {
        let next = self.advance(header)?;
        if next.links != self.links + 1
            || next.height.checked_add(1) != Some(height)
            || timestamp.is_some_and(|t| t != next.before)
        {
            return Err("unexpected archive position");
        }
        Ok(next)
    }

    /// One or more concatenated, canonical RLP lists, newest first.
    pub fn advance(mut self, mut page: &[u8]) -> Check<Self> {
        if page.is_empty() {
            return Err("empty history");
        }
        while !page.is_empty() {
            if self.links >= MAX_LINKS {
                return Err("ancestry budget");
            }
            let h = Item::take(&mut page)?;
            if h.raw.len() > 4096 || keccak256_hash(h.raw) != self.pin.block_hash {
                return Err("header mismatch");
            }
            let (parent, height, stamp) = fields(h)?;
            self.check_order(height, stamp)?;
            self.pin.block_hash = parent;
            self.height = height.checked_sub(1).ok_or("before genesis")?;
            self.before = stamp;
            self.links += 1;
        }
        Ok(self)
    }

    /// Both fill and absence put the queried execution header in field 2.
    /// The normal evidence verifier still checks the complete statement.
    pub fn check_target(&self, proof: &[u8]) -> Check<()> {
        if self.links == 0 {
            return Err("expected historical evidence");
        }
        let raw = execution_header(proof)?;
        if raw.len() > 4096 || keccak256_hash(raw) != self.pin.block_hash {
            return Err("wrong historical block");
        }
        let (_, height, time) = fields(Item::parse(raw)?)?;
        self.check_order(height, time)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;
    const PROOF: &[u8] = include_bytes!("../../../tests/fixtures/solana-fill-evidence/v4-fill.bin");

    #[test]
    fn historical_edges_and_repeated_reads() {
        let pin = Checkpoint::decode(include_bytes!(
            "../../../tests/fixtures/solana-fill-evidence/v4-pin.bin"
        ))
        .unwrap();
        let path = super::super::bundle(PROOF).unwrap().items(11).unwrap();
        let publication = path[2].bytes().unwrap();
        let fill = path[5].bytes().unwrap();
        let (_, n, t) = fields(Item::parse(publication).unwrap()).unwrap();
        let tip = Cursor::new([9; 32], pin);
        assert!(tip.advance_at(publication, n + 1, None).is_err());
        assert!(tip.advance_at(publication, n, Some(t - 1)).is_err());
        assert!(tip
            .advance_at(&[publication, fill].concat(), n, None)
            .is_err());
        let prev = tip.advance_at(publication, n, Some(t)).unwrap();
        assert_eq!(Cursor::decode(&prev.encode()), Some(prev));
        assert!(prev.advance(publication).is_err());
        assert_eq!(prev.advance(fill).unwrap().height, n - 2);
        assert_eq!(
            Cursor {
                links: MAX_LINKS,
                ..prev
            }
            .advance(fill),
            Err("ancestry budget")
        );
        let at = Cursor {
            height: n,
            before: t + 1,
            links: 1,
            ..tip
        };
        for _ in 0..2 {
            at.check_target(PROOF).unwrap();
        }
        assert_eq!(
            Cursor { before: t, ..at }.check_target(PROOF),
            Err("unordered history")
        );
        assert_eq!(
            Cursor {
                height: n + 1,
                ..at
            }
            .check_target(PROOF),
            Err("unordered history")
        );
        assert_eq!(prev.check_target(PROOF), Err("wrong historical block"));
        assert!(tip.advance(&[]).is_err());
        assert!(tip.advance(&publication[..publication.len() - 1]).is_err());
    }

    fn rlp_prefix(out: &mut Vec<u8>, short: u8, len: usize) {
        if len <= 55 {
            out.push(short + len as u8);
        } else {
            let be = len.to_be_bytes();
            let skip = be.iter().take_while(|&&b| b == 0).count();
            out.push(short + 55 + (be.len() - skip) as u8);
            out.extend_from_slice(&be[skip..]);
        }
    }

    fn rlp_list(fields: &[Vec<u8>]) -> Vec<u8> {
        let mut body = Vec::new();
        for f in fields {
            if !(f.len() == 1 && f[0] < 0x80) {
                rlp_prefix(&mut body, 0x80, f.len());
            }
            body.extend_from_slice(f);
        }
        let mut out = Vec::new();
        rlp_prefix(&mut out, 0xc0, body.len());
        out.extend(body);
        out
    }

    fn rlp_number(n: u64) -> Vec<u8> {
        let be = n.to_be_bytes();
        be[be.iter().take_while(|&&b| b == 0).count()..].to_vec()
    }

    /// Sixty-four synthetic descendants of the Osaka V5 receipt's header,
    /// newest first, walked one page at a time and resumed from the encoded
    /// cursor after every step.
    #[test]
    fn sixty_four_descendants_resume_after_every_step() {
        const V5: &[u8] = include_bytes!("../../../tests/fixtures/solana-fill-evidence/v5-fill.bin");
        let pin = include_bytes!("../../../tests/fixtures/solana-fill-evidence/v5-pin.bin");
        let query = execution_header(V5).unwrap();
        assert_eq!(&pin[..32], &keccak256_hash(query)[..]);

        let mut fields = Vec::new();
        let mut body = Item::parse(query).unwrap().body;
        while !body.is_empty() {
            fields.push(Item::take(&mut body).unwrap().bytes().unwrap().to_vec());
        }
        assert_eq!(fields.len(), 21);
        assert_eq!(rlp_list(&fields), query);

        let mut digest = keccak256_hash(query);
        let mut chain = Vec::new();
        for _ in 0..64 {
            fields[0] = digest.to_vec();
            fields[8] = rlp_number(integer(&fields[8]).unwrap() + 1);
            fields[11] = rlp_number(integer(&fields[11]).unwrap() + 12);
            let h = rlp_list(&fields);
            digest = keccak256_hash(&h);
            chain.insert(0, h);
        }
        let mut tip_pin = pin.to_vec();
        tip_pin[..32].copy_from_slice(&digest);
        let start = Cursor::new([9; 32], Checkpoint::decode(&tip_pin).unwrap());
        let all = chain.concat();

        let finish = start.advance(&all).unwrap();
        finish.check_target(V5).unwrap();
        assert_eq!(super::super::verify(&finish.pin, V5).unwrap().index, 5);
        assert_eq!(finish.advance(&all), Err("ancestry budget"));

        let mut c = start;
        let mut used = 0;
        for (i, h) in chain.iter().enumerate() {
            used += h.len();
            c = c.advance(h).unwrap();
            let bytes = c.encode();
            assert_eq!(&bytes[72..132], &pin[32..]);
            let resumed = Cursor::decode(&bytes).unwrap();
            assert_eq!(resumed, c);
            let end = if used == all.len() {
                resumed
            } else {
                resumed.advance(&all[used..]).unwrap()
            };
            assert_eq!(end, finish);
            assert_eq!(c.check_target(V5).is_ok(), i == 63);
        }
        assert_eq!(c, finish);
        for range in [132..140, 140..148, 40..72] {
            let mut changed = c.encode();
            changed[range].fill(0);
            assert!(Cursor::decode(&changed).unwrap().check_target(V5).is_err());
        }
    }
}
