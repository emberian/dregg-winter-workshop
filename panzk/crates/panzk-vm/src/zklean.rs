//! Flat table (`ZLWIT` v1), public statement (`ZLPUB` v1), and floor interface (`ZLFACE` v1)
//! parsers and SHA-256 artifact pins for ZkLean certificates proved on universal
//! `zklean_semvm.sembook` ([`crate::zolean`], [`crate::floor_checker`]).

/// `ZLWIT` v1: the flat tables of `fun n => @Eq.refl.{1} Nat n` proving
/// `∀ n : Nat, @Eq.{1} Nat (Nat.rec.{1} (fun _ => Nat) n (fun _ ih => Nat.succ ih) Nat.zero) n`.
pub const DEFAULT_WIT: &str = include_str!("../../panzk-zkvm/artifacts/zklean_default.zlwit");
pub const DEFAULT_WIT_SHA256: &str = "d95e47510090a07eda2a7384c3fb33c3b1e2774d83a07e8f093ba1b3472f9930";

/// `ZLFACE` v1: the public prefix of every statement over the bushel upgrade floor of
/// `PanZk.ZkLean.UpgradeFloor` (its interface: the reference transition, `Refines`, `Live`,
/// `Code` and its interpreter `evalStep`), and the id of the statement former `FloorStatement`.
pub const FLOOR_FACE: &str = include_str!("../../panzk-zkvm/artifacts/zklean_floor.zlface");
pub const FLOOR_FACE_SHA256: &str = "f390f0ea06a54f33a3e3ad183331b4ce1ee56ebf8e125e2b4f650ab83e140d59";

/// `ZLPUB` v1: the public words of the upgrade statement `FloorStatement newCode`, checked by
/// Lean's `statementOk` when emitted.
pub const UPGRADE_PUB: &str = include_str!("../../panzk-zkvm/artifacts/zklean_upgrade.zlpub");
pub const UPGRADE_PUB_SHA256: &str = "abb81eb14a1838b3651f6c90e4d1841eec36c5bcd8568cfddc3dfe764be38bfb";

/// `ZLPUB` v1: the public words of `FloorStatement floorCode`, the floor's own behaviour as code.
pub const FLOORREF_PUB: &str = include_str!("../../panzk-zkvm/artifacts/zklean_upgrade_floorref.zlpub");
pub const FLOORREF_PUB_SHA256: &str = "78714bb09cd9081e0bb43d472aa67a2e8e1ea44a5bc14c79eb6b5538371a80f3";

/// Tuple widths of the level, expression, and fact tables.
const TW: [usize; 3] = [4, 10, 17];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkLeanError {
    /// A `ZLWIT` / `ZLPUB` text is malformed.
    Parse(String),
    /// An artifact does not match its SHA-256 pin or expected shape.
    Artifact(&'static str),
}

#[cfg(any(feature = "full", test))]
pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

struct Toks<'a> {
    it: core::iter::Peekable<core::str::SplitWhitespace<'a>>,
}

impl<'a> Toks<'a> {
    fn new(s: &'a str) -> Self {
        Toks { it: s.split_whitespace().peekable() }
    }
    fn word(&mut self) -> Result<&'a str, ZkLeanError> {
        self.it.next().ok_or_else(|| ZkLeanError::Parse("unexpected end".into()))
    }
    fn expect(&mut self, w: &str) -> Result<(), ZkLeanError> {
        let got = self.word()?;
        if got == w {
            Ok(())
        } else {
            Err(ZkLeanError::Parse(format!("expected {w}, got {got}")))
        }
    }
    fn num(&mut self) -> Result<u64, ZkLeanError> {
        let w = self.word()?;
        w.parse().map_err(|_| ZkLeanError::Parse(format!("not a number: {w}")))
    }
    fn usize(&mut self) -> Result<usize, ZkLeanError> {
        Ok(self.num()? as usize)
    }
    fn end(&mut self) -> Result<(), ZkLeanError> {
        match self.it.next() {
            None => Ok(()),
            Some(w) => Err(ZkLeanError::Parse(format!("trailing words from {w}"))),
        }
    }
}

/// The flat tables of one certificate (`ZLWIT` v1): each entry with the index of the kind it
/// satisfies (`None` for a public fact row).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeanTables {
    pub pub_io: Vec<u64>,
    pub tables: [Vec<(Option<usize>, Vec<u64>)>; 3],
}

impl ZkLeanTables {
    pub fn parse(s: &str) -> Result<Self, ZkLeanError> {
        let mut t = Toks::new(s);
        t.expect("ZLWIT")?;
        t.expect("1")?;
        t.expect("pubio")?;
        let n = t.usize()?;
        let pub_io = (0..n).map(|_| t.num()).collect::<Result<_, _>>()?;
        let mut tables: [Vec<(Option<usize>, Vec<u64>)>; 3] = Default::default();
        for (i, name) in ["L", "E", "F"].iter().enumerate() {
            t.expect(name)?;
            let rows = t.usize()?;
            for _ in 0..rows {
                let k = match t.word()? {
                    "p" => None,
                    w => Some(w.parse().map_err(|_| ZkLeanError::Parse(format!("bad kind {w}")))?),
                };
                let vals = (0..TW[i]).map(|_| t.num()).collect::<Result<_, _>>()?;
                tables[i].push((k, vals));
            }
        }
        t.end()?;
        Ok(ZkLeanTables { pub_io, tables })
    }
}

/// Parse the public words of a statement (`ZLPUB` v1).
pub fn parse_zlpub(s: &str) -> Result<Vec<u64>, ZkLeanError> {
    let mut t = Toks::new(s);
    t.expect("ZLPUB")?;
    t.expect("1")?;
    t.expect("pubio")?;
    let n = t.usize()?;
    let words = (0..n).map(|_| t.num()).collect::<Result<_, _>>()?;
    t.end()?;
    Ok(words)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_realcrypto::sha256::sha256;

    #[test]
    fn zklean_pinned_tables_and_pub_statements_parse() {
        assert_eq!(hex(&sha256(DEFAULT_WIT.as_bytes())), DEFAULT_WIT_SHA256);
        assert_eq!(hex(&sha256(FLOOR_FACE.as_bytes())), FLOOR_FACE_SHA256);
        assert_eq!(hex(&sha256(UPGRADE_PUB.as_bytes())), UPGRADE_PUB_SHA256);
        assert_eq!(hex(&sha256(FLOORREF_PUB.as_bytes())), FLOORREF_PUB_SHA256);

        let tab = ZkLeanTables::parse(DEFAULT_WIT).expect("default zlwit");
        assert!(!tab.pub_io.is_empty());
        assert!(!tab.tables[0].is_empty() && !tab.tables[1].is_empty() && !tab.tables[2].is_empty());

        let up = parse_zlpub(UPGRADE_PUB).expect("upgrade zlpub");
        let fr = parse_zlpub(FLOORREF_PUB).expect("floorref zlpub");
        assert_ne!(up, fr);
        assert!(parse_zlpub(&format!("{UPGRADE_PUB} 99")).is_err());
    }

    #[test]
    fn zlwit_with_trailing_words_is_refused() {
        for extra in ["0", "p 1 2 3 4", "L 0", "ZLWIT 1"] {
            assert!(matches!(ZkLeanTables::parse(&format!("{DEFAULT_WIT} {extra}")), Err(ZkLeanError::Parse(_))));
        }
        assert_eq!(ZkLeanTables::parse(&format!("{DEFAULT_WIT}\n \n")), ZkLeanTables::parse(DEFAULT_WIT));
    }
}
