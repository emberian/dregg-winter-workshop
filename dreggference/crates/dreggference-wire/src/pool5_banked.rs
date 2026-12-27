// SPDX-License-Identifier: AGPL-3.0-or-later
//! Banked forms of the Solana pool's flat circuits: the keys a Solana pool registers for its
//! spend, Fill, PayWord and association statements.
//!
//! Lean `PanZk.Pool.PoolBanked` emits each as `SLBC` v2 (`BankedForm.bankedOf` of the flat
//! circuit): every row of the flat circuit except the 300 chi rows of each one-block
//! `Keccak-p[1600, 12]` call, plus one chunked `UniformRowBlock` bank holding those calls, which the
//! Solana verifier lowers to `SLIR`. `PoolBanked.*_sat` proves that a trace satisfying the banked
//! circuit, renamed, satisfies the flat circuit for the same statement, so the banked key accepts
//! the statements the flat key accepts.
//!
//! The prover still builds the flat trace (the circuit modules' synthesizers) and moves it with
//! the Lean-emitted bank map ([`BankMap`], Lean `bankMapBytes`): word `m` of call `k` goes to
//! word `m` of bank slot `k`, every other word moves down past the calls before it. Host proofs
//! keep the flat keys.

use crate::pool5::ConsolidateWidth;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::ProvedSlab;
use zeroize::Zeroizing;

/// Words of one one-block call: 13 states of 25 limbs.
const CALL_WORDS: usize = 325;

/// A flat circuit the Solana pool registers in banked form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BankedCircuit {
    /// `Pool5Spend.pool5SpendCircuit d` (`2-in / 3-out`), depths 2 and 12.
    Spend,
    /// `CoReceiptFill.coReceiptFillCircuit d`, depths 2 and 12.
    Fill,
    /// `Pool5PayWord.pool5PayWordSettleCircuit d 16`, depths 2 and 12.
    PayWord,
    /// `Pool5JoinSplitAndPoi.pool5AssociationProofFlat d`, depths 2 and 6.
    Association,
}

struct Artifact {
    slbc_gz: &'static [u8],
    bmap: &'static [u8],
    raw_len: usize,
}

macro_rules! artifact {
    ($stem:literal, $raw:expr) => {
        Artifact {
            slbc_gz: include_bytes!(concat!("../artifacts/", $stem, ".slbc.gz")),
            bmap: include_bytes!(concat!("../artifacts/", $stem, ".bmap")),
            raw_len: $raw,
        }
    };
}

impl BankedCircuit {
    const ALL: [Self; 4] = [Self::Spend, Self::Fill, Self::PayWord, Self::Association];

    /// The depths with an emitted banked form, test depth first.
    pub const fn depths(self) -> [usize; 2] {
        match self {
            Self::Association => [2, 6],
            _ => [2, 12],
        }
    }

    fn slot(self, depth: usize) -> Option<usize> {
        let [lo, hi] = self.depths();
        let i = Self::ALL.iter().position(|c| *c == self)?;
        match depth {
            d if d == lo => Some(2 * i),
            d if d == hi => Some(2 * i + 1),
            _ => None,
        }
    }

    fn artifact(self, depth: usize) -> Option<Artifact> {
        Some(match (self, depth) {
            (Self::Spend, 2) => artifact!("pool5_spend_banked_d2", 600_000),
            (Self::Spend, 12) => artifact!("pool5_spend_banked_d12", 1_200_000),
            (Self::Fill, 2) => artifact!("coreceipt_fill_banked_d2", 600_000),
            (Self::Fill, 12) => artifact!("coreceipt_fill_banked_d12", 900_000),
            (Self::PayWord, 2) => artifact!("pool5_payword_banked_d2_s16", 900_000),
            (Self::PayWord, 12) => artifact!("pool5_payword_banked_d12_s16", 1_200_000),
            (Self::Association, 2) => artifact!("pool5_association_banked_d2", 400_000),
            (Self::Association, 6) => artifact!("pool5_association_banked_d6", 600_000),
            _ => return None,
        })
    }
}

/// How a flat trace moves into its banked circuit (Lean `bankMapBytes`): `"BMAP"`, version `1`,
/// the flat word count, the first bank word, the slot stride, the call count and each call's
/// first flat word, all `u32` LE.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BankMap {
    pub flat_words: usize,
    pub body_words: usize,
    pub stride: usize,
    pub bases: Vec<usize>,
}

impl BankMap {
    /// Parse a bank map; `None` unless its calls are ascending, disjoint and inside the flat trace
    /// and the bank's slots hold a call each.
    pub fn parse(bytes: &[u8]) -> Option<Self> {
        let word = |i: usize| -> Option<usize> {
            Some(u32::from_le_bytes(bytes.get(4 * i..4 * i + 4)?.try_into().ok()?) as usize)
        };
        if bytes.get(..4)? != b"BMAP" || word(1)? != 1 {
            return None;
        }
        let (flat_words, body_words, stride, calls) = (word(2)?, word(3)?, word(4)?, word(5)?);
        if bytes.len() != 4 * (6 + calls) || stride < CALL_WORDS {
            return None;
        }
        let bases: Vec<usize> = (0..calls).map(|k| word(6 + k)).collect::<Option<_>>()?;
        let mut end = 0;
        for &b in &bases {
            if b < end {
                return None;
            }
            end = b + CALL_WORDS;
        }
        if end > flat_words || flat_words - CALL_WORDS * calls != body_words {
            return None;
        }
        Some(Self { flat_words, body_words, stride, bases })
    }

    /// Words of the banked trace.
    pub fn banked_words(&self) -> usize {
        self.body_words + self.bases.len() * self.stride
    }

    /// The banked word of flat word `i` (Lean `BankLayout.pos`).
    pub fn pos(&self, i: usize) -> usize {
        let mut before = 0;
        for (k, &b) in self.bases.iter().enumerate() {
            if i < b {
                break;
            }
            if i < b + CALL_WORDS {
                return self.body_words + k * self.stride + (i - b);
            }
            before += 1;
        }
        i - CALL_WORDS * before
    }

    /// Move a flat trace into the banked one; the words a slot has past its call stay zero.
    pub fn bank(&self, flat: &[u64]) -> Option<Zeroizing<Vec<u64>>> {
        if flat.len() != self.flat_words {
            return None;
        }
        let mut out = Zeroizing::new(vec![0u64; self.banked_words()]);
        let (mut from, mut to) = (0, 0);
        for (k, &b) in self.bases.iter().enumerate() {
            out[to..to + (b - from)].copy_from_slice(&flat[from..b]);
            to += b - from;
            let slot = self.body_words + k * self.stride;
            out[slot..slot + CALL_WORDS].copy_from_slice(&flat[b..b + CALL_WORDS]);
            from = b + CALL_WORDS;
        }
        out[to..self.body_words].copy_from_slice(&flat[from..]);
        Some(out)
    }
}

struct Loaded {
    key: (Vec<u8>, [u8; 32]),
    map: BankMap,
}

static LOADED: [std::sync::OnceLock<Loaded>; 8] = [const { std::sync::OnceLock::new() }; 8];

struct OffchainBanked {
    slbc: Vec<u8>,
    map: BankMap,
}

/// Off-chain only. Never offer the recursive key to a frozen L1 program.
pub fn wide_spend_artifacts() -> (&'static [u8], &'static BankMap) {
    static WIDE: std::sync::OnceLock<OffchainBanked> = std::sync::OnceLock::new();
    let wide = WIDE.get_or_init(|| {
        let art = artifact!("pool5_spend_banked_d20", 2_000_000);
        let slbc = crate::pool5_joinsplit::inflate_gz(art.slbc_gz, art.raw_len);
        let map = BankMap::parse(art.bmap).expect("Lean-emitted depth-20 spend map");
        assert_eq!(map.flat_words, crate::pool5::pool5_spend_words(crate::pool5::POOL5_QUAD_MAX_DEPTH));
        assert_eq!(map.banked_words(), u32::from_le_bytes(slbc[8..12].try_into().unwrap()) as usize);
        OffchainBanked { slbc, map }
    });
    (&wide.slbc, &wide.map)
}

static CONSOLIDATE_LOADED: [std::sync::OnceLock<OffchainBanked>; 6] =
    [const { std::sync::OnceLock::new() }; 6];

fn loaded_consolidate(depth: usize, width: ConsolidateWidth) -> Option<&'static OffchainBanked> {
    use ConsolidateWidth::*;
    let (slot, art) = match (depth, width) {
        (2, Eight) => (0, artifact!("pool5_consolidate_banked_d2", 450_000)),
        (12, Eight) => (1, artifact!("pool5_consolidate_banked_d12", 850_000)),
        (2, Two) => (2, artifact!("pool5_consolidate_2in_banked_d2", 450_000)),
        (12, Two) => (3, artifact!("pool5_consolidate_2in_banked_d12", 850_000)),
        (2, Four) => (4, artifact!("pool5_consolidate_4in_banked_d2", 450_000)),
        (12, Four) => (5, artifact!("pool5_consolidate_4in_banked_d12", 850_000)),
        _ => return None,
    };
    Some(CONSOLIDATE_LOADED[slot].get_or_init(|| {
        let slbc = crate::pool5_joinsplit::inflate_gz(art.slbc_gz, art.raw_len);
        let map = BankMap::parse(art.bmap).expect("Lean-emitted consolidate bank map");
        assert_eq!(
            u32::from_le_bytes(slbc[8..12].try_into().unwrap()) as usize,
            map.banked_words(),
            "consolidate bank map and SLBC agree on the banked trace length"
        );
        assert_eq!(map.flat_words, width.trace_words(depth));
        assert_eq!(map.bases.len(), 3 + width.capacity() * (3 + depth));
        OffchainBanked { slbc, map }
    }))
}

/// The matching Lean-emitted banked key and trace permutation for one width.
pub fn consolidate_artifacts(
    depth: usize,
    width: ConsolidateWidth,
) -> Option<(&'static [u8], &'static BankMap)> {
    loaded_consolidate(depth, width).map(|l| (l.slbc.as_slice(), &l.map))
}

/// Raw `SLBC` v2 bytes of Lean `PoolBanked.pool5ConsolidateBanked depth` (`depth` in `{2, 12}`),
/// for host / WASM `dsig-slab` proving and verification.
pub fn pool5_consolidate_banked_slbc(depth: usize) -> Option<&'static [u8]> {
    consolidate_artifacts(depth, ConsolidateWidth::Eight).map(|(slbc, _)| slbc)
}

/// Lean-emitted bank map of `PoolBanked.pool5ConsolidateBanked depth` (`depth` in `{2, 12}`).
pub fn pool5_consolidate_bank_map(depth: usize) -> Option<&'static BankMap> {
    consolidate_artifacts(depth, ConsolidateWidth::Eight).map(|(_, map)| map)
}

fn loaded(circuit: BankedCircuit, depth: usize) -> Option<&'static Loaded> {
    let slot = circuit.slot(depth)?;
    let art = circuit.artifact(depth)?;
    Some(LOADED[slot].get_or_init(|| {
        let mut laps = dsig_field::laps::Laps::start("spend");
        let slbc = crate::pool5_joinsplit::inflate_gz(art.slbc_gz, art.raw_len);
        laps.lap("the circuit inflated");
        let (payload, digest) = dsig_solana_wire::prover::encode_slbc_vk_payload_for_sbf(&slbc)
            .expect("a banked Lean pool circuit lowers to the SLIR verifier");
        assert!(payload.len() <= dsig_solana_wire::keccak::SBF_VK_SINGLE_HASH_LIMIT);
        let map = BankMap::parse(art.bmap).expect("Lean-emitted bank map");
        assert_eq!(
            u32::from_le_bytes(slbc[8..12].try_into().unwrap()) as usize,
            map.banked_words(),
            "bank map and SLBC agree on the banked trace length"
        );
        laps.lap("Solana's key made of the circuit");
        Loaded { key: (payload, digest), map }
    }))
}

/// `(vk_payload, digest)` of the banked `circuit` at `depth`: `[slbc_len u32][SLBC][SLIR]` and the
/// digest `OP_FREEZE_VK` binds for it, which a pool pins. Every banked key is below
/// `SBF_VK_SINGLE_HASH_LIMIT`, so the host transcript binds the same digest.
pub fn banked_vk(circuit: BankedCircuit, depth: usize) -> Option<&'static (Vec<u8>, [u8; 32])> {
    loaded(circuit, depth).map(|l| &l.key)
}

/// [`banked_vk`] as a payload slice and digest.
pub fn banked_sbf_vk(circuit: BankedCircuit, depth: usize) -> Option<(&'static [u8], [u8; 32])> {
    banked_vk(circuit, depth).map(|(p, d)| (p.as_slice(), *d))
}

/// The raw `SLBC` bytes inside the banked key.
pub fn banked_slbc(circuit: BankedCircuit, depth: usize) -> Option<&'static [u8]> {
    let (vk, _) = banked_sbf_vk(circuit, depth)?;
    let len = u32::from_le_bytes(vk.get(0..4)?.try_into().ok()?) as usize;
    vk.get(4..4 + len)
}

/// The bank map of the banked `circuit` at `depth`.
pub fn bank_map(circuit: BankedCircuit, depth: usize) -> Option<&'static BankMap> {
    loaded(circuit, depth).map(|l| &l.map)
}

/// The complete witness of the banked circuit from the flat circuit's trace: banked, then the
/// `SLIR` lowering's auxiliary words.
pub fn banked_witness(
    circuit: BankedCircuit,
    depth: usize,
    flat: &[u64],
) -> Option<Zeroizing<Vec<u64>>> {
    let banked = bank_map(circuit, depth)?.bank(flat)?;
    let slbc = banked_slbc(circuit, depth)?;
    dsig_solana_wire::prover::extend_slbc_witness(slbc, &banked).ok().map(Zeroizing::new)
}

/// Every row of the banked key of `circuit` at `depth` holds on the banked witness of the flat
/// trace `flat`: the Rust trace builder against the Lean-emitted circuit, without proving.
/// Returns the number of rows checked, or `None` when a row fails or the trace does not fit.
pub fn banked_rows_hold(circuit: BankedCircuit, depth: usize, flat: &[u64]) -> Option<usize> {
    let (vk, _) = banked_sbf_vk(circuit, depth)?;
    let rows = dsig_solana_wire::prover::host_rows(&dsig_solana_wire::wprg::VkView::parse(vk)?);
    let w = banked_witness(circuit, depth, flat)?;
    dsig_solana_wire::prover::host_rows_hold(&rows, &w).then_some(rows.len())
}

/// Prove flat traces (one per statement, a batch when more than one) under the banked key for a
/// Solana pool at a tier the Solana verifier takes (`Everyday80`, `Standard128`) and check the
/// proof on the host. `pub_words` index the flat trace's public words,
/// which the bank map leaves in place.
pub fn prove_banked_sbf(
    circuit: BankedCircuit,
    depth: usize,
    flat_traces: &[&[u64]],
    pub_words: &[&[(u16, u64)]],
    tier: SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Option<ProvedSlab> {
    if !matches!(tier, SolanaSecurityTier::Everyday80 | SolanaSecurityTier::Standard128) {
        return None;
    }
    let mut laps = dsig_field::laps::Laps::start("spend");
    let map = bank_map(circuit, depth)?;
    for words in pub_words {
        if words.iter().any(|&(i, _)| map.pos(i as usize) != i as usize) {
            return None;
        }
    }
    let witnesses: Vec<Zeroizing<Vec<u64>>> = flat_traces
        .iter()
        .map(|t| banked_witness(circuit, depth, t))
        .collect::<Option<_>>()?;
    laps.lap("the witness in the key's form");
    let refs: Vec<&[u64]> = witnesses.iter().map(|w| w.as_slice()).collect();
    let (vk, digest) = banked_sbf_vk(circuit, depth)?;
    let proved =
        dsig_solana_wire::prover::prove_solana_slab_batch_for_sbf(vk, &refs, pub_words, tier, entropy);
    laps.lap("the proof for Solana");
    if proved.vk_digest != digest {
        return None;
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk, &proved, tier).ok()?;
    laps.lap("the proof checked where it is made");
    Some(proved)
}

/// Check a Solana proof under the banked key on the host.
pub fn verify_banked_sbf(
    circuit: BankedCircuit,
    depth: usize,
    min_tier: SolanaSecurityTier,
    proved: &ProvedSlab,
) -> bool {
    let Some((vk, digest)) = banked_sbf_vk(circuit, depth) else { return false };
    proved.vk_digest == digest
        && dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk, proved, min_tier).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bank_map_moves_calls_into_slots_and_keeps_the_body_in_order() {
        let map = BankMap { flat_words: 1000, body_words: 350, stride: 336, bases: vec![10, 400] };
        let flat: Vec<u64> = (0..1000).collect();
        let banked = map.bank(&flat).unwrap();
        assert_eq!(banked.len(), 350 + 2 * 336);
        for i in 0..1000 {
            assert_eq!(banked[map.pos(i)], i as u64, "word {i}");
        }
        assert_eq!(map.pos(9), 9);
        assert_eq!(map.pos(335), 10);
        assert_eq!(map.pos(10), 350);
        assert_eq!(map.pos(400), 350 + 336);
        assert_eq!(map.pos(999), 999 - 650);
    }

    #[test]
    fn every_banked_key_lowers_and_its_map_matches_the_circuit() {
        for c in BankedCircuit::ALL {
            for d in c.depths() {
                let (vk, digest) = banked_sbf_vk(c, d).expect("banked key");
                let map = bank_map(c, d).unwrap();
                let pub_end = map.bases.first().copied().unwrap_or(map.flat_words);
                assert!(pub_end >= 18, "{c:?} d={d}: the public words precede every call");
                assert!((0..pub_end).all(|i| map.pos(i) == i));
                let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
                eprintln!("{c:?} d={d}: key {} B, calls {}, words {} -> {}, digest {hex}",
                    vk.len(), map.bases.len(), map.flat_words, map.banked_words());
            }
        }
    }

    #[test]
    fn consolidate_banked_map_matches_slbc() {
        use ConsolidateWidth::*;
        for d in [2, 12] {
            for (width, calls) in [(Two, 33), (Four, 63), (Eight, 123)] {
                let (slbc, map) = consolidate_artifacts(d, width).expect("consolidate key and map");
                if d == 12 {
                    assert_eq!(map.bases.len(), calls);
                    let mut pin = [0; 50];
                    dsig_field::keccak::turboshake256(slbc, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut pin);
                    eprintln!("Pool5 {width:?}: {pin:?}");
                }
                assert_eq!(map.flat_words, width.trace_words(d));
                let pub_end = map.bases.first().copied().unwrap_or(map.flat_words);
                assert!(pub_end >= crate::pool5::POOL5_CONSOLIDATE_PUB_WORDS);
                assert!((0..pub_end).all(|i| map.pos(i) == i));
                assert!(slbc.starts_with(b"SLBC"));
            }
        }
    }
}
