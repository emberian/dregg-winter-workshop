// SPDX-License-Identifier: AGPL-3.0-or-later
//! A proof network uses Lean's custody program. Stake, call exits and proof verification
//! have independent programs. A legacy network must name the program that runs its ledger.

use std::borrow::Cow;
use std::path::{Path, PathBuf};

use dsig_solana_wire::{bridge_vault as v, crossing as x, note_out, wire as w};

use crate::config::NetworkManifest;
#[cfg(test)]
use crate::config::L1ExecutionKind;

/// `scripts/emit-all solift/vault-node`.
pub static LEAN: &[u8] = include_bytes!("../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so");
static OPCODES: &str = include_str!("../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.opcodes");

pub const STAKE_SO_ENV: &str = "SOLANA_SQUARED_STAKE_SO";
pub const TRAMPOLINE_SO_ENV: &str = "SOLANA_SQUARED_TRAMPOLINE_SO";
pub const CROSSING_SO_ENV: &str = "SOLANA_SQUARED_CROSSING_SO";
pub const DECIDER_SO_ENV: &str = "SOLANA_SQUARED_DECIDER_SO";
pub const LAST_PROOF_SO_ENV: &str = "SOLANA_SQUARED_LAST_PROOF_SO";
pub const ESCAPE_SO_ENV: &str = "SOLANA_SQUARED_ESCAPE_SO";
pub const VAULT_OPS: [u8; 7] = v::VAULT_NODE_OPCODES;
pub const STAKE_OPS: [u8; 4] = v::STAKE_OPCODES;
/// The instructions of the program that has the accounts of other programs while they are in a proof vault's ledger (`crossing.so`): the vault has none for them.
pub const CROSSING_OPS: [u8; 11] = x::BESIDE;

/// What the users of a proof network whose programs' accounts cross send to its crossing program, by what it is for.
pub fn crossing_asks(m: &NetworkManifest) -> Vec<(&'static str, Vec<u8>)> {
    if !crosses(m) || m.proof_programs().is_none() {
        return vec![];
    }
    vec![
        ("accounts of programs that cross", vec![x::MOVER, x::OPEN, x::TAKE, x::SEAL, x::SEND, x::LAND, x::FILL, x::BACK, x::ESCAPE, x::ESCAPE_BELOW, x::RECLAIM]),
        ("token accounts that cross", vec![x::SEND_TOKEN, x::FETCH_TOKEN]),
    ]
}

/// What of it the crossing program has not.
pub fn crossing_lacks(m: &NetworkManifest) -> Vec<(&'static str, Vec<u8>)> {
    let mut l = crossing_asks(m);
    l.iter_mut().for_each(|(_, ops)| ops.retain(|o| !CROSSING_OPS.contains(o)));
    l.retain(|(_, ops)| !ops.is_empty());
    l
}

fn artifact(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts").join(file)
}

pub fn default_trampoline_path() -> PathBuf {
    artifact("trampoline.so")
}

fn load(named: Option<&Path>, var: &str, default: PathBuf) -> Result<Option<Vec<u8>>, String> {
    let explicit = named.map(PathBuf::from).or_else(|| std::env::var_os(var).filter(|s| !s.is_empty()).map(PathBuf::from));
    if explicit.is_none() && !default.try_exists().map_err(|e| format!("{}: {e}", default.display()))? {
        return Ok(None);
    }
    let path = explicit.unwrap_or(default);
    std::fs::read(&path).map(Some).map_err(|e| format!("{}: {e}", path.display()))
}

pub fn trampoline_of(named: Option<&Path>) -> Result<Option<Vec<u8>>, String> {
    load(named, TRAMPOLINE_SO_ENV, default_trampoline_path())
}

pub fn stake_of(named: Option<&Path>) -> Result<Option<Vec<u8>>, String> {
    load(named, STAKE_SO_ENV, artifact("stake.so"))
}

/// The program of `scripts/emit-all solift/crossing`, which a proof network needs when programs of Solana have accounts in its ledger.
pub fn crossing_of(named: Option<&Path>) -> Result<Option<Vec<u8>>, String> {
    load(named, CROSSING_SO_ENV, artifact("crossing.so"))
}

/// Whether accounts of Solana's programs cross into the ledger of this network.
pub fn crosses(m: &NetworkManifest) -> bool {
    !m.programs.is_empty()
}

/// The address of the crossing program of a proof network whose programs' accounts cross, and `None` where none do. A network that has such
/// programs and names no crossing program is refused: its vault has seven instructions and none of them moves an account.
pub fn crossing_id(m: &NetworkManifest) -> Result<Option<[u8; 32]>, String> {
    // A vault that checks proofs itself includes the crossing instructions.
    let Some(p) = m.proof_programs().filter(|_| crosses(m)) else { return Ok(None) };
    p.crossing.map(Some).ok_or_else(|| NO_CROSSING.to_string())
}

const NO_CROSSING: &str = "the ledger of this proof network runs programs of Solana, whose accounts cross, and the network names no crossing program: set custody.crossing (keygen does, from $SOLANA_SQUARED_CROSSING_PROGRAM_ID or crossing.key) and emit solift/crossing";

/// The program that writes the receipts of the way out of a frozen vault, where it is not the one that writes those of a batch. It has the marks that
/// [`check_network_verifier`] refuses as little as that one.
pub fn escape_of(named: Option<&Path>) -> Result<Option<Vec<u8>>, String> {
    let so = load(named, ESCAPE_SO_ENV, artifact("escape_item.so"))?;
    so.as_deref().map(check_network_verifier).transpose()?;
    Ok(so)
}

/// A program beside a proof vault: its file, the key that `keygen` makes for its address, the variable that names another file, and its address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Beside {
    pub so: &'static str,
    pub key: &'static str,
    pub var: &'static str,
    pub id: [u8; 32],
}

/// The programs that a network has on L1 beside its proof vault, and none where its vault checks proofs itself.
pub fn beside(m: &NetworkManifest) -> Result<Vec<Beside>, String> {
    let Some(p) = m.proof_programs() else { return Ok(vec![]) };
    let trampoline = m.trampoline_program_id()?.ok_or("a proof vault without the program of its calls out")?;
    let verifier = if m.execution.custody_span() { "last_proof_span.so" } else { "last_proof.so" };
    let mut all = vec![
        Beside { so: "stake.so", key: "stake.key", var: STAKE_SO_ENV, id: p.stake },
        Beside { so: "trampoline.so", key: "trampoline.key", var: TRAMPOLINE_SO_ENV, id: trampoline },
        Beside { so: verifier, key: "decider.key", var: LAST_PROOF_SO_ENV, id: p.decider },
    ];
    all.extend(p.escape_verifier.map(|id| Beside { so: "escape_item.so", key: "escape.key", var: ESCAPE_SO_ENV, id }));
    all.extend(crossing_id(m)?.map(|id| Beside { so: "crossing.so", key: "crossing.key", var: CROSSING_SO_ENV, id }));
    Ok(all)
}

/// The program that checks the proofs of private notes on L1, where the network has a use for it: its vault is shown each spend, or takes `escape_item.so`'s receipts once it is frozen, and that program writes one for a private note
/// only on this one's word. It is asked for at the address in the notes' key, so where nothing is there no private note leaves.
pub fn notes_verifier(m: &NetworkManifest) -> Result<Option<[u8; 32]>, String> {
    let needed = m.custody.as_ref().map_or(true, |c| c.escape_verifier.is_some());
    let pool = m.genesis_pool.as_ref().filter(|p| needed && (p.shown_to_l1 || m.custody.is_some()));
    pool.map(|p| crate::config::decode_hex_exact("exit_verifier_hex", &p.exit_verifier_hex)).transpose()
}

impl Beside {
    /// Its file without the ending.
    pub fn name(&self) -> &'static str {
        self.so.trim_end_matches(".so")
    }

    /// The program itself: what its variable names, or the emitted one.
    pub fn load(&self) -> Result<Vec<u8>, String> {
        let bytes = match self.so {
            "stake.so" => stake_of(None),
            "trampoline.so" => trampoline_of(None),
            "last_proof.so" | "last_proof_span.so" => last_proof_file(None, self.so),
            "escape_item.so" => escape_of(None),
            "crossing.so" => crossing_of(None),
            _ => return Err(format!("unknown vault companion {}", self.so)),
        };
        bytes?.ok_or_else(|| format!("no {}: ${} names it, or scripts/emit-all writes it", self.so, self.var))
    }
}

/// Load the four-crank verifier emitted by `scripts/emit-all solift/decider` (test fixtures only;
/// [`check_network_verifier`] unconditionally refuses this binary for any live network vault).
#[doc(hidden)]
pub fn decider_of(named: Option<&Path>) -> Result<Option<Vec<u8>>, String> {
    load(named, DECIDER_SO_ENV, artifact("decider.so"))
}

/// Refuse the circuits that are for tests: whoever has their rows can compute a private witness for any 256-byte frame, so a
/// receipt under one of them says nothing, neither of a batch nor of a way out. They are the two four-row circuits of `decider.so`
/// (`recursive::four_row_demo_key_id`, Lean's `frameFixtureCircuit`) and the circuits of `wired_decider.so` that
/// `solift/wired-rows` writes.
pub fn check_circuit_id(id: &[u8; 32]) -> Result<(), String> {
    use sha2::{Digest as _, Sha256};
    let sha = |b: &[u8]| -> [u8; 32] { Sha256::digest(b).into() };
    if *id == [0; 32] {
        return Err("circuit key id cannot be zero".into());
    }
    if *id == panzk_zkvm::solana_squared::step::span::recursive::four_row_demo_key_id()
        || *id == dsig_solana_wire::ssqbdec1::frame_fixture_key_id(sha)
    {
        return Err(
            "four-row SSQBDEC1 (gateVars = 2) demo circuit key cannot authorize a custody vault (F1)"
                .into(),
        );
    }
    if dsig_solana_wire::ssqbdec2::is_fixture_key(id) {
        return Err("a test circuit of wired_decider.so (solift/wired-rows) cannot authorize a custody vault: anybody can prove any statement under it".into());
    }
    Ok(())
}

/// Refuse the verifiers that no circuit of a network is written for. `decider.so` checks a four-row relation over the public
/// frame. `wired_decider.so` checks any circuit of its form, and the only ones there are, are for tests ([`check_circuit_id`]).
/// Neither receipt says that a ledger did anything. A program is told by its bytes, and one built again by the word that
/// its circuits' names start with. ProgramData can have trailing space after the ELF.
pub(crate) fn check_network_verifier(so: &[u8]) -> Result<(), String> {
    let decider = include_bytes!("../../../../dsig-v2/crates/crossing-counter-sbf/artifacts/decider.so");
    if so.starts_with(decider) || dsig_solana_wire::ssqbdec1::elf_has_four_row_domain(so) {
        return Err("the four-row SSQBDEC1 program cannot authorize a network vault by itself".into());
    }
    if dsig_solana_wire::ssqbdec2::elf_has_wired_domain(so) {
        return Err("wired_decider.so (SSQBWIR1) has no circuit but those for tests, and cannot be a network's verifier: last_proof.so or last_proof_span.so is".into());
    }
    // The vault in Rust, also as it is built to check last proofs itself, and the program that checks the proofs of private notes say which sources they are of.
    // The variable that names the verifier once named the first of them.
    if dsig_solana_wire::sources_in(so).is_some() {
        return Err(format!("the program named as the network's verifier is solana_squared_sbf.so or dsig_solana_sbf.so, built from this repository's Rust sources, and checks no receipt of a proof network: ${LAST_PROOF_SO_ENV} names the program that verifies this network's two circuits"));
    }
    Ok(())
}

/// What is wrong with a network that proofs settle and whose manifest does not say by which circuits. The vault keeps the two names it is opened with for as long as it
/// is there, so one opened with none, or with one name for both, takes no batch and lets nobody out of it frozen: it is not opened.
pub fn circuits_named(m: &NetworkManifest) -> Result<(), String> {
    let Some(p) = &m.custody else { return Ok(()) };
    if p.batch_circuit == [0; 32] || p.escape_circuit == [0; 32] || p.batch_circuit == p.escape_circuit {
        return Err("network.toml names no circuit for the vault's batches or for the way out of a frozen vault, or one for both, and such a vault is not opened: make the network's keys with \
         SOLANA_SQUARED_BATCH_CIRCUIT set to the name, 32 bytes in hex, that its verifier writes into a batch's receipt, and SOLANA_SQUARED_ESCAPE_CIRCUIT to another where the same program writes those of the way out"
            .into());
    }
    p.validate_batch_keys()?;
    for (_, circuit) in p.batch_keys() {
        check_circuit_id(&circuit)?;
    }
    check_circuit_id(&p.escape_circuit)
}

/// Only a verifier for this network's circuit can be used here.
pub fn last_proof_of(named: Option<&Path>) -> Result<Option<Vec<u8>>, String> {
    last_proof_file(named, "last_proof.so")
}

fn last_proof_file(named: Option<&Path>, file: &str) -> Result<Option<Vec<u8>>, String> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
    let bytes = load(named, LAST_PROOF_SO_ENV, dir.join(file))?;
    if let Some(so) = &bytes {
        check_network_verifier(so)?;
    }
    Ok(bytes)
}

/// The instructions that Lean's program has.
pub fn has() -> impl Iterator<Item = u8> {
    OPCODES.lines().map(|l| l.parse().expect("an opcode a line"))
}

/// What the nodes and the users of a network send to its vault's program, by what it is for: the calls in [`crate::l1`] and what is beside it, and not what a program has. A call that is added
/// there is added here, and one that is no longer sent is taken out, or a network is started on a vault that refuses its nodes.
pub fn asks(m: &NetworkManifest) -> Vec<(&'static str, Vec<u8>)> {
    // The vault beside a verifier. A network that proofs settle and that names no verifier has the vault that checks them itself, which is asked for what follows this.
    if m.proof_programs().is_some() {
        let mut l = vec![("proof-settled vault", VAULT_OPS.to_vec())];
        // With a crossing program these go to it, and the vault is asked for none of them. Without one they are asked of the vault, which has none: the
        // network is refused, and not started on a vault that its programs' accounts can never enter.
        if crosses(m) && m.custody.as_ref().is_none_or(|p| p.crossing.is_none()) {
            l.push(("accounts of programs that cross", vec![x::MOVER, x::TAKE, x::SEAL, x::LAND, x::BACK, x::ESCAPE, x::RECLAIM]));
            l.push(("token accounts that cross", vec![x::SEND_TOKEN, x::FETCH_TOKEN]));
        }
        return l;
    }
    let mut l = vec![
        ("the vault's life", vec![v::OPEN, v::DEPOSIT, v::POST, v::SETTLE, v::CLAIM, v::DEPOSIT_CLOSE]),
        ("its stakers", vec![v::STAKER_BOND, v::STAKER_UNBOND, v::STAKER_RELEASE, v::STAKER_SLASH]),
        ("the ways out of a frozen vault", vec![v::WIND_OUT, v::RECLAIM, v::ESCAPE, v::ESCAPE_BELOW, v::ESCAPE_UNMADE]),
        ("consent by a one-time key", vec![v::ESCAPE_CONSENT, v::RUN_ITEMS, v::RUN_CLOSE]),
        ("bytes that a transaction has no room for", vec![w::OP_INIT_VK, w::OP_WRITE_VK, w::OP_CLOSE_VK]),
        ("programs on L1 that read the ledger", vec![v::READ]),
    ];
    if !m.programs.is_empty() {
        l.push(("accounts of programs that cross", vec![x::MOVER, x::TAKE, x::SEAL, x::LAND, x::BACK, x::ESCAPE, x::RECLAIM]));
        l.push(("token accounts that cross", vec![x::SEND_TOKEN, x::FETCH_TOKEN]));
    }
    // Whatever settles its batches, one operator's committee hands over to its next one when an epoch ends (`core::sequencer`), and L1 takes no batch after that without it.
    match m.producers {
        None => l.push(("the hand-over of a committee at the end of its epoch", vec![v::HANDOFF])),
        Some(_) => l.push(("the stakers' certificates", vec![v::CERTIFY, v::STAKER_SHARE])),
    }
    if let Some(p) = &m.genesis_pool {
        l.push(("the way out for a shielded note", vec![note_out::OPEN, note_out::OPEN_LEG, note_out::ITEMS, note_out::OUT, note_out::CLOSE]));
        if p.shown_to_l1 {
            l.push(("private notes that L1 follows itself", vec![v::CLAIMS_NOTES, v::CLAIMS_NOTES_GO, v::CLAIMS_SPENT, v::CLAIMS_POOL]));
        }
    }
    l.push(("the key that proofs are checked with", vec![w::OP_FREEZE_VK]));
    // Without a verifier beside it, the network asks the vault to check the proof itself.
    l.push(("the check of a proof", vec![v::CHECK_OPEN, v::CHECK_AGAIN, v::CHECK_WRITE, v::CHECK_CRANK, v::CHECK_CLOSE, v::CHECK_FLOWS, v::CHECK_SETTLE]));
    l.push(("what a proof leaves to L1", [&(v::CLAIMS_OPEN..=v::CLAIMS_PROGRAM).collect::<Vec<_>>()[..], &[v::CLAIMS_ADMITTED, v::CLAIMS_NUMBER, v::CLAIMS_STUCK, v::CLAIMS_OPENED, v::CLAIMS_PROVED]].concat()));
    if !m.programs.is_empty() {
        l.push(("children settled by proof", vec![v::CLAIMS_STEP]));
    }
    l
}

/// What of it Lean's program has not.
pub fn lacks(m: &NetworkManifest) -> Vec<(&'static str, Vec<u8>)> {
    let has: Vec<u8> = has().collect();
    let mut l = asks(m);
    l.iter_mut().for_each(|(_, ops)| ops.retain(|o| !has.contains(o)));
    l.retain(|(_, ops)| !ops.is_empty());
    l
}

/// What to know of the vault's program before one is deployed for this network, where Lean's is not enough.
pub fn note(m: &NetworkManifest) -> Option<String> {
    let lacks = lacks(m);
    if lacks.is_empty() {
        // The vault is enough. What the program beside it cannot do yet is said, and the network starts without it.
        let beside = crossing_lacks(m);
        return (!beside.is_empty()).then(|| format!("the crossing program, crossing.so, has no instructions for {}: on this network they stay on Solana", said(&beside)));
    }
    // A vault beside a verifier has no other vault program to turn to: what it lacks is the program beside it.
    if m.proof_programs().is_some() {
        return Some(format!("{NO_CROSSING}: the vault has no instructions for {}", said(&lacks)));
    }
    Some(format!("this network needs the Rust vault program, solana_squared_sbf.so: the one that Lean writes has no instructions for {}", said(&lacks)))
}

fn said(lacks: &[(&'static str, Vec<u8>)]) -> String {
    lacks.iter().map(|(what, ops)| format!("{what} ({})", ops.iter().map(u8::to_string).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join("; ")
}

/// The program of `named`, or else Lean's if it is enough for the network.
pub fn of(m: &NetworkManifest, named: Option<&Path>) -> Result<Cow<'static, [u8]>, String> {
    if let Some(p) = named {
        return std::fs::read(p).map(Cow::Owned).map_err(|e| format!("{}: {e}", p.display()));
    }
    if m.proof_programs().is_some() && !has().eq(VAULT_OPS) {
        return Err("re-emit solift/vault-node and rebuild with the seven-instruction vault".into());
    }
    let lacks = lacks(m);
    if lacks.is_empty() {
        return Ok(Cow::Borrowed(LEAN));
    }
    if m.proof_programs().is_some() {
        return Err(format!("{NO_CROSSING}: the vault has no instructions for {}", said(&lacks)));
    }
    Err(format!("the vault program that Lean writes has no instructions for {}: name solana_squared_sbf.so with --program or $SOLANA_SQUARED_SBF_SO", said(&lacks)))
}

/// What is wrong with the program `so` for this node, if it is known: it was built from other sources, so a batch may come whose kind it does not know, and then nothing settles any more.
pub fn of_other_sources(so: &[u8]) -> Option<String> {
    let own = &dsig_solana_wire::SOURCES[16..];
    // Lean's says nothing of itself, and is compared whole.
    if so.starts_with(LEAN) {
        return None;
    }
    match dsig_solana_wire::sources_in(so) {
        Some(s) if s == own => None,
        Some(s) => Some(format!("is built from the sources {}, and this program from {}: the network stands at the first batch of a kind that has changed between them. Build both from one commit", hex::encode(s), hex::encode(own))),
        None => Some("does not say from which sources it is built: it is of a commit before 26 December 2026, or somebody else's. The network stands at the first batch of a kind that it does not know".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn four_row_decider_cannot_be_the_network_verifier() {
        let mut so = decider_of(Some(&artifact("decider.so"))).unwrap().unwrap();
        assert!(check_network_verifier(&so).unwrap_err().contains("SSQBDEC1"));
        so.extend([0; 64]);
        assert!(check_network_verifier(&so).is_err());
        let dir = tempfile::tempdir().unwrap();
        let renamed = dir.path().join("last_proof.so");
        std::fs::write(&renamed, so).unwrap();
        assert!(last_proof_of(Some(&renamed)).is_err());
        // Any recompiled or synthetic 4-row ELF carrying the SSQBMOS2 tag (either raw .rodata or
        // sBPF lddw split immediate) must also be rejected!
        let synthetic_rodata = [&b"\x7fELF____"[..], &dsig_solana_wire::ssqbdec1::FOUR_ROW_DOMAIN_TAG, &[0; 32]].concat();
        assert!(check_network_verifier(&synthetic_rodata).unwrap_err().contains("SSQBDEC1"));
        let synthetic_lddw = [&b"\x7fELF____"[..], &dsig_solana_wire::ssqbdec1::FOUR_ROW_LDDW_MARKER, &[0; 32]].concat();
        assert!(check_network_verifier(&synthetic_lddw).unwrap_err().contains("SSQBDEC1"));
        let wired = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so");
        assert!(last_proof_of(Some(&wired)).unwrap().is_some());
    }

    #[test]
    fn four_row_demo_circuit_keys_are_refused_for_custody_vaults() {
        use sha2::{Digest as _, Sha256};
        let sha = |b: &[u8]| -> [u8; 32] { Sha256::digest(b).into() };
        let demo_key = panzk_zkvm::solana_squared::step::span::recursive::four_row_demo_key_id();
        let fixture_key = dsig_solana_wire::ssqbdec1::frame_fixture_key_id(sha);
        assert_ne!(demo_key, [0; 32]);
        assert_ne!(fixture_key, [0; 32]);
        assert_ne!(demo_key, fixture_key);

        let committee = manifest(|_| {});
        let make_m = |batch: [u8; 32], escape: [u8; 32], extra: Vec<([u8; 32], [u8; 32])>| NetworkManifest {
            custody: Some(crate::l1::clean::Programs {
                stake: [1; 32],
                decider: [2; 32],
                batch_verifiers: extra,
                batch_circuit: batch,
                escape_circuit: escape,
                epoch_key_hash: [5; 32],
                force_window: 1,
                forced_fee: 0,
                seal_window_log2: 0,
                crossing: None,
                escape_verifier: None,
                allow_forced_public_tx: false,
            }),
            ..committee.clone()
        };
        for bad in [demo_key, fixture_key] {
            assert!(
                circuits_named(&make_m(bad, [9; 32], Vec::new()))
                    .unwrap_err()
                    .contains("gateVars = 2")
            );
            assert!(
                circuits_named(&make_m([9; 32], bad, Vec::new()))
                    .unwrap_err()
                    .contains("gateVars = 2")
            );
            assert!(
                circuits_named(&make_m([9; 32], [10; 32], vec![([7; 32], bad)]))
                    .unwrap_err()
                    .contains("gateVars = 2")
            );
        }
        circuits_named(&make_m([9; 32], [10; 32], Vec::new())).unwrap();
    }

    /// Neither the circuits that `solift/wired-rows` writes nor the program that checks them can be a network's: not as the vault's circuit, nor as another of its batches',
    /// nor as the way out of it, and not under the name of the last proof's program. A circuit of nobody's is the accepted one beside them.
    #[test]
    fn test_circuits_of_the_wired_verifier_open_no_vault() {
        let programs = |batch: [u8; 32], escape: [u8; 32], more: Vec<([u8; 32], [u8; 32])>| NetworkManifest {
            custody: Some(crate::l1::clean::Programs { stake: [1; 32], decider: [2; 32], batch_verifiers: more, batch_circuit: batch, escape_circuit: escape, epoch_key_hash: [5; 32], force_window: 1, forced_fee: 0, seal_window_log2: 0, crossing: None, escape_verifier: None, allow_forced_public_tx: false }),
            ..manifest(|_| {})
        };
        circuits_named(&programs([9; 32], [10; 32], vec![([7; 32], [8; 32])])).unwrap();
        for (k, bad) in dsig_solana_wire::ssqbdec2::FIXTURE_KEYS {
            assert_ne!(bad, [0; 32]);
            for m in [programs(bad, [10; 32], vec![]), programs([9; 32], bad, vec![]), programs([9; 32], [10; 32], vec![([7; 32], bad)])] {
                assert!(circuits_named(&m).unwrap_err().contains("wired_decider.so"), "k = {k}");
            }
        }
        let wired = std::fs::read(artifact("wired_decider.so")).expect("scripts/emit-all solift/wired-decider");
        let dir = tempfile::tempdir().unwrap();
        let named = dir.path().join("last_proof.so");
        // As it is, with the space that a deployed program may have after it, and another build of it.
        for so in [wired.clone(), [&wired[..], &[0; 64]].concat(), [&b"\x7fELF____"[..], b"SSQBWIR1", &[0; 32]].concat()] {
            std::fs::write(&named, so).unwrap();
            assert!(last_proof_of(Some(&named)).unwrap_err().contains("SSQBWIR1"));
            assert!(escape_of(Some(&named)).unwrap_err().contains("SSQBWIR1"));
        }
        // `wired-9.so` is of the last proof's family, and is no such program.
        std::fs::copy(artifact("../../dsig-lastproof/artifacts/wired-9.so"), &named).unwrap();
        last_proof_of(Some(&named)).unwrap().unwrap();
    }

    /// `SOLANA_SQUARED_LAST_PROOF_SO` was the vault in Rust built to check last proofs, and is the verifier beside Lean's vault. Whoever still names the first is told, and it
    /// is not put at the verifier's address, where it would be a program that takes no receipt.
    #[test]
    fn a_program_of_the_rust_sources_is_no_networks_verifier() {
        let wired = std::fs::read(artifact("../../dsig-lastproof/artifacts/wired-9.so")).unwrap();
        check_network_verifier(&wired).unwrap();
        let vault = [&wired[..], &dsig_solana_wire::SOURCES, &[0; 64]].concat();
        assert!(check_network_verifier(&vault).unwrap_err().contains(LAST_PROOF_SO_ENV));
        let dir = tempfile::tempdir().unwrap();
        let named = dir.path().join("solana_squared_sbf_last_proof.so");
        std::fs::write(&named, &vault).unwrap();
        assert!(last_proof_of(Some(&named)).unwrap_err().contains("solana_squared_sbf.so"));
        // Another build's mark is the same sixteen bytes before another digest.
        let other = [&[1; 40][..], &dsig_solana_wire::SOURCES[..16], &[0xEE; 16]].concat();
        assert!(check_network_verifier(&other).is_err() && check_network_verifier(&other[..55]).is_ok());
    }

    #[test]
    fn a_proof_network_names_two_circuits() {
        let committee = manifest(|_| {});
        circuits_named(&committee).unwrap();
        let unnamed = crate::l1::clean::Programs { stake: [1; 32], decider: [2; 32], batch_verifiers: Vec::new(), batch_circuit: [0; 32], escape_circuit: [0; 32], epoch_key_hash: [0; 32], force_window: 1, forced_fee: 0, seal_window_log2: 0, crossing: None, escape_verifier: None, allow_forced_public_tx: false };
        let mut m = NetworkManifest { custody: Some(unnamed), ..committee.clone() };
        let set = |m: &mut NetworkManifest, batch: u8, escape: u8| {
            let p = m.custody.as_mut().expect("a proof network has its custody programs");
            (p.batch_circuit, p.escape_circuit) = ([batch; 32], [escape; 32]);
        };
        for (batch, escape) in [(0, 0), (1, 0), (0, 2), (3, 3)] {
            set(&mut m, batch, escape);
            assert!(circuits_named(&m).unwrap_err().contains("SOLANA_SQUARED_ESCAPE_CIRCUIT"), "{batch} and {escape}");
        }
        set(&mut m, 1, 2);
        circuits_named(&m).unwrap();
    }

    /// Each program beside the vault once, at the manifest's address, with a file of its own; and a second verifier where the way out has one.
    #[test]
    fn a_proof_vault_has_its_programs_beside_it() {
        let committee = manifest(|_| {});
        assert!(beside(&committee).unwrap().is_empty());
        let programs = crate::l1::clean::Programs { stake: [1; 32], decider: [2; 32], batch_verifiers: Vec::new(), batch_circuit: [3; 32], escape_circuit: [4; 32], epoch_key_hash: [5; 32], force_window: 1, forced_fee: 0, seal_window_log2: 0, crossing: None, escape_verifier: None, allow_forced_public_tx: false };
        let of = |p: &crate::l1::clean::Programs| NetworkManifest { execution: L1ExecutionKind::single("open", [7; 32]), custody: Some(p.clone()), ..committee.clone() };
        let ids = |m: &NetworkManifest| beside(m).unwrap().iter().map(|b| (b.so, b.id)).collect::<Vec<_>>();
        let tramp = committee.trampoline_program_id().unwrap().unwrap();
        assert_eq!(ids(&of(&programs)), [("stake.so", [1; 32]), ("trampoline.so", tramp), ("last_proof.so", [2; 32])]);
        let span = NetworkManifest {
            execution: L1ExecutionKind::custody_span_of(&hex::encode(programs.batch_circuit)).unwrap(),
            ..of(&programs)
        };
        assert_eq!(ids(&span)[2], ("last_proof_span.so", programs.decider));
        assert_eq!((programs.verifier(false), programs.verifier(true)), ([2; 32], [2; 32]));
        let two = crate::l1::clean::Programs { escape_verifier: Some([7; 32]), ..programs };
        assert_eq!(ids(&of(&two))[3], ("escape_item.so", [7; 32]));
        assert_eq!((two.verifier(false), two.verifier(true)), ([2; 32], [7; 32]));
        // A manifest of before this field reads as one program for both.
        let old: crate::l1::clean::Programs = toml::from_str(&toml::to_string(&crate::l1::clean::Programs { escape_verifier: None, ..two }).unwrap()).unwrap();
        assert_eq!(old.escape_verifier, None);
    }

    #[test]
    fn a_program_of_other_sources_is_told_from_ones_own() {
        let own = [&[7; 100][..], &dsig_solana_wire::SOURCES, &[9; 50]].concat();
        assert_eq!(of_other_sources(&own), None);
        assert_eq!(of_other_sources(&[LEAN, &[0; 64]].concat()), None, "an account has room for more than the program");
        let mut other = own.clone();
        other[120] ^= 1;
        assert!(of_other_sources(&other).unwrap().contains("from one commit"));
        assert!(of_other_sources(&own[..110]).unwrap().contains("does not say"));
    }
    use crate::cli::{KeygenOptions, generate_cluster_configs};

    fn manifest(f: impl FnOnce(&mut KeygenOptions)) -> NetworkManifest {
        let dir = tempfile::tempdir().unwrap();
        let mut o = KeygenOptions { pool: false, ..KeygenOptions::new(dir.path().join("net")) };
        f(&mut o);
        generate_cluster_configs(&o).unwrap().manifest
    }

    #[test]
    fn a_network_gets_leans_program_only_where_it_is_enough() {
        let has: Vec<u8> = has().collect();
        assert_eq!(has, VAULT_OPS);
        assert!(has.is_sorted_by(|a, b| a < b) && LEAN.starts_with(b"\x7fELF"));
        let proofs_open = manifest(|o| o.execution = L1ExecutionKind::in_room("open"));
        let proofs_small_with_spl = NetworkManifest {
            execution: L1ExecutionKind::single("small", [7; 32]),
            programs: vec![crate::config::ProgramEntry { address_hex: "11".repeat(32), elf_hex: String::new() }],
            ..proofs_open.clone()
        };
        // The same networks, where stakes are the committee and nobody hands over.
        let staked = |m: &NetworkManifest| NetworkManifest { producers: Some(crate::core::ProducersConfig { seed_hex: String::new(), list: vec![] }), ..m.clone() };
        let (seats_open, seats_with_spl) = (staked(&proofs_open), staked(&proofs_small_with_spl));
        let with_pool = NetworkManifest { execution: L1ExecutionKind::single("small", [7; 32]), ..manifest(|o| o.pool = true) };
        assert!(with_pool.genesis_pool.is_some());
        let custody = |crossing| crate::l1::clean::Programs { stake: [1; 32], decider: [2; 32], batch_verifiers: Vec::new(), batch_circuit: [3; 32], escape_circuit: [4; 32], epoch_key_hash: [5; 32], force_window: 1, forced_fee: 0, seal_window_log2: 0, crossing, escape_verifier: None, allow_forced_public_tx: false };
        let by_a_verifier = |m: &NetworkManifest, crossing| NetworkManifest { custody: Some(custody(crossing)), ..m.clone() };
        let crossing = [x::MOVER, x::TAKE, x::SEAL, x::LAND, x::BACK, x::ESCAPE, x::RECLAIM, x::SEND_TOKEN, x::FETCH_TOKEN];
        // A vault beside a verifier is asked for its seven instructions, whatever else the network has, and is Lean's.
        for m in [&proofs_open, &seats_open, &with_pool, &staked(&with_pool)] {
            let m = &by_a_verifier(m, None);
            assert_eq!(asks(m), [("proof-settled vault", VAULT_OPS.to_vec())]);
            assert!(note(m).is_none());
            assert!(matches!(of(m, None), Ok(Cow::Borrowed(bytes)) if bytes == LEAN));
            assert_eq!(crossing_id(m), Ok(None));
        }
        // The same networks where no verifier is named: the vault checks each proof itself, which the one in Rust does, also for the accounts of programs that cross.
        for m in [&proofs_open, &seats_open, &with_pool, &staked(&with_pool), &proofs_small_with_spl, &seats_with_spl] {
            assert!(m.custody.is_none());
            let asked: Vec<u8> = asks(m).into_iter().flat_map(|(_, ops)| ops).collect();
            assert!(asked.contains(&v::CHECK_SETTLE) && asked.contains(&w::OP_FREEZE_VK) && crossing.iter().all(|op| asked.contains(op)) == crosses(m), "{asked:?}");
            assert!(asked.contains(&v::CHECK_OPEN) && asked.contains(&v::CHECK_CRANK) && !asked.contains(&v::TAKE_DECIDER));
            let said = note(m).unwrap();
            assert!(said.contains("solana_squared_sbf.so") && said.contains("the check of a") && !said.contains("crossing program"), "{said}");
            assert!(of(m, None).unwrap_err().contains("--program"));
            assert!(crossing_id(m) == Ok(None) && crossing_asks(m).is_empty());
        }
        // Programs whose accounts cross, beside a verifier, and nothing that takes them: the seven instructions are not enough, and the network is refused.
        for m in [&proofs_small_with_spl, &seats_with_spl] {
            let without = by_a_verifier(m, None);
            assert!(crosses(&without));
            let asked: Vec<u8> = asks(&without).into_iter().flat_map(|(_, ops)| ops).collect();
            assert!(crossing.iter().all(|op| asked.contains(op)), "{asked:?}");
            let said = note(&without).unwrap();
            assert!(said.contains("names no crossing program") && said.contains("(76, 70, 71, 72, 73, 74, 75)") && !said.contains("solana_squared_sbf"), "{said}");
            assert!(of(&without, None).unwrap_err().contains("names no crossing program"));
            assert!(crossing_id(&without).unwrap_err().contains("custody.crossing"));
            // With a crossing program beside it, the vault is asked for its own seven and is Lean's.
            let beside = by_a_verifier(m, Some([6; 32]));
            assert_eq!(asks(&beside), [("proof-settled vault", VAULT_OPS.to_vec())]);
            // The program beside it takes the accounts of programs, and says that it takes no token account yet.
            assert!(lacks(&beside).is_empty());
            assert_eq!(crossing_lacks(&beside), [("token accounts that cross", vec![x::SEND_TOKEN, x::FETCH_TOKEN])]);
            let said = note(&beside).unwrap();
            assert!(said.contains("crossing.so") && said.contains("token accounts that cross (77, 78)"), "{said}");
            let sent: Vec<u8> = crossing_asks(&beside).into_iter().flat_map(|(_, ops)| ops).collect();
            assert!(CROSSING_OPS.iter().all(|op| sent.contains(op)), "{sent:?}");
            assert!(matches!(of(&beside, None), Ok(Cow::Borrowed(bytes)) if bytes == LEAN));
            assert_eq!(crossing_id(&beside), Ok(Some([6; 32])));
        }
        assert_eq!(crossing_id(&proofs_small_with_spl), Ok(None));
        // What is named is taken, whatever it has.
        let m = proofs_open;
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), b"another").unwrap();
        assert_eq!(&*of(&m, Some(file.path())).unwrap(), b"another");
    }
}
