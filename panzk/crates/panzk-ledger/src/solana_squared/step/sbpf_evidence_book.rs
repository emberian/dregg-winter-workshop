// SPDX-License-Identifier: AGPL-3.0-or-later
//! Posted V3 messages over the legacy contiguous input ABI. A program
//! manifest has a counter (sBPF v3) and SPL Token (sBPF v0). One state
//! child takes a nonempty contiguous range (`1..=64`) of the batch's typed
//! evidence claims under one universal verifier key.

use std::sync::OnceLock;

use super::super::{
    Digest,
    evidence::{self, Address, Aside, Chain, INSTRUCTION_UNITS, Instruction},
};
use super::{
    Batch, Ledger, Root, StepError, Transaction,
    claims::{Claim, EvItem},
    closed::Opening,
    h,
    last_wire::{LastOpening, LastWireProof},
    step_book,
};
use crate::{
    bushel_host::digest50,
    sbpf_zk_exec::{
        self as sbpf, SbpfVersion, SparsePublicIo,
        cpi::{self, Program, Programs, RENT, Reserved},
    },
    sem_vm::{SemEffect, SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    bridge_vault::inbox_payload_hash_v3,
    claim_run::{TOKEN, dg},
    crossing::marked,
    keccak::HostKeccak256,
};

/// Shape directory name under `artifacts/sem_vm/verifier/`.
pub const SHAPE: &str = "sbpf-evidence";

/// The emitted joined sBPF evidence state book (`StateAbi { nargs: 4, nouts: 1 }`).
pub fn sbpf_evidence_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!(
            "../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_sbpf_evidence.semstate"
        ))
        .expect("the emitted sBPF evidence book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 1 }));
        b
    })
}

/// Universal 1..2-run room covering both sBPF v3 `crossing_counter.so` and
/// sBPF v0 `spl_token.so` `TransferChecked` (singly or paired in one stretch)
/// under one slot-6 verifier descriptor that fits inside [`super::closing::room`].
///
/// The underlying book ([`sbpf_evidence_book`]) accepts stretches of `1..=64` runs
/// up to `200_000` CU per run; batches exceeding this room's tile counts either
/// issue multiple region-20 stretches in `ClosingBook` or register a larger room.
pub fn room() -> SemTileCounts {
    SemTileCounts {
        activations: vec![
            2,   // 0: sparseEntry
            80,  // 1: rAlu
            0,   // 2: rShift
            8,   // 3: rCall
            0,   // 4: rMul
            96,  // 5: rMem
            96,  // 6: rDict
            2,   // 7: tapeHash
            96,  // 8: rBranch
            256, // 9: rDecode
            0,   // 10: rOpTab (checked once via region 29)
            0,   // 11: rDiv
            0,   // 12: rEndian
            16,  // 13: rMemSplit
            0,   // 14: rRodata
            0, 0, 0, 0, // 15..18: sysSrcs
            0, 0, 0, 0, // 19..22: recSrcs
            192, // 23: rOpen
            1,   // 24: entry
            2,   // 25: runOne
            96,  // 26: touches
            2,   // 27: projectCounter
            2,   // 28: projectToken
            256, // 29: opTabBoth
        ],
        arena_words: 8_192,
        hash_ops: 512,
    }
}

/// The loader's relocated program. Both trees use the existing sparse
/// machine's padding and hash, including its one leaf for empty rodata,
/// `stack_len` pins the legacy VM stack size derived from the bytecode,
/// and `text_vaddr` pins the loader's `.text` virtual address used by `callx`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgramEntry {
    pub version: SbpfVersion,
    pub slots: u64,
    pub entry: u64,
    pub ro_len: u64,
    pub code_root: Root,
    pub ro_root: Root,
    pub stack_len: u64,
    pub text_vaddr: u64,
}

fn bytes(d: Root) -> [u8; 32] {
    let mut out = [0; 32];
    for (dst, w) in out.chunks_exact_mut(8).zip(d) {
        dst.copy_from_slice(&w.to_le_bytes());
    }
    out
}

impl ProgramEntry {
    pub fn of(program: &Program) -> Self {
        let [code_root, ro_root] = program.sparse_image().roots();
        Self {
            version: program.version(),
            slots: program.code().len() as u64,
            entry: program.entry() as u64,
            ro_len: program.rodata().len() as u64,
            code_root,
            ro_root,
            stack_len: legacy_stack_len(program),
            text_vaddr: program.text_vaddr(),
        }
    }

    fn shape(&self) -> Root {
        [self.version.as_u64(), self.slots, self.entry, self.ro_len]
    }

    pub fn digest(&self, key: &Address) -> Digest {
        digest50(
            b"solana-squared.program/v2",
            &[
                key,
                &bytes(self.shape()),
                &bytes(self.code_root),
                &bytes(self.ro_root),
                &self.stack_len.to_le_bytes(),
                &self.text_vaddr.to_le_bytes(),
            ],
        )
    }
}

impl Chain {
    /// Select v2 for every deployment after loading its ELF. Old wire
    /// receivers name their deployments with v1. Changing this mode changes
    /// the chain, message lifetime and step instance together.
    pub fn with_sparse_programs(mut self) -> Self {
        for (_, p) in &mut self.programs.deployed {
            p.sparse_identity = true;
        }
        self
    }
}

fn op_tables() -> Result<([u64; 256], [u64; 256]), StepError> {
    let prog = sbpf_evidence_book();
    let region = prog
        .regions()
        .get(29)
        .ok_or(StepError::Shape("missing op_table_pair region"))?;
    let rows = region
        .effects
        .iter()
        .find_map(|e| match e {
            SemEffect::TableRead(p) => Some(p.rows()),
            _ => None,
        })
        .ok_or(StepError::Shape("missing opcode table"))?;
    let mut v0 = [0u64; 256];
    let mut v3 = [0u64; 256];
    let mut count = 0usize;
    for (i, r) in rows.enumerate() {
        if i < 256 {
            v0[i] = r[SbpfVersion::V0 as usize];
            v3[i] = r[SbpfVersion::V3 as usize];
        }
        count += 1;
    }
    if count != 256 {
        return Err(StepError::Shape("bad opcode table length"));
    }
    Ok((v0, v3))
}

pub fn opening(chain: &Chain) -> Result<Opening, StepError> {
    let [(key, counter), (token, spl)] = chain.programs.deployed.as_slice() else {
        return Err(StepError::Shape("expected two sparse programs"));
    };
    if !counter.sparse_identity
        || !spl.sparse_identity
        || counter.version() != SbpfVersion::V3
        || spl.version() != SbpfVersion::V0
        || *token != TOKEN
        || chain.programs.token != TOKEN
        || chain.programs.rent != RENT
        || !chain.assets.is_empty()
        || !chain.bridged.is_empty()
        || [TOKEN, [0; 32], evidence::BRIDGE_PROGRAM].contains(key)
    {
        return Err(StepError::Shape("unsupported sparse deployment"));
    }
    Ok(Opening {
        id: chain.id,
        chain: chain.digest(),
    })
}

fn has_internal_calls(code: &[u64]) -> bool {
    let mut i = 0;
    while i < code.len() {
        let slot = code[i];
        let opc = (slot & 0xff) as u8;
        let src = ((slot >> 12) & 0x0f) as u8;
        if (opc == 0x85 && src == 1) || opc == 0x8d {
            return true;
        }
        i += if opc == 0x18 { 2 } else { 1 };
    }
    false
}

/// Match `Trjitt.MainnetBench.scenarioVm` stack sizing under legacy `vasAdjust = false`:
/// 4 KiB without internal calls, 128 KiB for sBPF v0 (`stackFrameGaps = true`) with calls,
/// 64 KiB for sBPF v3 (`stackFrameGaps = false`) with calls.
pub fn legacy_stack_len(program: &Program) -> u64 {
    if !has_internal_calls(program.code()) {
        4096
    } else if program.version() == SbpfVersion::V0 {
        131_072
    } else {
        65_536
    }
}

fn words(data: &[u8]) -> impl Iterator<Item = u64> + '_ {
    data.chunks(8)
        .map(|x| x.iter().rev().fold(0, |w, b| (w << 8) | u64::from(*b)))
}

#[derive(Clone, Debug)]
pub struct PostedRun {
    instance: Root,
    transaction: Transaction,
    after: Vec<Image>,
    items: Vec<EvItem>,
    io: SparsePublicIo,
    meta: [u64; 7],
    compact: Vec<[u64; 2]>,
    sparse: Vec<u64>,
}

/// Recover all message bytes from the permitted legacy instruction and
/// compare with the posted bytes, including the instance lifetime and nonce.
fn decode(
    chain: &Chain,
    msg: &[u8],
    before: &[Image],
    aside: &Aside,
) -> Result<(bool, u64, u64, u64, u64), String> {
    let (spl, mark, payer, ix) = match before {
        [payer, counter] if msg.len() == 139 && aside.marks.len() == 1 => {
            let mark = *aside
                .marks
                .get(&counter.pubkey)
                .ok_or("no crossing number")?;
            let program = chain.programs.deployed[0].0;
            if msg[138] == 0
                || counter.owner != program
                || counter.data.len() != 40
                || counter.data[..32] != payer.pubkey
            {
                return Err("counter or holder mismatch".into());
            }
            (
                false,
                mark,
                payer,
                Instruction {
                    program,
                    accounts: vec![(counter.pubkey, false, true), (payer.pubkey, true, false)],
                    data: vec![msg[138]],
                },
            )
        }
        [payer, src, dst, mint] if msg.len() == 214 && aside.marks.is_empty() => {
            let asset = super::asset_of(&dg(&mint.pubkey));
            if asset == 0 || super::is_l1_asset(asset) {
                return Err("not a ledger mint".into());
            }
            if [src, dst, mint].iter().any(|x| x.owner != TOKEN)
                || src.data.len() != 165
                || dst.data.len() != 165
                || mint.data.len() != 82
                || [src, dst].iter().any(|a| a.data[108..113] != [1, 0, 0, 0, 0])
                || src.data[32..64] != payer.pubkey
                || src.data[..32] != mint.pubkey
                || dst.data[..32] != mint.pubkey
                || msg[204] != 12
            {
                return Err("SPL account, owner or instruction mismatch".into());
            }
            (
                true,
                0,
                payer,
                Instruction {
                    program: TOKEN,
                    accounts: vec![
                        (src.pubkey, false, true),
                        (mint.pubkey, false, false),
                        (dst.pubkey, false, true),
                        (payer.pubkey, true, false),
                    ],
                    data: msg[204..].to_vec(),
                },
            )
        }
        _ => return Err("not a supported posted message".into()),
    };
    if payer.owner != [0; 32]
        || !payer.data.is_empty()
        || !aside.brought.is_empty()
        || before.iter().any(|a| a.executable)
    {
        return Err("invalid posted account type".into());
    }
    let at = 4 + 32 * (before.len() + 1) + 24;
    let nonce = u64::from_le_bytes(msg[at..at + 8].try_into().expect("canonical length"));
    let (amount, decimals) = if spl {
        (
            u64::from_le_bytes(ix.data[1..9].try_into().expect("eight bytes")),
            u64::from(ix.data[9]),
        )
    } else {
        (u64::from(ix.data[0]), 0)
    };
    if msg != evidence::message(chain, nonce, &payer.pubkey, &[ix])
        || !evidence::ledger_accounts(chain, msg, &[])?
            .into_iter()
            .eq(before.iter().map(|a| a.pubkey))
    {
        return Err("noncanonical message or other vault".into());
    }
    Ok((spl, nonce, mark, amount, decimals))
}

impl PostedRun {
    /// Before-images in message order, after the inbox credit and before
    /// fees. A capture must supply the actual EXECWIT1 features field.
    pub fn replay(
        chain: &Chain,
        msg: &[u8],
        before: &[Image],
        aside: &Aside,
        features: u32,
    ) -> Result<Self, String> {
        if features != 0 {
            return Err("EXECWIT1 is not the legacy contiguous ABI".into());
        }
        Self::reexecute(chain, msg, before, aside)
    }

    /// Re-execute the signed posted message under the legacy ledger ABI
    /// (`features = 0`, `vasAdjust = false`, `directMapping = false`, `gaps = spl`)
    /// without trusting any external capture trace. Callers bridging captures
    /// produced under newer runtime features compare CU, exit code, and every
    /// post-account image separately via [`Self::check_capture`]; the resulting
    /// proof independently establishes the legacy-ABI execution.
    pub fn reexecute(
        chain: &Chain,
        msg: &[u8],
        before: &[Image],
        aside: &Aside,
    ) -> Result<Self, String> {
        let inst = opening(chain).map_err(|e| format!("{e:?}"))?.instance();
        let (spl, nonce, mark, amount, decimals) = decode(chain, msg, before, aside)?;
        let (key, program) = &chain.programs.deployed[usize::from(spl)];
        let mut result = None;
        let walked = evidence::walk(
            chain,
            msg,
            before,
            aside,
            &Default::default(),
            &mut |i, t, ix| {
                if i != 0 || result.is_some() || t.keys[ix.program] != *key {
                    return Err("other invocation".into());
                }
                let (mut input, sr) = program
                    .start(t, ix, INSTRUCTION_UNITS, Some(&RENT))
                    .map_err(|e| format!("{e:?}"))?;
                // Match `Svm.Program.stackGaps = version.stackFrameGaps && !vasAdjust`
                // and `Trjitt.MainnetBench.scenarioVm` stack sizing under `vasAdjust = false`.
                input.layout.gaps = spl;
                input.layout.stack_len = legacy_stack_len(program);
                let (trace, io, exec) = sbpf::execute_sparse_run(&input, program.sparse_image())
                    .map_err(|e| format!("{e:?}"))?;
                if io.exit_code != 0 || io.calls_digest != sbpf::tape_digest(&[]) {
                    return Err("unsuccessful invocation or CPI".into());
                }
                let after = cpi::input_after(&sr, &trace.post_ram);
                let mut next = t.clone();
                cpi::deserialize(&mut next, ix, &sr, &after).map_err(|e| format!("{e:?}"))?;
                let touched = |word| {
                    trace
                        .slots
                        .iter()
                        .position(|r| r.addr == 0x400000000u64 + 8u64 * word)
                        .map(|i| i as u64)
                        .ok_or("claimed data word was not touched")
                };
                let (i0, i1, gaps): (_, _, &[usize]) = if spl {
                    (
                        touched(20u64)?,
                        touched(76u64 + 2 * 1280)?,
                        &[33, 56, 89, 101],
                    )
                } else {
                    (touched(16u64)?, 0, &[17, 29])
                };
                let mut compact = Vec::with_capacity(if spl { 109 } else { 36 });
                for (i, (a, b)) in words(&sr.buffer).zip(words(&after)).enumerate() {
                    if gaps
                        .iter()
                        .enumerate()
                        .any(|(j, g)| (g + 1280 * j..g + 1280 * (j + 1)).contains(&i))
                    {
                        continue;
                    }
                    compact.push([a, b]);
                }
                let meta = [nonce, io.cu_used, mark, amount, decimals, i0, i1];
                result = Some((io, meta, compact, exec.arena_words));
                Ok(next)
            },
        )?;
        let (io, meta, compact, sparse) = result.ok_or("did not execute a deployed program")?;
        if walked.fee != 5000
            || walked.after.len() != before.len()
            || walked.marks != aside.marks
            || !walked.exits.is_empty()
        {
            return Err("unexpected effects".into());
        }
        let mut items = vec![EvItem::Posted];
        let mut transaction = Transaction {
            salt: dg(&inbox_payload_hash_v3(&HostKeccak256, msg)),
            fee: walked.fee,
            ..Default::default()
        };
        for (a, b) in before.iter().zip(&walked.after) {
            if a.pubkey != b.pubkey {
                return Err("account order".into());
            }
            let key = dg(&a.pubkey);
            let old = Some(evidence::step_account_of(a, &aside.marks)?);
            let new = evidence::step_account_of(b, &walked.marks)?;
            transaction.writes.push((key, new.clone()));
            items.push(EvItem::Write { key, old, new });
        }
        Ok(Self {
            instance: inst,
            transaction,
            items,
            after: walked.after,
            io,
            meta,
            compact,
            sparse,
        })
    }

    pub fn check_capture(&self, cu: u64, exit: u64, after: &[Image]) -> Result<(), StepError> {
        if self.io.cu_used != cu || self.io.exit_code != exit || self.after != after {
            return Err(StepError::Shape("execution capture disagrees with replay"));
        }
        Ok(())
    }

    pub fn transaction(&self) -> &Transaction {
        &self.transaction
    }
    pub fn after(&self) -> &[Image] {
        &self.after
    }
    pub fn io(&self) -> &SparsePublicIo {
        &self.io
    }

    pub fn claim(&self, slot: u64) -> Claim {
        Claim::Evidence {
            tx: self.transaction.digest(),
            slot,
            fee: self.transaction.fee,
            items: self.items.clone(),
        }
    }
}

pub struct Stretch {
    instance: Root,
    before: Root,
    after: Root,
    count: u64,
    arena: Vec<u64>,
}

impl Stretch {
    /// Match each replay with one exact batch claim. The claim chain prefix
    /// is the caller's accumulation, including any non-execution claims.
    pub fn new(
        chain: &Chain,
        before: Root,
        runs: &[PostedRun],
        claims: &[Claim],
    ) -> Result<Self, StepError> {
        if !(1..=64).contains(&runs.len()) || claims.len() != runs.len() {
            return Err(StepError::Shape("need 1..64 runs and one claim per run"));
        }
        let opening = opening(chain)?;
        let instance = opening.instance();
        let count = runs.len() as u64;
        let mut arena = vec![count, 31];
        arena.extend(words(&opening.id));
        arena.extend(words(&opening.chain));
        arena.extend(words(step_book().book_digest()));
        for (key, program) in &chain.programs.deployed {
            let e = ProgramEntry::of(program);
            arena.extend(dg(key));
            arena.extend(e.shape());
            arena.extend(e.code_root);
            arena.extend(e.ro_root);
            arena.extend([e.stack_len, e.text_vaddr]);
        }
        arena.extend([u64::from(chain.profile.id()), 0]);
        // Cell 30: shared (tab_v0, tab_v3) opcode tables appended after all runs.
        arena.extend([0, 0]);
        assert_eq!(arena.len(), 62);
        let mut after = before;
        let mut bases: Vec<(usize, bool)> = Vec::with_capacity(runs.len());
        for (i, (run, c)) in runs.iter().zip(claims).enumerate() {
            let Claim::Evidence { slot, .. } = c else {
                return Err(StepError::Shape("expected execution claim"));
            };
            if run.instance != instance || *c != run.claim(*slot) {
                return Err(StepError::Shape(
                    "other instance, transaction or account changes",
                ));
            }
            after = h(
                after,
                c.digest(&instance)
                    .ok_or(StepError::Shape("invalid evidence"))?,
            );
            let p = arena.len();
            arena.extend([0, 0, *slot]);
            arena.extend(run.meta);
            arena.extend(run.compact.iter().flatten().copied());
            arena.resize(arena.len().next_multiple_of(4), 0);
            let base = arena.len() / 2;
            arena[p] = base as u64;
            bases.push((base, run.io.version == SbpfVersion::V0));
            arena.extend_from_slice(&run.sparse);
            arena.resize(arena.len().next_multiple_of(4), 0);
            if i + 1 < runs.len() {
                arena[p + 1] = (arena.len() / 2) as u64;
            }
        }
        let (ctl_v0, ctl_v3) = op_tables()?;
        let tab_v0 = (arena.len() / 2) as u64;
        arena.extend(ctl_v0.iter().flat_map(|&c| [c, 0]));
        let tab_v3 = (arena.len() / 2) as u64;
        arena.extend(ctl_v3.iter().flat_map(|&c| [c, 0]));
        arena[60] = tab_v0;
        arena[61] = tab_v3;
        for (base, is_spl) in bases {
            let tab_abs = if is_spl { tab_v0 } else { tab_v3 };
            arena[2 * base + 25] = tab_abs - base as u64;
        }
        Ok(Self {
            instance,
            before,
            after,
            count,
            arena,
        })
    }

    pub fn execute(self, program: &SemVmProgram) -> Result<SemExecution, StepError> {
        if program.state_abi() != Some(StateAbi { nargs: 4, nouts: 1 }) {
            return Err(StepError::Shape("wrong execution ABI"));
        }
        let exec = program.execute_with_args(
            24,
            0,
            0,
            &self.instance,
            1 << 29,
            self.before,
            self.arena,
        )?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after || s.outs != [self.count] {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    pub fn prove(
        self,
        program: &'static SemVmProgram,
        room: &SemTileCounts,
        entropy: [u8; 32],
    ) -> Result<LastWireProof, StepError> {
        let exec = self.execute(program)?;
        Ok(LastWireProof::of(
            program,
            exec,
            LastOpening::ROOM,
            room,
            entropy,
        )?)
    }

    /// Prove this stretch in [`room`] using the emitted [`sbpf_evidence_book`].
    pub fn prove_default(self, entropy: [u8; 32]) -> Result<LastWireProof, StepError> {
        self.prove(sbpf_evidence_book(), &room(), entropy)
    }
}

/// Minimal self-contained run of [`sbpf_evidence_book`] used to record the
/// verifier shape of [`room`] without reading external ELF binaries.
/// Real v3 `crossing_counter.so`, v0 `spl_token.so`, and paired stretches are
/// verified against the resulting descriptor in `tests/sbpf_evidence_book.rs`.
fn full() -> Result<SemExecution, StepError> {
    use sbpf::insn;
    // sBPF v3: ldx8 r2,[r1+128]; add64 r2,7; stx8 [r1+128],r2; mov64 r0,0; exit
    let counter_prog = Program::new(
        SbpfVersion::V3,
        vec![
            insn::ldxdw(SbpfVersion::V3, 2, 1, 128),
            insn::add64_imm(2, 7),
            insn::stxdw(SbpfVersion::V3, 1, 2, 128),
            insn::mov64_imm(0, 0),
            insn::exit(),
        ],
        0,
        vec![],
    );
    let spl_prog = Program::new(
        SbpfVersion::V0,
        vec![insn::mov64_imm(0, 0), insn::exit()],
        0,
        vec![],
    );
    let prog_key = [0xc0u8; 32];
    let counter_key = [0xc1u8; 32];
    let holder = ed25519_dalek::SigningKey::from_bytes(&[0x61; 32])
        .verifying_key()
        .to_bytes();
    let chain = Chain {
        id: [0x42; 50],
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![(prog_key, counter_prog), (TOKEN, spl_prog)],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
    .with_sparse_programs();
    let old = Image {
        pubkey: counter_key,
        owner: prog_key,
        data: [&holder[..], &40u64.to_le_bytes()].concat(),
        lamports: 5_000_000,
        executable: false,
    };
    let payer = Image {
        pubkey: holder,
        owner: [0; 32],
        data: vec![],
        lamports: 5_000_000,
        executable: false,
    };
    let aside = Aside::from([(counter_key, 1u64)].into_iter().collect::<evidence::Marks>());
    let ix = Instruction {
        program: prog_key,
        accounts: vec![(counter_key, false, true), (holder, true, false)],
        data: vec![7],
    };
    let msg = evidence::message(&chain, 1, &holder, &[ix]);
    let run = PostedRun::replay(&chain, &msg, &[payer, old.clone()], &aside, 0).map_err(|e| {
        eprintln!("sbpf_evidence_book::full replay error: {e}");
        StepError::Shape("synthetic sizing run failed")
    })?;
    let ledger = Ledger::genesis_with(Default::default(), &[], &[])?;
    let inst = Opening {
        id: chain.id,
        chain: chain.digest(),
    }
    .instance();
    let mut batch = Batch::new(inst, &ledger);
    batch.arrive(
        dg(&counter_key),
        old.lamports,
        dg(&holder),
        marked(1, &prog_key, &old.data),
    )?;
    batch.call(dg(&holder), 5_000_000, dg(&holder), run.transaction())?;
    let claims = batch.claims().to_vec();
    Stretch::new(&chain, [0; 4], &[run], &claims)?.execute(sbpf_evidence_book())
}

/// What Lean's `panzk-verifier-emit --descriptor` reads of [`room`]'s proof shape.
pub fn shape_files() -> Result<Vec<(&'static str, String)>, StepError> {
    Ok(LastWireProof::of(sbpf_evidence_book(), full()?, LastOpening::ROOM, &room(), [0; 32])?.files()?)
}
