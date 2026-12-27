// SPDX-License-Identifier: AGPL-3.0-or-later
//! As in runtime l1_notes::pay_note, a direct vault reads the ordinary
//! spend. OUT consumes the verified stage and marks both nullifiers.

use super::*;
use dsig_solana_wire::{claim_run::Reader, ledger_name::Parts, note_out::{self, NoteOut}};

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DirectNotePdasInput {
    #[serde(flatten)]
    pub common: NotePdasInput,
    pub notes_account_hex: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DirectNoteStepInput {
    #[serde(flatten)]
    pub common: PlanNoteStepInput,
    pub notes_account_hex: String,
    /// The proof keys and StepChain::shown from the pinned manifest.
    pub named_hex: String,
    pub instance_hex: String,
    pub state_root_hex: String,
    pub inbox: u64,
}

struct Spend {
    bridge: Address,
    vault: Address,
    account: Address,
    payer: Address,
    verifier: Address,
    own_vk: Address,
    stage: Address,
    run: Address,
    first: Address,
    proof: ProvedSlab,
}

impl Spend {
    fn new(
        bridge: &str, vault: &str, account: &str, payer: &str, verifier: &str,
        salt: u64, note: &ProvedNoteEscape,
    ) -> Result<Self, String> {
        let bridge = decode_hex_exact("bridge", bridge)?;
        let vault = decode_hex_exact("vault", vault)?;
        let account = decode_hex_exact("notesAccount", account)?;
        let payer = decode_hex_exact("payer", payer)?;
        let verifier = decode_hex_exact("exitVerifier", verifier)?;
        let first = decode_hex_exact("note.nullifier", &note.nullifier_hex)?;
        let proof = note.proof.to_slab()?;
        let (_, digest) = crate::notes::direct_key();
        if note.mint_hex.is_some() || proof.batch_count != 1 || proof.vk_digest != digest {
            return Err("expected a single native note spend under the direct vault key".into());
        }
        let own_vk = find_program_address(&[wire::VK_SEED, &payer, &digest], &verifier).0;
        let proof_salt = HostKeccak256.keccak256(&proof.proof_bytes);
        let stage = find_program_address(&[wire::STAGE_SEED, &payer, &proof_salt], &verifier).0;
        let run = find_program_address(&[note_out::RUN_SEED, &vault, &payer, &salt.to_le_bytes()], &bridge).0;
        Ok(Self { bridge, vault, account, payer, verifier, own_vk, stage, run, first, proof })
    }

    fn mark(&self, nf: &Address) -> Address {
        find_program_address(&[note_out::MARK_SEED, &self.vault, &self.account, nf], &self.bridge).0
    }

    fn check(&self, run: &NoteOut, to: Address, amount: u64) -> Result<(), String> {
        if run.payer != self.payer || run.vault != self.vault || run.account != self.account
            || run.to != to || run.out != amount || run.nfs[0] != self.first
            || run.verifier != self.verifier || run.vk != self.proof.vk_digest
            || run.statement != self.proof.statements_root || run.tier > u64::from(self.proof.security_tier)
        {
            return Err("the note run does not match this withdrawal".into());
        }
        Ok(())
    }

    /// Re-read the public bundle on restart, before paying to upload it.
    fn open(&self, input: &DirectNoteStepInput, to: Address, blockhash: Address) -> Result<Vec<PlannedTx>, String> {
        let inp = &input.common;
        let named = decode_hex_vec("named", &input.named_hex)?;
        let mut reader = Reader(&named);
        let count = reader.u8().map_err(|_| "missing proof key count")?;
        reader.take(32 * usize::from(count)).map_err(|_| "missing proof keys")?;
        let instance = Parts::read(&mut reader).map_err(|_| "invalid ledger name")?.instance(&self.vault);
        if !reader.0.is_empty() || instance != dg(&decode_hex_exact::<32>("instance", &input.instance_hex)?) {
            return Err("the ledger name belongs to another instance".into());
        }
        let state = ledger_run::wide(&dg(&decode_hex_exact::<32>("stateRoot", &input.state_root_hex)?));
        let head = decode_hex_vec("note.head", &inp.note.head_hex)?;
        let body = decode_hex_vec("note.body", &inp.note.body_hex)?;
        let opening = [named.as_slice(), &head, &body].concat();
        let mut run = NoteOut::open(&HostKeccak256, &self.payer, &self.vault, &state, input.inbox, &instance, &opening[named.len()..])
            .map_err(|e| format!("the vault refuses this notes account: {e:?}"))?;
        self.check(&run, to, inp.note.amount)?;
        let mut txs = Vec::new();
        let (payer, bridge) = (self.payer, self.bridge);
        let accounts = || vec![Meta::signer(payer), Meta::rw(self.run)];
        direct_buffer::with_written(&mut txs, &bridge, &payer, &blockhash, &opening, |buf| Ix {
            program_id: bridge,
            accounts: vec![Meta::signer(payer), Meta::ro(self.vault), Meta::rw(self.run), Meta::ro(SYSTEM_PROGRAM), Meta::ro(buf)],
            data: [&[note_out::OPEN][..], &inp.salt.to_le_bytes(), &direct_buffer::brought_from(0, opening.len())].concat(),
        })?;
        for encoded in &inp.note.items_hex {
            let item = decode_hex_vec("note.item", encoded)?;
            run.items(&item).map_err(|e| format!("invalid unspent opening: {e:?}"))?;
            if item.len() <= NOTE_INLINE {
                let ix = Ix { program_id: bridge, accounts: accounts(), data: [&[note_out::ITEMS, 0][..], &item].concat() };
                txs.push(pack_tx("Show unspent note", &payer, &blockhash, &[ix], HEAVY_UNITS)?);
            } else {
                direct_buffer::with_written(&mut txs, &bridge, &payer, &blockhash, &item, |buf| Ix {
                    program_id: bridge,
                    accounts: [accounts(), vec![Meta::ro(buf)]].concat(),
                    data: [&[note_out::ITEMS][..], &direct_buffer::brought_from(0, item.len())].concat(),
                })?;
            }
        }
        if !run.whole() {
            return Err("the note's unspent openings are incomplete".into());
        }
        Ok(txs)
    }
}

pub fn direct_note_pdas(input: &DirectNotePdasInput) -> Result<NotePdasOutput, String> {
    let i = &input.common;
    let s = Spend::new(&i.bridge_hex, &i.vault_hex, &input.notes_account_hex, &i.payer_hex, &i.exit_verifier_hex, i.salt, &i.note)?;
    Ok(NotePdasOutput {
        own_vk_pda_hex: hex::encode(s.own_vk),
        stage_pda_hex: hex::encode(s.stage),
        run_pda_hex: hex::encode(s.run),
        nullifier_pda_hex: hex::encode(s.mark(&s.first)),
    })
}

pub fn plan_direct_note_step(input: &DirectNoteStepInput) -> Result<NoteStepOutput, String> {
    let i = &input.common;
    let s = Spend::new(&i.bridge_hex, &i.vault_hex, &input.notes_account_hex, &i.payer_hex, &i.exit_verifier_hex, i.salt, &i.note)?;
    let (payer, bridge, vault) = (s.payer, s.bridge, s.vault);
    let blockhash = decode_hex_exact("blockhash", &i.blockhash_hex)?;
    let to = decode_hex_exact("to", &i.to_hex)?;
    let active_vk = match &i.sealed_vk_hex {
        Some(hex) if !hex.is_empty() => decode_hex_exact("sealedVk", hex)?,
        _ => s.own_vk,
    };
    let out = |(phase, txs): Progress| NoteStepOutput {
        done: phase == "done",
        phase: phase.into(),
        vk_pda_hex: hex::encode(active_vk),
        stage_pda_hex: hex::encode(s.stage),
        run_pda_hex: hex::encode(s.run),
        nullifier_pda_hex: hex::encode(s.mark(&s.first)),
        txs,
    };
    let stage_data = decode_hex_vec("stageData", &i.stage_data_hex)?;
    let run_data = decode_hex_vec("runData", &i.run_data_hex)?;
    let close = || {
        let ix = Ix { program_id: bridge, accounts: vec![Meta::signer(payer), Meta::rw(s.run)], data: vec![note_out::CLOSE] };
        pack_tx("Reclaim note run rent", &payer, &blockhash, &[ix], CALL_UNITS)
    };
    if i.paid {
        let mut txs = Vec::new();
        if !run_data.is_empty() { txs.push(close()?); }
        if !stage_data.is_empty() {
            let ix = Ix { program_id: s.verifier, accounts: vec![Meta::signer(payer), Meta::rw(s.stage)], data: vec![wire::OP_CLOSE_STAGE] };
            txs.push(pack_tx("Reclaim proof stage rent", &payer, &blockhash, &[ix], CALL_UNITS)?);
        }
        return Ok(out((if txs.is_empty() { "done" } else { "cleanup" }, txs)));
    }
    let (payload, digest) = crate::notes::direct_key();
    if let Some(step) = seal_step(i, s.own_vk, payload, &digest)? { return Ok(out(step)); }
    if run_data.is_empty() { return Ok(out(("open_run", s.open(input, to, blockhash)?))); }
    let run = NoteOut::read(run_data.as_slice().try_into().map_err(|_| "bad note run length")?).ok_or("invalid note run")?;
    s.check(&run, to, i.note.amount)?;
    if !run.whole() { return Ok(out(("reset_run", vec![close()?]))); }
    stage_step(i, active_vk, s.stage, &s.proof, &stage_data, || {
        let went = find_program_address(&[vault::WENT_SEED, &vault, &s.account], &bridge).0;
        let ix = Ix {
            program_id: bridge,
            accounts: vec![
                Meta::signer(payer), Meta::rw(vault), Meta::ro(s.run), Meta::rw(went), Meta::rw(to),
                Meta::rw(s.mark(&run.nfs[0])), Meta::rw(s.mark(&run.nfs[1])), Meta::ro(SYSTEM_PROGRAM),
                Meta::ro(s.verifier), Meta::rw(s.stage),
            ],
            data: vec![note_out::OUT],
        };
        Ok(vec![pack_tx("Withdraw private note from frozen vault", &payer, &blockhash, &[ix], CALL_UNITS)?])
    }).map(out)
}
