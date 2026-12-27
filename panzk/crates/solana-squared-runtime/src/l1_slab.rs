// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checks of owners' proofs by the slab verifier's program on L1, beside a batch's settlement ([`crate::l1_shown::SlabCheck`]).
//!
//! That program has a proof in an account at an address that its payer and the proof determine, and checks it in as many calls as it takes. Each call goes on from what is
//! there, so an attempt that stopped is gone on with by the next one. A proof whose check is finished stays until the batch is settled ([`Settling::unchecked`]).

use dsig_solana_wire::prover::{ProvedSlab, counted_cranks};

use super::settling::{CLOSED_AT_ONCE, Call, Settling, WRITE_UNITS};
use super::*;
use crate::l1_shown::SlabCheck;

/// Calls that a check may take. A spend takes some forty.
const MOST_CALLS: usize = 256;
/// Steps by which an account grows in one transaction.
const STAGE_STEPS: usize = 12;
/// The same in the one that makes the account. Solana runs 64 instructions in a transaction, those that programs call among them.
const STEPS_WITH_IT: usize = 48;
/// What a call works for: its compute units less those that it does not count.
const COUNTED: u32 = 1_250_000;

/// What a check is made by: a settlement's calls, or a holder's, one after another.
trait By<R: L1Rpc> {
    fn l1(&self) -> &VaultClient<R>;
    /// The first `len` bytes of an account, after all that this did.
    fn head(&self, account: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String>;
    /// Whether L1 took all of them.
    fn send_all(&mut self, all: &[Call]) -> Result<bool, String>;
    fn refused_size(&self) -> bool { false }
}

impl<R: L1Rpc> By<R> for Settling<'_, R> {
    fn l1(&self) -> &VaultClient<R> {
        self.l1
    }

    fn head(&self, account: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String> {
        self.now(account, len)
    }

    fn send_all(&mut self, all: &[Call]) -> Result<bool, String> {
        self.sent_all(all, false)
    }

    fn refused_size(&self) -> bool {
        self.last_refusal().is_some_and(packet_refused)
    }
}

/// A client whose every call is confirmed before the next.
struct Direct<'a, R>(&'a VaultClient<R>);

impl<R: L1Rpc> By<R> for Direct<'_, R> {
    fn l1(&self) -> &VaultClient<R> {
        self.0
    }

    fn head(&self, account: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String> {
        Ok(self.0.rpc.data_prefix(account, len)?.filter(|h| !h.is_empty()))
    }

    fn send_all(&mut self, all: &[Call]) -> Result<bool, String> {
        all.iter().try_for_each(|c| self.0.send(&c.instructions, &[self.0.payer()?], c.units).map(drop)).map(|()| true)
    }
}

/// An account that gives its rent to the key that closes it, and what closes it.
#[derive(Clone, Debug)]
pub(crate) struct Rent {
    pub what: &'static str,
    pub at: Pubkey,
    pub lamports: u64,
    pub close: Instruction,
}

fn salt(p: &ProvedSlab) -> [u8; 32] {
    HostKeccak256.keccak256(&p.proof_bytes)
}

/// The private-note circuits that `m` seals and tracks: always spend, clearing, and flow batch,
/// plus only the consolidation widths enabled by `m.genesis_pool.l1_consolidate_max_width`.
pub(crate) fn l1_circuit_keys_for(m: &NetworkManifest) -> Result<Vec<(&'static str, &'static [u8], [u8; 32])>, String> {
    use dreggference_wire::pool5::ConsolidateWidth::{Eight, Four, Two};
    use panzk_zkvm::solana_squared::shielded_amm::{l1_clear_key, l1_consolidate_key, l1_flow_key, l1_spend_key};
    let (spend, clear, flow) = (l1_spend_key(), l1_clear_key(), l1_flow_key());
    let mut keys = vec![
        ("a spend", spend.0, spend.1),
        ("a clearing", clear.0, clear.1),
        ("a flow batch", flow.0, flow.1),
    ];
    if let Some(pool) = &m.genesis_pool {
        for &w in pool.l1_consolidate_widths()? {
            let label = match w {
                Two => "a two-input consolidation",
                Four => "a four-input consolidation",
                Eight => "an eight-input consolidation",
            };
            let (k, d) = l1_consolidate_key(w);
            keys.push((label, k, d));
        }
    }
    Ok(keys)
}

/// Bytes of the largest private-note proof stage a settler of `m` may open at once: baseline
/// `MOST_OF_NOTES` (720 KiB) for custody vaults, legacy manifests without `l1_consolidate_max_width`,
/// and `Everyday80` networks up to width 2; otherwise sized tightly to `m`'s own `BinZkProfile`
/// and enabled consolidation widths using `wire::single_slbc_proof_bytes_upper_bound`.
pub(crate) fn notes_room_for(m: &NetworkManifest) -> Result<usize, String> {
    if m.proof_programs().is_some() {
        return Ok(MOST_OF_NOTES);
    }
    let Some(pool) = m.genesis_pool.as_ref().filter(|p| p.shown_to_l1) else {
        return Ok(MOST_OF_NOTES);
    };
    let widths = pool.l1_consolidate_widths()?;
    if widths.is_empty() {
        return Ok(MOST_OF_NOTES);
    }
    let tier = match m.bin_profile() {
        dsig_binfield::BinZkProfile::Everyday80 => dsig_solana_wire::pcs::SolanaSecurityTier::Everyday80,
        dsig_binfield::BinZkProfile::Standard128 => dsig_solana_wire::pcs::SolanaSecurityTier::Standard128,
    };
    let mut most = MOST_OF_NOTES;
    for &w in widths {
        let (payload, _) = panzk_zkvm::solana_squared::shielded_amm::l1_consolidate_key(w);
        let vk = dsig_solana_wire::wprg::VkView::parse(payload).ok_or("consolidation key does not parse")?;
        let tail = vk.wprg.scratch_tail_bytes_for_tier(tier.tag());
        let proof = wire::single_slbc_proof_bytes_upper_bound(tier, vk.wprg.word_vars_for_tier(tier.tag()), vk.row_vars());
        let size = wire::slab_stage_size(tier.tag(), 0, proof, tail).ok_or("consolidation stage exceeds Solana account limit")?;
        most = most.max(size);
    }
    Ok(most)
}

// A frozen owner may bring a proof independently of the circuits sealed at bootstrap.
// Match static digest pins first so ordinary spends/clearings/flow settlements never
// lower or initialize consolidation circuits.
fn proof_key(digest: [u8; 32]) -> Result<(&'static [u8], [u8; 32]), String> {
    use dreggference_wire::pool5::ConsolidateWidth::{Eight, Four, Two};
    use panzk_zkvm::solana_squared::shielded_amm::{
        CLEAR_KEY_SBF, FLOW_KEY_SBF, SPEND_KEY_SBF, l1_clear_key, l1_consolidate_key, l1_flow_key, l1_spend_key,
    };
    if digest == SPEND_KEY_SBF {
        return Ok(l1_spend_key());
    }
    if digest == CLEAR_KEY_SBF {
        return Ok(l1_clear_key());
    }
    if digest == FLOW_KEY_SBF {
        return Ok(l1_flow_key());
    }
    for w in [Two, Four, Eight] {
        if dsig_solana_wire::claim_run::shielded::consolidate_key(w.capacity() as u8) == Some(&digest) {
            return Ok(l1_consolidate_key(w));
        }
    }
    if digest == dsig_solana_wire::claim_run::shielded::SELF_KEY_SBF {
        let key = panzk_zkvm::solana_squared::flow_settle::l1_self_key();
        if key.1 == digest {
            return Ok(key);
        }
    }
    use panzk_zkvm::solana_squared::frozen_escape::{leg_key, note_key};
    for (payload, id) in [note_key(), leg_key()] {
        if *id == digest {
            return Ok((payload.as_slice(), digest));
        }
    }
    Err("a proof of a circuit that this node does not know".into())
}

/// Whether an account that begins with `head` is a key that the program sealed under `digest`.
fn is_sealed(head: &[u8], digest: &[u8; 32]) -> bool {
    head.len() >= wire::VK_HEADER_BYTES && head.starts_with(wire::VK_MAGIC) && head[wire::VK_PHASE] == wire::PHASE_FROZEN && head[wire::VK_DIGEST..wire::VK_PHASE] == digest[..]
}

/// The program that checks the proofs of private notes, where L1 is shown them.
pub(super) fn circuits_verifier(m: &NetworkManifest) -> Result<Option<Address>, String> {
    m.genesis_pool.as_ref().filter(|p| p.shown_to_l1).map(|p| crate::config::decode_hex_exact("exit_verifier_hex", &p.exit_verifier_hex)).transpose()
}

impl<R: L1Rpc> VaultClient<R> {
    /// Lamports for the account of `vk_words` that [`Self::seal_key`] would still make.
    pub fn key_cost(&self, vk_words: &[u64]) -> Result<u64, String> {
        let (me, payload, digest) = (self.payer()?.pubkey(), sealed(vk_words), sealed_key_digest(vk_words));
        // An account has all of its rent from the call that makes it.
        let own = self.rpc.data_prefix(&self.pda(&[wire::VK_SEED, me.as_ref(), &digest]), wire::VK_HEADER_BYTES)?.is_some_and(|h| !h.is_empty());
        let there = own || self.sealer.filter(|k| *k != me).map(|by| self.sealed_by(&by, &digest, &payload)).transpose()?.flatten().is_some();
        if there { Ok(0) } else { self.rpc.rent_exempt_minimum(wire::VK_HEADER_BYTES + payload.len()) }
    }

    /// The sealed key `payload`, a circuit's with the digest `digest`, of the slab verifier's program at `verifier`; made unless it is there.
    pub fn seal_circuit(&self, verifier: &Address, payload: &[u8], digest: &[u8; 32]) -> Result<Pubkey, String> {
        let mut keys = self.keys.lock().map_err(|_| "a thread stopped while it sealed a key")?;
        if let Some(k) = keys.get(&(*verifier, *digest)) {
            return Ok(*k);
        }
        let at = self.sealed_circuit(verifier, payload, digest)?;
        keys.insert((*verifier, *digest), at);
        Ok(at)
    }

    /// Where the key of a circuit with the digest `digest` is sealed already by the network's authority or by its sealer, and what its account begins with. Any account that has this digest in its head
    /// is as good as our own: the program wrote it there when it froze the key, over all of the bytes, and takes none after that. An address says nothing, whoever sealed chose it.
    pub(crate) fn circuit_at(&self, verifier: &Address, digest: &[u8; 32]) -> Result<Option<(Pubkey, Vec<u8>)>, String> {
        let program = Pubkey::new_from_array(*verifier);
        let by: Vec<Address> = [Some(self.authority), self.sealer.map(|k| k.to_bytes())].into_iter().flatten().collect();
        let ats: Vec<Pubkey> = by.iter().map(|by| Pubkey::find_program_address(&[wire::VK_SEED, by, digest], &program).0).collect();
        let heads = self.rpc.heads(&ats, wire::VK_HEADER_BYTES)?;
        Ok(ats.into_iter().zip(heads).find_map(|(at, a)| a.filter(|a| a.owner == program.to_bytes() && is_sealed(&a.data, digest)).map(|a| (at, a.data))))
    }

    /// The same, for whoever has [`Self::keys`] in hand.
    fn sealed_circuit(&self, verifier: &Address, payload: &[u8], digest: &[u8; 32]) -> Result<Pubkey, String> {
        let slim = |at: &Pubkey, head: &[u8]| {
            if let Err(e) = self.slim(verifier, at, head, payload.len()) {
                eprintln!("the circuit at {at} keeps the rent of its source: {e}");
            }
        };
        // It is this client's own where the authority or the sealer goes on with what it had begun, which can have stopped before the source went.
        if let Some((there, head)) = self.circuit_at(verifier, digest)? {
            slim(&there, &head);
            return Ok(there);
        }
        let (payer, program) = (self.payer()?, Pubkey::new_from_array(*verifier));
        let at = Pubkey::find_program_address(&[wire::VK_SEED, payer.pubkey().as_ref(), digest], &program).0;
        let ix = |accounts, data| Instruction { program_id: program, accounts, data };
        let own = || vec![signer(payer), rw(at)];
        let look = || Ok::<_, String>(self.rpc.data_prefix(&at, wire::VK_HEADER_BYTES)?.filter(|h| !h.is_empty()));
        let frozen = |h: &Option<Vec<u8>>| h.as_ref().and_then(|h| h.get(wire::VK_PHASE)) == Some(&wire::PHASE_FROZEN);
        let mut head = look()?;
        if !frozen(&head) {
            if head.is_none() {
                let data = [&[wire::OP_INIT_VK][..], digest, &(payload.len() as u32).to_le_bytes()].concat();
                self.send(&[ix([own(), vec![ro(SYSTEM)]].concat(), data)], &[payer], CALL_UNITS)?;
            }
            // One that is being checked has all of it.
            if head.as_ref().and_then(|h| h.get(wire::VK_PHASE)).is_none_or(|p| *p == wire::PHASE_WRITING) {
                self.write_bytes(program, at, payload)?;
            }
            // The program checks a key before it seals it, some thousands of its terms a call.
            for i in 0..MOST_CALLS as u32 {
                self.send(&[ix(own(), vec![wire::OP_FREEZE_VK])], &[payer], HEAVY_UNITS - i)?;
                head = look()?;
                if frozen(&head) {
                    break;
                }
            }
            if !frozen(&head) {
                return Err(format!("a circuit's key that is not sealed after {MOST_CALLS} calls"));
            }
        }
        let head = head.unwrap_or_default();
        if !is_sealed(&head, digest) {
            return Err(format!("the account {at} is sealed under another digest than the circuit's"));
        }
        slim(&at, &head);
        Ok(at)
    }

    /// Take the source out of the key at `at`, sealed over `whole` bytes, which begins with `head`: what the program checked the circuit's rows against is read by no proof's check, and is most of the rent,
    /// which comes back here. Nothing is sent where it is gone already or another key than this client's payer sealed it. A key serves as well with it, and a program from before this has no such call.
    fn slim(&self, program: &Address, at: &Pubkey, head: &[u8], whole: usize) -> Result<(), String> {
        let payer = self.payer()?;
        if head.get(wire::VK_WRITER..wire::VK_DIGEST) == Some(payer.pubkey().as_ref()) && head.get(wire::VK_TOTAL_LEN..wire::VK_WRITTEN) == Some(&(whole as u32).to_le_bytes()[..]) {
            let slim = Instruction { program_id: Pubkey::new_from_array(*program), accounts: vec![signer(payer), rw(*at)], data: vec![wire::OP_SLIM_VK] };
            self.send(&[slim], &[payer], HEAVY_UNITS)?;
        }
        Ok(())
    }

    /// Lamports that sealing takes for the keys that [`Self::seal_circuits`] has still to make: what stays there, and what it lends beside that until the last is sealed. One is sealed after another,
    /// and has the rent of its source back before the next.
    pub fn circuits_cost(&self, m: &NetworkManifest) -> Result<(u64, u64), String> {
        let Some(verifier) = circuits_verifier(m)? else { return Ok((0, 0)) };
        let rent = |n: usize| self.rpc.rent_exempt_minimum(wire::VK_HEADER_BYTES + n);
        let (mut stays, mut most) = (0, 0);
        for (_, k, d) in l1_circuit_keys_for(m)? {
            if self.circuit_at(&verifier, &d)?.is_none() {
                most = u64::max(most, stays + rent(k.len())?);
                stays += rent(dsig_solana_wire::slbc::drop_source(&mut k.to_vec()).ok_or("a circuit's key without its circuit")?)?;
            }
        }
        Ok((stays, most.saturating_sub(stays)))
    }

    /// Seal the keys of the circuits of private notes that nobody has sealed for this network: whoever settles finds them under the manifest's names. The payer of this client seals, and with `keep` gives
    /// up closing them, for good, so that any number of networks can count on them.
    pub fn seal_circuits(&self, m: &NetworkManifest, keep: bool) -> Result<(), String> {
        let Some(verifier) = circuits_verifier(m)? else { return Ok(()) };
        for (_, k, d) in l1_circuit_keys_for(m)? {
            let at = self.seal_circuit(&verifier, k, &d)?;
            if keep {
                // The rent of what is in a key that is kept never comes back, so its source goes before, or it is not kept.
                let head = self.rpc.data_prefix(&at, wire::VK_HEADER_BYTES)?.unwrap_or_default();
                self.slim(&verifier, &at, &head, k.len()).map_err(|e| format!("the circuit at {at} still has its source, so it is not kept: {e}"))?;
                self.keep_sealed(&verifier, &at)?;
            }
        }
        Ok(())
    }

    /// The accounts whose rent this client's payer has back when it closes them: what it sealed, the keys `words` of the batches' proofs and the circuits of private notes, and what its settlements
    /// leave. The account of a check stays for the next proof, so whoever settles has its rent there and not in its purse. What was kept ([`Self::keep_sealed`]) or sealed by somebody else is not among
    /// them, and of a vault that has a program of its own for proofs there are none here.
    pub(crate) fn rents(&self, m: &NetworkManifest, words: &[Vec<u64>]) -> Result<Vec<Rent>, String> {
        if self.clean.is_some() {
            return Ok(vec![]);
        }
        let payer = self.payer()?;
        let me = payer.pubkey();
        let sealed = |program: &Pubkey, digest: &[u8; 32]| Pubkey::find_program_address(&[wire::VK_SEED, me.as_ref(), digest], program).0;
        let vault = self.program();
        let mut all: Vec<_> = self.of_settling()?.into_iter().map(|(at, op)| ("the account of its settlements", vault, at, op)).collect();
        all.extend(words.iter().map(|w| ("a key of the batches' proofs", vault, sealed(&vault, &sealed_key_digest(w)), wire::OP_CLOSE_VK)));
        if let Some(verifier) = circuits_verifier(m)?.map(Pubkey::new_from_array) {
            all.extend(l1_circuit_keys_for(m)?.into_iter().map(|(_, _, d)| ("a circuit of private notes", verifier, sealed(&verifier, &d), wire::OP_CLOSE_VK)));
        }
        let ats: Vec<Pubkey> = all.iter().map(|a| a.2).collect();
        let mine = |head: &[u8]| head.starts_with(wire::VK_MAGIC) && head.get(wire::VK_WRITER..wire::VK_DIGEST) == Some(me.as_ref());
        let there = all.into_iter().zip(self.rpc.heads(&ats, wire::VK_DIGEST)?).filter_map(|((what, program, at, op), a)| {
            let a = a.filter(|a| a.owner == program.to_bytes() && (op != wire::OP_CLOSE_VK || mine(&a.data)))?;
            Some(Rent { what, at, lamports: a.lamports, close: Instruction { program_id: program, accounts: vec![signer(payer), rw(at)], data: vec![op] } })
        });
        Ok(there.collect())
    }

    /// Give up closing the sealed key at `at` of `program`, for good, if it is this client's payer that could. One that somebody else sealed stays as it is.
    pub fn keep_sealed(&self, program: &Address, at: &Pubkey) -> Result<(), String> {
        let payer = self.payer()?;
        if self.rpc.data_prefix(at, wire::VK_HEADER_BYTES)?.is_some_and(|h| h.get(wire::VK_WRITER..wire::VK_DIGEST) == Some(payer.pubkey().as_ref())) {
            let keep = Instruction { program_id: Pubkey::new_from_array(*program), accounts: vec![signer(payer), rw(*at)], data: vec![wire::OP_KEEP_VK] };
            self.send(&[keep], &[payer], CALL_UNITS)?;
        }
        Ok(())
    }

    /// The circuits of private notes that are sealed for this network: which, where, and who may close each. `None` is nobody.
    pub fn circuits_there(&self, m: &NetworkManifest) -> Result<Vec<(&'static str, Pubkey, Option<Pubkey>)>, String> {
        let Some(verifier) = circuits_verifier(m)? else { return Ok(vec![]) };
        let mut all = vec![];
        for (what, _, d) in l1_circuit_keys_for(m)? {
            if let Some((at, h)) = self.circuit_at(&verifier, &d)? {
                let by = Pubkey::new_from_array(bytes_at(&h, wire::VK_WRITER)?);
                all.push((what, at, (by != at).then_some(by)));
            }
        }
        Ok(all)
    }

    /// For a legacy claims vault, confirm that `width` is enabled in the manifest and its
    /// consolidation key is sealed under the network's authority or sealer so the sequencer
    /// never certifies a batch whose settler lacks it. Returns `Ok(true)` iff the key is
    /// permanently kept (`OP_KEEP_VK`, writer == account address, cannot be closed) and
    /// `Ok(false)` when sealed but still closeable.
    pub(crate) fn consolidation_key_sealed(&self, m: &NetworkManifest, width: dreggference_wire::pool5::ConsolidateWidth) -> Result<bool, String> {
        if self.clean.is_some() {
            return Ok(true);
        }
        let Some(verifier) = circuits_verifier(m)? else {
            return Ok(true);
        };
        let widths = m.genesis_pool.as_ref().map(|p| p.l1_consolidate_widths()).transpose()?.unwrap_or(&[]);
        if !widths.contains(&width) {
            let max_w = widths.last().map_or(0, |w| w.capacity());
            return Err(if max_w == 0 {
                "this network does not enable L1 note consolidation".into()
            } else {
                format!("this network enables L1 consolidation up to {max_w} inputs, not {}", width.capacity())
            });
        }
        let pin = dsig_solana_wire::claim_run::shielded::consolidate_key(width.capacity() as u8)
            .ok_or("unsupported consolidation width")?;
        if let Some((at, head)) = self.circuit_at(&verifier, pin)? {
            let kept = head.get(wire::VK_WRITER..wire::VK_DIGEST) == Some(at.as_ref());
            return Ok(kept);
        }
        Err(format!(
            "this network has not sealed the {}-input consolidation key on L1",
            width.capacity()
        ))
    }

    /// The sealed key of the circuit that `p` is of. Which one that is, is in the account's key, and all are known here.
    fn circuit_of(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        // Consolidation keys are in the bootstrap budget. A settler must never
        // have to fund a missing network key to release a certified batch.
        let digest = c.proof.vk_digest;
        if [2, 4, 8].iter().any(|&w| dsig_solana_wire::claim_run::shielded::consolidate_key(w) == Some(&digest)) {
            return self.circuit_at(&c.verifier, &digest)?.map(|(at, _)| at)
                .ok_or_else(|| "bootstrap has not sealed the consolidation key".into());
        }
        let of = proof_key(digest)?;
        self.seal_circuit(&c.verifier, of.0, &of.1)
    }

    fn stage_with_salt(&self, c: &SlabCheck) -> Result<(Pubkey, [u8; 32]), String> {
        let (by, salt) = (self.payer()?.pubkey(), salt(&c.proof));
        Ok((Pubkey::find_program_address(&[wire::STAGE_SEED, by.as_ref(), &salt], &Pubkey::new_from_array(c.verifier)).0, salt))
    }

    pub(super) fn stage(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        self.stage_with_salt(c).map(|(at, _)| at)
    }

    /// The accounts of proofs that this payer may still have there.
    pub(super) fn stages_known(&self) -> Result<Vec<(Pubkey, Address)>, String> {
        let known = self.stages.lock().map_err(|_| "a thread stopped here")?;
        Ok(known.iter().flatten().map(|(at, by)| (*at, *by)).collect())
    }

    /// Whoever settles goes on with the proofs `now`: close the accounts of all others of this payer's. Each has some 1.9 SOL of rent on Devnet, and one stays when somebody else settled the batch that it
    /// was for, or when that batch settles with others after all. Nobody reads it then, and a purse that has what one settlement lends ([`MOST_LENT`]) lacks it for the next.
    pub(super) fn begins_with(&self, now: &[SlabCheck]) -> Result<(), String> {
        let (Some(verifier), payer) = (self.verifier, self.payer()?) else { return Ok(()) };
        let lock = || self.stages.lock().map_err(|_| "a thread stopped here");
        let first = lock()?.is_none();
        if first {
            // What an earlier process left. An L1 that does not say is asked once: what this one makes it knows by itself.
            let there = self.rpc.stages(&Pubkey::new_from_array(verifier), &payer.pubkey()).unwrap_or_else(|e| {
                eprintln!("accounts of proofs that an earlier process left are not looked for: {e}");
                vec![]
            });
            *lock()? = Some(there.into_iter().map(|at| (at, verifier)).collect());
        }
        let mine = now.iter().map(|c| Ok((self.stage(c)?, c.verifier))).collect::<Result<BTreeMap<_, _>, String>>()?;
        let others: Vec<_> = self.stages_known()?.into_iter().filter(|s| !mine.contains_key(&s.0)).collect();
        for some in others.chunks(CLOSED_AT_ONCE) {
            let ats: Vec<Pubkey> = some.iter().map(|s| s.0).collect();
            let there = self.rpc.heads(&ats, 0)?;
            let close = |(at, by): &(Pubkey, Address)| Instruction { program_id: Pubkey::new_from_array(*by), accounts: vec![signer(payer), rw(*at)], data: vec![wire::OP_CLOSE_STAGE] };
            let left: Vec<Instruction> = some.iter().zip(there).filter(|(s, a)| a.as_ref().is_some_and(|a| a.owner == s.1)).map(|(s, _)| close(s)).collect();
            if !left.is_empty() {
                self.send(&left, &[payer], CALL_UNITS)?;
                eprintln!("{} accounts of proofs of other batches are closed, and their rent is back", left.len());
            }
            let mut known = lock()?;
            known.iter_mut().for_each(|k| ats.iter().for_each(|at| drop(k.remove(at))));
        }
        lock()?.get_or_insert_default().extend(mine);
        Ok(())
    }

    /// Have a proof checked beside no settlement: the account in which it is.
    pub(super) fn check_proof(&self, c: &SlabCheck) -> Result<Pubkey, String> {
        checked(&mut Direct(self), std::slice::from_ref(c))?.map(|at| at[0]).ok_or_else(|| "Solana did not take the check of a proof".into())
    }
}

/// A proof on its way through the verifier's program.
struct One<'a> {
    c: &'a SlabCheck,
    /// The sealed key of its circuit, and the account in which it is checked.
    key: Pubkey,
    at: Pubkey,
    /// Cached Keccak-256 of `c.proof.proof_bytes` so init does not re-hash multi-hundred-KiB proofs.
    salt: [u8; 32],
    /// What the account begins with before each call that checks, and after the last.
    heads: Option<Vec<Vec<u8>>>,
    /// How many calls that check went out before.
    asked: u32,
}

impl One<'_> {
    /// What can go out together next, from wherever the account is; nothing when the proof is checked.
    fn next<R: L1Rpc>(&mut self, by: &impl By<R>, chunk: usize) -> Result<Vec<Call>, String> {
        let (p, at, key, payer) = (&self.c.proof, self.at, self.key, by.l1().payer()?.pubkey());
        let ix = |accounts: Vec<AccountMeta>, data: Vec<u8>| Instruction { program_id: Pubkey::new_from_array(self.c.verifier), accounts, data };
        let own = || vec![AccountMeta::new(payer, true), rw(at)];
        // Each step by which the account grows has another number, so that no two transactions are one.
        let grows = |i: usize| ix(own(), [&[wire::OP_WRITE_STAGE][..], &(i as u32).to_le_bytes()].concat());
        let Some(h) = by.head(&at, wire::STAGE_STATE_OFF)? else {
            let data = [&[wire::OP_INIT_STAGE][..], &self.salt, &p.statements_root, &p.batch_count.to_le_bytes(), &[p.security_tier], &(p.proof_bytes.len() as u32).to_le_bytes()].concat();
            let made = ix(vec![AccountMeta::new(payer, true), ro(key), rw(at), ro(SYSTEM)], data);
            // It grows for all of the proof's bytes at the least, and for more a step does nothing.
            let steps = 1..(p.proof_bytes.len() / wire::MAX_RESIZE_STEP + 1).min(STEPS_WITH_IT);
            return Ok(vec![Call::new(std::iter::once(made).chain(steps.map(grows)).collect(), CALL_UNITS)]);
        };
        match h[wire::STAGE_PHASE] {
            wire::PHASE_VERIFIED => Ok(vec![]),
            wire::PHASE_WRITING => {
                let size = wire::slab_stage_size(h[wire::STAGE_TIER], h[wire::STAGE_LAYOUT], p.proof_bytes.len(), wire::stage_tail_len(&h)).ok_or("a stage of no size")?;
                let has = by.head(&at, size)?.ok_or("the account of a proof is gone")?;
                if has.len() < size {
                    // It has its whole size before the first piece.
                    let steps: Vec<Instruction> = (has.len() / wire::MAX_RESIZE_STEP..size.div_ceil(wire::MAX_RESIZE_STEP)).map(grows).collect();
                    return Ok(steps.chunks(STAGE_STEPS).map(|s| Call::new(s.to_vec(), CALL_UNITS)).collect());
                }
                let from = wire::stage_payload_off_for_tier(p.security_tier).ok_or("a proof of no tier")?;
                let written = u32::from_le_bytes(bytes_at(&h, wire::STAGE_WRITTEN)?) as usize;
                let last = p.proof_bytes.chunks(chunk).count() - 1;
                let missing = p.proof_bytes.chunks(chunk).enumerate().filter(|(i, piece)| has[from + i * chunk..][..piece.len()] != **piece || *i == last && written < p.proof_bytes.len());
                let pieces: Vec<Call> = missing
                    .map(|(i, piece)| {
                        let mut data = Vec::with_capacity(5 + piece.len());
                        data.push(wire::OP_WRITE_STAGE);
                        data.extend_from_slice(&((i * chunk) as u32).to_le_bytes());
                        data.extend_from_slice(piece);
                        Call::new(vec![ix(own(), data)], WRITE_UNITS)
                    })
                    .collect();
                Ok(if pieces.is_empty() { vec![Call::new(vec![ix(vec![AccountMeta::new(payer, true), ro(key), rw(at)], vec![wire::OP_FREEZE_STAGE])], HEAVY_UNITS)] } else { pieces })
            }
            _ => {
                if self.heads.is_none() {
                    let payload = proof_key(p.vk_digest)?.0;
                    self.heads = Some(counted_cranks(payload, p, COUNTED.into()).map_err(|e| format!("a proof that does not check: {e}"))?);
                }
                let heads = self.heads.as_ref().expect("just made");
                // Where it is not among them, the next call says.
                let left = heads.iter().rposition(|x| **x == h[wire::STAGE_TIER..wire::STAGE_STATE_OFF]).map_or(1, |n| heads.len() - 1 - n);
                let crank = || ix(vec![ro(key), rw(at)], [&[wire::OP_VERIFY_CRANK, u8::MAX][..], &COUNTED.to_le_bytes()].concat());
                // Each asks for other units than any other of this account, or L1 would take two for one transaction.
                self.asked += left as u32;
                let asked = self.asked;
                Ok((0..left as u32).map(|i| Call::new(vec![crank()], HEAVY_UNITS - (asked - i) % 20_000)).collect())
            }
        }
    }
}

const LEGACY_WRITE: usize = 900;

/// Only retry size or version errors. A program refusal is final.
pub(super) fn packet_refused(reason: &str) -> bool {
    let lower = reason.to_ascii_lowercase();
    if lower.contains("custom program error") || lower.contains("error processing instruction") {
        return false;
    }
    ["too large", "too big", "transaction size", "unsupported transaction version", "unsupported version",
        "v1 unsupported", "transaction version (1) is not supported", "version 1 is not supported"]
        .iter().any(|s| lower.contains(s))
}

#[test]
fn only_a_packet_refusal_retries_the_proof_at_legacy_size() {
    assert!(packet_refused("Transaction too large for legacy RPC"));
    assert!(packet_refused("Transaction version (1) is not supported"));
    assert!(!packet_refused("Error processing Instruction 0: account data too large"));
    assert!(!packet_refused("blockhash expired"));
    assert!(!packet_refused("insufficient funds"));
}

/// Have the proofs checked, from wherever their accounts are: whether they are, and where. What can go out together does, of each and of all of them: the pieces, which the program takes in any order, and
/// then the calls that check, of which each goes on from the one before and it is known here how many it takes. So any number of proofs take some blocks, and not some for each of them, nor one for each
/// of its hundred transactions, while every later batch waits.
fn checked<R: L1Rpc>(by: &mut (impl By<R> + Sync), all: &[SlabCheck]) -> Result<Option<Vec<Pubkey>>, String> {
    let mut all = all
        .iter()
        .map(|c| {
            let (at, salt) = by.l1().stage_with_salt(c)?;
            Ok(One { c, key: by.l1().circuit_of(c)?, at, salt, heads: None, asked: 0 })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut chunk = CHUNK;
    for _ in 0..MOST_CALLS {
        // Each reads its account, and one of them is reckoned with here before its check. None waits for another's answer.
        let (seen, mut calls) = (&*by, vec![]);
        let next: Vec<Result<Vec<Call>, String>> = std::thread::scope(|s| {
            let work: Vec<_> = all.iter_mut().map(|one| s.spawn(move || one.next(seen, chunk))).collect();
            work.into_iter().map(|w| w.join().unwrap_or_else(|_| Err("a thread that looked after a proof panicked".into()))).collect()
        });
        for some in next {
            calls.extend(some?);
        }
        if calls.is_empty() {
            return Ok(Some(all.iter().map(|one| one.at).collect()));
        }
        // A packet-size refusal may follow successful writes. Recompute
        // holes from the stage accounts before sending legacy-sized pieces.
        let wide = chunk == CHUNK && calls.iter().any(|c| c.instructions.iter().any(|i|
            i.data.first() == Some(&wire::OP_WRITE_STAGE) && i.data.len() > 5 + LEGACY_WRITE));
        match by.send_all(&calls) {
            Ok(true) => {}
            Ok(false) if wide && by.refused_size() => chunk = LEGACY_WRITE,
            Err(e) if wide && packet_refused(&e) => chunk = LEGACY_WRITE,
            other => return other.map(|_| None),
        }
    }
    Err(format!("proofs whose check does not end after {MOST_CALLS} turns"))
}

impl<R: L1Rpc> Settling<'_, R> {
    /// The first of `checks`, which nobody has read yet, that go through the program together: their accounts, or `None` where L1 did not take one. One does always, for that much every settler has
    /// ([`MOST_LENT`]), and as many more as this one has the rent of now.
    pub(super) fn checked(&mut self, checks: &[SlabCheck]) -> Result<Option<Vec<Pubkey>>, String> {
        let l1 = self.l1;
        let ats = checks.iter().map(|c| l1.stage(c)).collect::<Result<Vec<_>, _>>()?;
        // What an earlier attempt lent for some of them is there already.
        let lent = l1.rpc.heads(&ats, 0)?.iter().flatten().count() as u64;
        let has = l1.balance(&l1.payer()?.pubkey().to_bytes())?.saturating_sub(SETTLING_FEES);
        let n = lent + has / l1.rpc.rent_exempt_minimum(l1.notes_room())?.max(1);
        checked(self, &checks[..checks.len().min(n.max(1) as usize)])
    }

    /// Close those of `checks` that are there, which the claims' account has read. An attempt can have stopped before it did, and whoever has no more than every settler has would lack their rent for the
    /// next. What comes of it is seen by those.
    pub(super) fn close(&mut self, checks: &[SlabCheck]) {
        let Ok(payer) = self.l1.payer() else { return };
        let stages: Vec<(Pubkey, Address)> = checks.iter().filter_map(|c| Some((self.l1.stage(c).ok()?, c.verifier))).collect();
        if stages.is_empty() {
            return;
        }
        let ats: Vec<Pubkey> = stages.iter().map(|(at, _)| *at).collect();
        let there = self.l1.rpc.heads(&ats, 0).unwrap_or_default();
        let left: Vec<Instruction> = stages
            .into_iter()
            .zip(there)
            .filter(|(_, a)| a.is_some())
            .map(|((at, verifier), _)| Instruction { program_id: Pubkey::new_from_array(verifier), accounts: vec![signer(payer), rw(at)], data: vec![wire::OP_CLOSE_STAGE] })
            .collect();
        for some in left.chunks(CLOSED_AT_ONCE) {
            let _ = self.sent_all(&[Call::new(some.to_vec(), CALL_UNITS)], false);
        }
    }

    /// The instructions that close the finished checks: their rent goes back to who paid it.
    pub(super) fn unchecked(&self, checks: &[SlabCheck]) -> Result<Vec<Instruction>, String> {
        let payer = self.l1.payer()?;
        let close = |c: &SlabCheck| Ok(Instruction { program_id: Pubkey::new_from_array(c.verifier), accounts: vec![signer(payer), rw(self.l1.stage(c)?)], data: vec![wire::OP_CLOSE_STAGE] });
        checks.iter().map(close).collect()
    }
}


#[test]
fn consolidation_stages_fit_the_settlers_rent() {
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use dreggference_wire::pool5::ConsolidateWidth::{Eight, Four, Two};
    use dsig_solana_wire::pcs::SolanaSecurityTier::{Everyday80, Standard128};

    let tmp = tempfile::tempdir().unwrap();
    let mut m = generate_cluster_configs(&KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 0, custody: false, ..KeygenOptions::new(tmp.path().join("net"))
    }).unwrap().manifest;

    for (profile_name, tier) in [("everyday80", Everyday80), ("standard128", Standard128)] {
        m.profile = profile_name.into();
        for max_w in [0u8, 2, 4, 8] {
            m.genesis_pool.as_mut().unwrap().l1_consolidate_max_width = max_w;
            let room = notes_room_for(&m).unwrap();
            let keys = l1_circuit_keys_for(&m).unwrap();
            let expected_keys = 3 + match max_w { 0 => 0, 2 => 1, 4 => 2, _ => 3 };
            assert_eq!(keys.len(), expected_keys);
            if max_w == 0 {
                assert_eq!(room, MOST_OF_NOTES, "legacy manifests without opt-in keep 720 KiB");
            }
            if tier == Everyday80 && max_w == 2 {
                assert_eq!(room, MOST_OF_NOTES, "Everyday80 width-2 fits the baseline 720 KiB");
            }
            if tier == Everyday80 && max_w == 8 {
                assert!(room < 1_750_000, "Everyday80 width-8 stage room stays well below 2 MiB: {room}");
            }
            for w in [Two, Four, Eight] {
                if (w.capacity() as u8) <= max_w {
                    let (payload, _) = panzk_zkvm::solana_squared::shielded_amm::l1_consolidate_key(w);
                    let vk = dsig_solana_wire::wprg::VkView::parse(payload).unwrap();
                    let tail = vk.wprg.scratch_tail_bytes_for_tier(tier.tag());
                    let proof = wire::single_slbc_proof_bytes_upper_bound(tier, vk.wprg.word_vars_for_tier(tier.tag()), vk.row_vars());
                    let size = wire::slab_stage_size(tier.tag(), 0, proof, tail).unwrap();
                    println!("stage room {profile_name} max_w={max_w} {w:?}: proof_bound={proof} tail={tail} stage={size} room={room}");
                    assert!(size <= room, "{profile_name} {w:?}: {size} > {room}");
                }
            }
        }
    }
}
