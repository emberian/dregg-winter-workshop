// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pay a wallet's StepExit from the pinned custody program.
use super::*;
use dsig_solana_wire::{
    claim_run::{Reader, dg}, escape_item::rights, note_out::right_binding,
    wind_out::rights::{Authority, Quote, rights_in},
};
use panzk_zkvm::solana_squared::{
    frozen_escape::{ITEMS, statements_root}, shielded_note::{scope, words}, step::rights::frozen::CustodyNote,
};

// Stable across slots, so the same payer can find a run after an interruption.
fn right_salt(vault: &Address, state: &Address, id: &Address) -> u64 {
    let h = HostKeccak256.keccak256_slices(&[b"SSQERUNR", vault, state, id]);
    u64::from_le_bytes(h[..8].try_into().unwrap()) >> 8
}

impl<R: L1Rpc> VaultClient<R> {
    fn right_piece(&self, program: Pubkey, salt: u64, bytes: &[u8], call: impl FnOnce(Pubkey, Vec<u8>) -> Result<u64, String>) -> Result<u64, String> {
        if bytes.len() <= 2_400 {
            call(SYSTEM, [&[0][..], bytes].concat())
        } else {
            self.with_escape_bytes(program, salt, bytes, call)
        }
    }

    /// Check the openings and payee locally before renting a run or staging a
    /// proof. The holder's signer, when present, signs only the last opening.
    pub fn escape_right(&self, m: &NetworkManifest, owner: [u64; 4], to: Address, key: Option<&Keypair>, bundle: &[u8]) -> Result<u64, String> {
        let programs = &self.settings()?.programs;
        let head = self.head()?;
        if !head.can_wind_out() {
            return Err("the vault still settles, leave by an exit".into());
        }
        let pins = escape_pins(m)?;
        if pins.circuit_id() != programs.escape_circuit {
            return Err("the vault pins another escape circuit or ledger".into());
        }
        let (issuer, holder, note) = CustodyNote::read_bundle(bundle).map_err(|_| "expected a StepExit custody bundle")?;
        let state = wide(&dg(&head.state));
        let q = Quote::read(&state, head.consumed, issuer).map_err(|e| format!("no payable right at this state ({e:?})"))?;
        let (first, valuation) = rights::split(&head.state, head.consumed, issuer).map_err(|_| "missing issuer or debt record")?;
        let (id, balance) = match (key, note.as_ref()) {
            (Some(k), None) => {
                let h = q.holder(&state, head.consumed, holder, Authority::Signer(k.pubkey().as_array())).map_err(|_| "expected the signer of the whole cell")?;
                if h.owner != owner { return Err("the right belongs to a different account".into()); }
                (rights::cell_id(&HostKeccak256, &q.vk, &owner), h.balance)
            }
            (None, Some(n)) => {
                let mut r = Reader(holder);
                let pool = wind_out::account(&state, head.consumed, &mut r).map_err(|_| "missing pool account")?;
                let cell = wind_out::account(&state, head.consumed, &mut r).map_err(|_| "missing pool cell")?;
                let held = rights_in(&owner, &q.vk, &cell).map_err(|_| "expected a cell of this pool")?;
                if pool[0] != owner || !r.0.is_empty() || held < 0 || (held as u64) < q.units || held as u64 > q.debt {
                    return Err("the pool does not hold this right".into());
                }
                let s = scope(&pins.instance, &owner);
                let bind = right_binding(&self.vault_address, &s, &to, q.vk[0], q.units);
                let public = [&words(&n.anchor)[..], &words(&s), &words(&n.nullifier), &[q.vk[0], 0, 0, 0], &[q.units], &words(&bind)].concat();
                if n.proof.security_tier != pins.tier || statements_root(&public) != n.proof.statements_root {
                    return Err("the proof is for a different vault, pool, tier, right, amount or recipient".into());
                }
                (n.nullifier, held as u64)
            }
            (None, None) => return Err("a public right needs --signer-key".into()),
            (Some(_), Some(_)) => return Err("omit --signer-key for a note".into()),
        };
        crate::ops::has_room(self, &to, q.lamports)?;
        let payer = self.payer()?;
        let me = payer.pubkey();
        let program = Pubkey::new_from_array(programs.verifier(true));
        let salt = right_salt(&self.vault_address, &head.state, &id);
        let find = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &program).0;
        let run = find(&[item::ACCOUNT_SEED, me.as_ref(), &rights::run_salt(salt)]);
        let share = find(&[item::SHARE_SEED, &self.vault_address, &head.state, &id]);
        let counts = rights::counts(&HostKeccak256, &q, &owner).map(|id| find(&[item::COUNT_SEED, &self.vault_address, &head.state, &id]));
        let request = rights::Request { vault: &self.vault_address, root: &head.state, inbox: head.consumed, pins: &pins.to_bytes(), to: &to, lamports: q.lamports };
        let ix = |accounts, data| Instruction { program_id: program, accounts, data };
        let send = |accounts, data| self.send(&[ix(accounts, data)], &[payer], HEAVY_UNITS);
        let open = |src| vec![signer(payer), rw(run), ro(SYSTEM), ro(src)];
        let read = |src| vec![signer(payer), rw(run), ro(src)];
        let close = || self.send(&[ix(vec![signer(payer), rw(run), rw(me)], vec![item::CLOSE])], &[payer], CALL_UNITS);
        let mut units = 0;
        if let Some(old) = self.account(&run)?.filter(|a| !a.data.is_empty()) {
            let expected = item::statement(&self.vault_address, &head.state, id, &to, q.lamports).to_bytes();
            if old.data.get(136..392) == Some(&expected[..]) {
                let paid = self.escape_frozen(run.to_bytes(), None);
                let closed = close();
                let n = paid?;
                return Ok(n + closed.map_err(|e| eprintln!("paid, but rent remains in {run}: {e}")).unwrap_or(0));
            }
            if !old.data.starts_with(b"SSQESRUN") || old.data.get(40..72) != Some(&self.vault_address[..]) || old.data.get(512..544) != Some(&head.state[..]) {
                return Err(format!("another receipt occupies {run}"));
            }
            units += close()?;
        }
        units += self.right_piece(program, salt, first, |src, b| send(open(src), request.issue(salt, &b)))?;
        let paid = (|| -> Result<(), String> {
            units += self.right_piece(program, salt + 1, valuation, |src, b| send(read(src), rights::price(&b)))?;
            if let Some(k) = key {
                units += self.right_piece(program, salt + 2, holder, |src, b| {
                    let mut metas = open(src);
                    metas.extend([AccountMeta::new_readonly(k.pubkey(), true), ro(self.vault()), rw(share)]);
                    metas.extend(counts.map(rw));
                    let mut by = vec![payer];
                    if k.pubkey() != me { by.push(k); }
                    self.send(&[ix(metas, request.redeem(&id, None, &b))], &by, HEAVY_UNITS)
                })?;
            } else if let Some(n) = note {
                units += self.right_piece(program, salt + 2, &[holder, &n.key].concat(), |src, b| send(open(src), request.redeem(&id, Some(&n.anchor), &b)))?;
                for (i, block) in n.blocks.iter().enumerate() {
                    units += self.right_piece(program, salt + 3 + i as u64, block, |src, b| send(read(src), [&[ITEMS][..], &b].concat()))?;
                }
                let stage = self.check_proof(&crate::l1_shown::SlabCheck { verifier: pins.verifier, proof: n.proof })?;
                let mut a = vec![signer(payer), rw(run), ro(pins.verifier.into()), rw(stage), ro(self.vault()), ro(SYSTEM), rw(share)];
                a.extend(counts.map(rw));
                units += send(a, rights::certify(&q, balance))?;
            }
            units += self.escape_frozen(run.to_bytes(), None)?;
            Ok(())
        })();
        match close() {
            Ok(n) => units += n,
            Err(e) => eprintln!("rent remains in {run} after the close failed: {e}"),
        }
        paid?;
        Ok(units)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{Cli, Commands, KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
    use crate::vault_program;
    use clap::Parser;
    use panzk_zkvm::solana_squared::{
        Account, evidence::{PolytopeEscrow, VkDesc}, shielded_note::bytes,
        step::{Batch, Ledger, OwingPort, account, claims::vk_of, home_of, rights::frozen::Valuation, short},
    };

    #[test]
    fn command_names_the_holder_bundle_and_destination() {
        let key = hex::encode([7; 32]);
        let args = ["solana-squared", "escape", "--manifest", "net", "--payer-key", "payer", "--right", "bundle", "--address", &key, "--to", &key];
        let cli = Cli::try_parse_from(args).unwrap();
        assert!(matches!(cli.command, Commands::Ops(crate::ops::Ops::Escape { right: Some(_), signer_key: None, .. })));
        assert!(Cli::try_parse_from(&args[..10]).is_err());
        assert!(Cli::try_parse_from(args.into_iter().chain(["--signer-key", "key"])).is_ok());
        assert!(Cli::try_parse_from(args.into_iter().chain(["--kept", "other"])).is_err());
    }

    #[test]
    fn custody_client_pays_a_cover_bundle() {
        cover_bundle(false)
    }

    #[test]
    fn custody_client_stages_and_pays_a_cover_note() {
        cover_bundle(true)
    }

    fn cover_bundle(private: bool) {
        use dreggference_wire::pool5::DrgPool5Note;
        use panzk_zkvm::solana_squared::{
            shielded_amm::{Opening, Shielded},
            shielded_note::{Owned, ShieldedKey, WayOut, note_asset, owner_of},
        };
        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            pool: private, custody: true,
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            max_rounds: 1, max_seqs: 4, ticket_bits: 0, tickets: 0, relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &mut made.manifest;
        if let Some(p) = &mut m.genesis_pool {
            // The only L1 deposit in this fixture is the cover.
            (p.pool_lamports, p.faucet_lamports, p.proved) = (0, 0, None);
        }
        let pins = escape_pins(m).unwrap();
        let (name, program) = pinned(m, [1; 32], [0; 32], || Ok([0x5e; 32])).unwrap();
        let p = m.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, program);
        let p = p.clone();
        let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();

        if private && std::env::var_os("DSIG_SOLANA_SBF_SO").is_none() {
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
            let so = root.join("dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so");
            l.rpc.add_program(&pins.verifier, &std::fs::read(so).unwrap()).unwrap();
        }
        let signer = Keypair::new_from_array([19; 32]);
        let owner = [7, 9, 1, 3];
        let cover = PolytopeEscrow { cover: [3, 1, 4, 1], posted: 3_000_000 };
        let vk = short(&cover.bearer_vk());
        let home = home_of(&vk, None, &cover.commitment(), 0);
        let cell = OwingPort { home, kind: 0, owner };
        let debt = OwingPort { owner: home, ..cell };
        let word = |c: OwingPort, n| (c.key(), account(&c.vk(), &[n, c.owner[1], c.owner[2], c.owner[3]]));
        let mut issuer = account(&vk, &cover.bearer_state(1).unwrap());
        let Account::Vk(rec) = &mut issuer else { unreachable!() };
        rec.nonce = 1;
        let saved = private.then(|| {
            let asset = cell.asset();
            let (key, guard) = ([7; 32], [8; 32]);
            let note = Owned { note: DrgPool5Note::standard(note_asset(asset), 1, owner_of(&key, &guard), [1; 24]), key, guard };
            let k = ShieldedKey { asset, pool: wide(&[4; 4]), slack: [4096; 2], floor: 1_000, epoch_slots: 2, out: Some(WayOut::by(pins.verifier, pins.tier)) };
            let pool = Shielded::new(k, pins.instance, owner, 0)
                .shield(vec![note.note], 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
            (pool, note)
        });
        let holder = match &saved {
            None => account(&vk_of(&VkDesc::Signer(signer.pubkey().to_bytes())), &[0; 4]),
            Some((pool, _)) => account(&short(&pool.key.digest()), &pool.commitment()),
        };
        let genesis = Ledger::genesis(vec![(home, issuer), (owner, holder), word(cell, 1), word(debt, u64::MAX)], &[cell.vk()]).unwrap();
        let mut b = Batch::new(escape_pins(m).unwrap().instance, &genesis);
        b.deposit(home, cover.posted).unwrap();
        let x = cell.frozen_exit(b.ledger(), 1, Valuation::Cover(&cover)).unwrap();
        let to = [0xb0; 32];
        let spend = saved.as_ref().map(|(pool, note)| x.custody_note(&l.vault_address, pool, note, to, pins.tier, [82; 32]).unwrap());
        let bundle = x.custody_bundle(spend.as_ref()).unwrap();
        l.enqueue(clean::Kind::Deposit, bytes(&home), cover.posted, None, &[], None).unwrap();
        let frame = l.settlement_frame(bytes(&b.ledger().root()), &[], 1, None).unwrap();
        let payer = l.payer().unwrap().pubkey().to_bytes();
        l.rpc.put(&[0x81; 32], &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        l.settle_receipt([0x81; 32], &frame).unwrap();
        // Use the command's parser, files and RPC transport. The payer's
        // directory never needs the spending key of the private note.
        let command = || {
            let server = LiteSvmRpcServer::spawn(&l, "127.0.0.1:0").unwrap();
            let mut net = m.clone();
            net.l1_rpc_url = server.url.clone();
            let manifest = dir.path().join("network.toml");
            let payer_key = made.keys_dir.join("payer.key");
            let holder_key = dir.path().join("holder.key");
            let path = dir.path().join("right.bin");
            net.save(&manifest).unwrap();
            std::fs::write(&path, &bundle).unwrap();
            let (holder, recipient) = (hex::encode(bytes(&owner)), hex::encode(to));
            let mut args = vec!["solana-squared", "escape", "--manifest", manifest.to_str().unwrap(),
                "--payer-key", payer_key.to_str().unwrap(), "--address", &holder, "--to", &recipient, "--right", path.to_str().unwrap()];
            if !private {
                std::fs::write(&holder_key, [19; 32]).unwrap();
                args.extend(["--signer-key", holder_key.to_str().unwrap()]);
            }
            let Commands::Ops(ops) = Cli::try_parse_from(args).unwrap().command else { unreachable!() };
            crate::ops::run(ops)
        };
        let take = |key| l.escape_right(m, owner, to, key, &bundle);
        assert!(take(Some(&signer)).unwrap_err().contains("still settles"));
        l.warp_slots(m.wind_slots + 1).unwrap();
        if private {
            assert!(take(Some(&signer)).is_err());
            assert!(l.escape_right(m, owner, [0xee; 32], None, &bundle).unwrap_err().contains("recipient"));
            let had = l.balance(&to).unwrap();
            command().unwrap();
            l.warp_slots(1).unwrap();
            assert!(take(None).is_err());
            assert_eq!(l.balance(&to).unwrap(), had + cover.posted);
            return;
        }
        assert!(take(None).is_err());
        assert!(take(Some(l.payer().unwrap())).is_err());
        // A previous attempt paid rent for the opening and stopped before pricing.
        let root = bytes(&b.ledger().root());
        let id = rights::cell_id(&HostKeccak256, &cell.vk(), &owner);
        let salt = right_salt(&l.vault_address, &root, &id);
        let program: Pubkey = program.unwrap().into();
        let run = Pubkey::find_program_address(&[item::ACCOUNT_SEED, &payer, &rights::run_salt(salt)], &program).0;
        let ask = rights::Request { vault: &l.vault_address, root: &root, inbox: 1, pins: &escape_pins(m).unwrap().to_bytes(), to: &to, lamports: cover.posted };
        let first = rights::split(&root, 1, &x.issuer).unwrap().0;
        let me = l.payer().unwrap();
        l.right_piece(program, salt, first, |src, b| {
            let accounts = vec![super::signer(me), rw(run), ro(SYSTEM), ro(src)];
            l.send(&[Instruction { program_id: program, accounts, data: ask.issue(salt, &b) }], &[me], HEAVY_UNITS)
        }).unwrap();
        assert!(l.account(&run).unwrap().is_some());
        l.warp_slots(1).unwrap();
        let had = l.balance(&to).unwrap();
        command().unwrap();
        assert!(l.account(&run).unwrap().is_none());
        l.warp_slots(1).unwrap();
        assert!(take(Some(&signer)).is_err());
        assert_eq!(l.balance(&to).unwrap(), had + cover.posted);
    }
}
