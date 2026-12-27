// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bridged SPL / Token-2022 tokens out of a frozen proof vault (`SolanaLift.Shown.EscapeBridged`).
//!
//! Plain bare SVM token accounts, unmade keyed accounts, and made keyed accounts (Ed25519 or
//! one-time keys) leave with their entire bridged-token balance in one `EscapeStatementV3` receipt.
//! When an account holds both SOL and a bridged token under a one-time key, [`VaultClient::way_out_all`]
//! opens a single `SSQRUN01` consent run so the last one-time key signs once across both assets.

use dsig_solana_wire::escape_item::{self as item, Account as Leaves, bridged as wire_bridged};
use dsig_solana_wire::wind_out::{ONE_TIME, SELF, SIGNER};
use panzk_zkvm::solana_squared::step::{is_l1_asset, l1_asset};

use super::*;

/// Maximum payload sent inline inside `ACCOUNT_TOKEN`/`BELOW_TOKEN`; larger openings travel via `SSQEBYTS`
/// so every transaction stays below Solana's 1,232-byte legacy packet limit.
const TOKEN_INLINE: usize = 450;

/// What a bridged-token account escape supplies beside the account opening.
#[derive(Clone, Copy, Debug)]
pub struct BridgedToken<'a> {
    pub mint: Address,
    pub decimals: u8,
    /// Output of `Ledger::bridge_opening(&dg(&mint), decimals)` against the vault's frozen state.
    pub bridge_opening: &'a [u8],
    /// Optional explicit destination token account; defaults to `to`'s canonical ATA (created if missing).
    pub destination: Option<Address>,
}

/// Summary returned by [`VaultClient::way_out_all`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WayOutReport {
    pub sol_paid: u64,
    pub token_paid: u64,
    pub units: u64,
}

/// Read `(asset, amount)` of a bridged L1 token from an opened account record, if nonzero.
pub(crate) fn token_balance(rec: &[Root; 6]) -> Option<(u64, u64)> {
    let (asset, amt) = match rec[2][0] {
        2 => (rec[2][2], rec[2][3]),
        5 | 6 if rec[5][0] == 2 => (rec[5][2], rec[5][3]),
        _ => return None,
    };
    (is_l1_asset(asset) && amt > 0).then_some((asset, amt))
}

impl<R: L1Rpc> VaultClient<R> {
    /// Return the `SSQESCAP` replay record PDA if the vault has already paid `id`.
    pub(crate) fn paid_record(&self, id: &[u8; 32]) -> Result<Option<Pubkey>, String> {
        let used = self.pda(&[b"SSQESCAP", &self.vault_address, id]);
        Ok(self.account(&used)?.is_some_and(|a| a.owner == self.program_id && a.data.starts_with(b"SSQESCAP")).then_some(used))
    }

    /// Whether the vault has paid the item `id`, of a frozen ledger's.
    pub(crate) fn has_paid(&self, id: &[u8; 32]) -> Result<bool, String> {
        Ok(self.paid_record(id)?.is_some())
    }

    /// Decimals of an initialized SPL Token or Token-2022 mint on L1.
    pub fn token_decimals(&self, mint: &Address) -> Result<u8, String> {
        Ok(self.token(mint)?.decimals)
    }

    /// Validate an explicit destination token account before signing or creating a receipt.
    pub(crate) fn validate_token_destination(&self, mint: &Address, owner: &Address, dest: &Address) -> Result<(), String> {
        let t = self.token(mint)?;
        let acc = self
            .account(&Pubkey::new_from_array(*dest))?
            .ok_or_else(|| format!("destination token account {} does not exist on L1", Pubkey::new_from_array(*dest)))?;
        if acc.owner != t.program.to_bytes() {
            return Err("destination token account is not owned by the mint's token program".into());
        }
        if acc.data.len() < 165 || &acc.data[0..32] != mint {
            return Err("destination token account is for a different mint".into());
        }
        if &acc.data[32..64] != owner {
            return Err("destination token account is not owned by the withdrawal recipient".into());
        }
        if acc.data[108] != 1 {
            return Err("destination token account is not initialized and active".into());
        }
        Ok(())
    }

    /// Ensure `owner`'s associated token account for `mint` (SPL Token or Token-2022) exists on L1.
    pub fn ensure_ata(&self, mint: &Address, owner: &Address) -> Result<u64, String> {
        let t = self.token(mint)?;
        let ata = t.ata(owner);
        if self.account(&ata)?.is_some() {
            return Ok(0);
        }
        let payer = self.payer()?;
        let accounts = vec![
            signer(payer),
            rw(ata),
            ro(Pubkey::new_from_array(*owner)),
            ro(t.mint),
            ro(SYSTEM),
            ro(t.program),
        ];
        self.send(&[Instruction { program_id: ASSOCIATED_TOKEN, accounts, data: vec![1] }], &[payer], CALL_UNITS)
    }

    /// Create and populate an `SSQRUN01` one-time consent run for `(scope, key, to)`.
    pub(super) fn open_consent_run(
        &self,
        program: Pubkey,
        scope: &Address,
        key: &Root,
        vk: &Root,
        to: &Address,
        salt: u64,
        generation: u64,
        sig: &panzk_zkvm::solana_squared::step::Signature,
    ) -> Result<(Pubkey, u64), String> {
        let payer = self.payer()?;
        let by = payer.pubkey();
        let ix = |accounts, data| Instruction { program_id: program, accounts, data };
        let run = Pubkey::find_program_address(&[RUN_SEED, scope, by.as_ref(), &salt.to_le_bytes()], &program).0;
        let le_words = |x: &[u64]| x.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let begun = item::consent_data(salt, scope, key, vk, to, sig.salt, generation);
        let mut units = self.send(&[ix(vec![signer(payer), rw(run), ro(SYSTEM)], begun)], &[payer], CALL_UNITS)?;
        let shown = sig
            .shown
            .chunks(CONSENT_SHOWN)
            .map(|some| [&[ledger_run::SHOWN, some.len() as u8][..], &le_words(some.as_flattened())].concat());
        for some in shown.chain([[&[ledger_run::KEY_PATH][..], &le_words(sig.path.as_flattened())].concat()]) {
            units += self.send(&[ix(vec![signer(payer), rw(run)], [&[item::CONSENT_ITEMS][..], &some].concat())], &[payer], HEAVY_UNITS)?;
        }
        Ok((run, units))
    }

    /// Close an `SSQRUN01` one-time consent run, logging rather than failing after payment succeeded.
    pub(super) fn close_consent_run(&self, program: Pubkey, run: Pubkey) -> u64 {
        let Ok(payer) = self.payer() else { return 0 };
        let ix = Instruction { program_id: program, accounts: vec![signer(payer), rw(run)], data: vec![item::CONSENT_CLOSE] };
        self.send(&[ix], &[payer], CALL_UNITS).unwrap_or_else(|e| {
            eprintln!("could not reclaim consent rent from {run}: {e}");
            0
        })
    }

    /// Withdraw all bridged tokens held by `w` on the vault's own ledger.
    pub fn way_out_token(&self, m: &NetworkManifest, w: &WayOut<'_>, token: &BridgedToken<'_>) -> Result<u64, String> {
        self.way_out_token_along(m, w, token, &[], &[])
    }

    /// Withdraw all bridged tokens held by `w` on the vault's ledger or 1..=3 child ledgers below.
    pub fn way_out_token_along(
        &self,
        m: &NetworkManifest,
        w: &WayOut<'_>,
        token: &BridgedToken<'_>,
        path: &[Address],
        down: &[item::Down<'_>],
    ) -> Result<u64, String> {
        self.way_out_token_with_consent(m, w, token, path, down, None)
    }

    /// Withdraw SOL and/or bridged tokens from `w` in one coordinated call.
    ///
    /// Checks `SSQESCAP` replay records before signing anything, and for one-time keys opens a single
    /// `SSQRUN01` consent run reused by both SOL and bridged-token receipts so the last key signs once.
    pub fn way_out_all(
        &self,
        m: &NetworkManifest,
        w: &WayOut<'_>,
        token: Option<&BridgedToken<'_>>,
        path: &[Address],
        down: &[item::Down<'_>],
    ) -> Result<WayOutReport, String> {
        if path.len() != down.len() || path.len() > item::MOST_BELOW {
            return Err("invalid path for this child account".into());
        }
        let scope = if path.is_empty() { self.vault_address } else { crossing::name_along(&self.vault_address, path) };
        let route = (!path.is_empty()).then(|| Below { keys: path.to_vec(), way: down.to_vec() });
        let head = self.head()?;
        if !head.can_wind_out() {
            return Err("the vault still settles: leave by an exit".into());
        }
        let rec = opened(&head.state, head.consumed, route.as_ref(), &w.key, w.opening)?;
        let mut already_paid: Option<Pubkey> = None;
        let sol_due = match amount(&rec).ok().filter(|&n| n > 0) {
            None => None,
            Some(n) => {
                let id = if route.is_some() { item::below_id(&HostKeccak256, &scope, &w.key) } else { item::account_id(&HostKeccak256, &w.key) };
                if let Some(used) = self.paid_record(&id)? {
                    already_paid = Some(used);
                    None
                } else {
                    Some(n)
                }
            }
        };
        let tok_due = match token {
            None => None,
            Some(t) => {
                let (asset, bal) = token_balance(&rec).ok_or("the account holds no bridged tokens for the requested mint")?;
                if asset != l1_asset(&dsig_solana_wire::claim_run::dg(&t.mint), t.decimals) {
                    return Err("the account holds a different asset than the requested mint and decimals".into());
                }
                if let Some(dest) = t.destination {
                    self.validate_token_destination(&t.mint, &w.to, &dest)?;
                }
                let id = if route.is_some() {
                    wire_bridged::below_token_id(&HostKeccak256, &scope, &w.key, &t.mint)
                } else {
                    wire_bridged::account_token_id(&HostKeccak256, &w.key, &t.mint)
                };
                if let Some(used) = self.paid_record(&id)? {
                    already_paid = already_paid.or(Some(used));
                    None
                } else {
                    Some((t, bal))
                }
            }
        };
        if sol_due.is_none() && tok_due.is_none() {
            if let Some(used) = already_paid {
                return Err(format!("already paid by this vault (record {used}). Nothing unpaid remains for this account."));
            }
            return Err("nothing unpaid remains for this account".into());
        }

        let programs = &self.settings()?.programs;
        let program = Pubkey::new_from_array(programs.verifier(true));
        let consent_salt = u64::from_le_bytes(crate::cli::fresh_secret()?[..8].try_into().unwrap());
        let mut shared_consent: Option<Pubkey> = None;
        let mut report = WayOutReport::default();

        // If a one-time key needs BOTH SOL and bridged tokens, sign ONCE and reuse the single SSQRUN01 run.
        if sol_due.is_some() && tok_due.is_some() {
            match &w.holder {
                Holder::OneTime(keys) => {
                    let sig = keys.sign_last(&wind_out::consent(&scope, &w.key, &w.to));
                    let (run, u) = self.open_consent_run(program, &scope, &w.key, &keys.vk(), &w.to, consent_salt, keys.generation(), &sig)?;
                    shared_consent = Some(run);
                    report.units += u;
                }
                Holder::OneTimeSigned { vk, generation, signature } => {
                    let (run, u) = self.open_consent_run(program, &scope, &w.key, vk, &w.to, consent_salt, *generation, signature)?;
                    shared_consent = Some(run);
                    report.units += u;
                }
                _ => {}
            }
        }

        let res = (|| -> Result<(), String> {
            if let Some(sol) = sol_due {
                report.units += self.way_out_along_with_consent(m, w, path, down, shared_consent)?;
                report.sol_paid = sol;
            }
            if let Some((tok, bal)) = tok_due {
                report.units += self.way_out_token_with_consent(m, w, tok, path, down, shared_consent)?;
                report.token_paid = bal;
            }
            Ok(())
        })();

        if let Some(run) = shared_consent {
            report.units += self.close_consent_run(program, run);
        }
        res.map(|()| report)
    }

    pub(super) fn way_out_token_with_consent(
        &self,
        m: &NetworkManifest,
        w: &WayOut<'_>,
        token: &BridgedToken<'_>,
        path: &[Address],
        down: &[item::Down<'_>],
        existing_consent: Option<Pubkey>,
    ) -> Result<u64, String> {
        if path.len() != down.len() || path.len() > item::MOST_BELOW {
            return Err("invalid path for this child account".into());
        }
        if token.mint == [0; 32] {
            return Err("bridged token escape requires a nonzero mint".into());
        }
        if let Some(dest) = token.destination {
            self.validate_token_destination(&token.mint, &w.to, &dest)?;
        }
        let scope = if path.is_empty() { self.vault_address } else { crossing::name_along(&self.vault_address, path) };
        let route = (!path.is_empty()).then(|| Below { keys: path.to_vec(), way: down.to_vec() });
        let below = route.as_ref();
        let programs = &self.settings()?.programs;
        let head = self.head()?;
        if !head.can_wind_out() {
            return Err("the vault still settles: leave by an exit".into());
        }
        let pins = escape_pins(m)?;
        if pins.circuit_id() != programs.escape_circuit {
            return Err("the vault pins another program for its way out than this one's circuits, or another ledger".into());
        }
        let rec = opened(&head.state, head.consumed, below, &w.key, w.opening)?;
        let (asset, balance) = token_balance(&rec).ok_or("the account holds no bridged tokens")?;
        let expected_asset = l1_asset(&dsig_solana_wire::claim_run::dg(&token.mint), token.decimals);
        if asset != expected_asset {
            return Err("the account holds a different asset than the requested mint and decimals".into());
        }
        let id = if below.is_some() {
            wire_bridged::below_token_id(&HostKeccak256, &scope, &w.key, &token.mint)
        } else {
            wire_bridged::account_token_id(&HostKeccak256, &w.key, &token.mint)
        };
        let used = self.pda(&[b"SSQESCAP", &self.vault_address, &id]);
        if self.account(&used)?.is_some_and(|a| a.owner == self.program_id && a.data.starts_with(b"SSQESCAP")) {
            return Err(format!("already paid by this vault (record {used}). An account leaves once per mint."));
        }

        let payer = self.payer()?;
        let by = payer.pubkey();
        let program = Pubkey::new_from_array(programs.verifier(true));
        let ix = |accounts, data| Instruction { program_id: program, accounts, data };
        let salt = u64::from_le_bytes(crate::cli::fresh_secret()?[..8].try_into().unwrap());
        let at = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &program).0;
        let receipt = at(&[item::ACCOUNT_SEED, by.as_ref(), &salt.to_le_bytes()]);
        let pinned = pins.to_bytes();

        let asked = |by_kind: u8| Leaves {
            by: by_kind,
            vault: &self.vault_address,
            root: &head.state,
            inbox: head.consumed,
            pins: &pinned,
            to: &w.to,
            opening: w.opening,
            unmade: w.unmade,
        };
        let counts: Vec<AccountMeta> = below
            .iter()
            .flat_map(|b| {
                let share = at(&[item::SHARE_SEED, &self.vault_address, &head.state, &id]);
                let each = (1..=b.keys.len()).map(|n| {
                    let level_name = crossing::name_along(&self.vault_address, &b.keys[..n]);
                    let count_name = wire_bridged::asset_count_name(&HostKeccak256, &level_name, &token.mint);
                    at(&[item::COUNT_SEED, &self.vault_address, &head.state, &count_name])
                });
                [share].into_iter().chain(each).map(rw).collect::<Vec<_>>()
            })
            .collect();

        let begin = |first: Option<Instruction>, by_kind: u8, shows: &[u8], auth: AccountMeta, who: &[&Keypair]| -> Result<u64, String> {
            let ask = asked(by_kind);
            let head_metas = [signer(payer), rw(receipt), ro(SYSTEM)];
            let send = |from: Pubkey, data: Vec<u8>| {
                let mut accounts = [&head_metas[..], &[ro(from), auth.clone()]].concat();
                accounts.extend(counts.iter().cloned());
                self.send(&first.iter().cloned().chain([ix(accounts, data)]).collect::<Vec<_>>(), who, HEAVY_UNITS)
            };
            let all = match below {
                Some(b) => ask.below_token_payload(&b.way, token.bridge_opening, shows),
                None => ask.token_payload(token.bridge_opening, shows),
            };
            let encode = |there: Result<&[u8], (u32, u32)>| match below {
                Some(b) => ask.below_token_data(salt, b.way.len() as u8, there),
                None => ask.token_data(salt, there),
            };
            if all.len() <= TOKEN_INLINE {
                return send(SYSTEM, encode(Ok(&all)));
            }
            self.with_escape_bytes(program, salt, &all, |from, _| {
                send(from, encode(Err((item::BUFFER_HEADER, all.len() as u32))))
            })
        };

        let mut units = 0;
        let mut owned_consent = None;
        if token.destination.is_none() {
            units += self.ensure_ata(&token.mint, &w.to)?;
        }
        let begun = match &w.holder {
            Holder::Itself(k) => {
                let who: Vec<&Keypair> = if k.pubkey() == by { vec![payer] } else { vec![payer, k] };
                begin(None, SELF, &[], AccountMeta::new_readonly(k.pubkey(), true), &who)
            }
            Holder::Signer(signature, pk) => {
                let message = wide(&wind_out::consent(&scope, &w.key, &w.to)).to_vec();
                ed25519_ix(&[(*pk, *signature, message)])
                    .and_then(|first| begin(Some(first), SIGNER, &[0], ro(SYSVAR_INSTRUCTIONS), &[payer]))
            }
            Holder::Program { kind, signature, pk, shows } => {
                if !matches!(*kind, wind_out::OWNER | wind_out::RUNS) {
                    Err("invalid program key kind".into())
                } else {
                    let message = wide(&wind_out::consent(&scope, &w.key, &w.to)).to_vec();
                    ed25519_ix(&[(*pk, *signature, message)])
                        .and_then(|first| begin(Some(first), *kind, &[&[0][..], *shows].concat(), ro(SYSVAR_INSTRUCTIONS), &[payer]))
                }
            }
            Holder::OneTime(keys) => {
                match existing_consent {
                    Some(run) => begin(None, ONE_TIME, &[], ro(run), &[payer]),
                    None => {
                        let sig = keys.sign_last(&wind_out::consent(&scope, &w.key, &w.to));
                        self.open_consent_run(program, &scope, &w.key, &keys.vk(), &w.to, salt, keys.generation(), &sig)
                            .and_then(|(run, n)| {
                                owned_consent = Some(run);
                                begin(None, ONE_TIME, &[], ro(run), &[payer]).map(|u| n + u)
                            })
                    }
                }
            }
            Holder::OneTimeSigned { vk, generation, signature } => {
                match existing_consent {
                    Some(run) => begin(None, ONE_TIME, &[], ro(run), &[payer]),
                    None => self
                        .open_consent_run(program, &scope, &w.key, vk, &w.to, salt, *generation, signature)
                        .and_then(|(run, n)| {
                            owned_consent = Some(run);
                            begin(None, ONE_TIME, &[], ro(run), &[payer]).map(|u| n + u)
                        }),
                }
            }
            _ => Err("bridged token escape supports plain, Ed25519, program and one-time key accounts".into()),
        };
        let begun_units = match begun {
            Ok(u) => u,
            Err(e) => {
                if let Some(run) = owned_consent {
                    self.close_consent_run(program, run);
                }
                return Err(e);
            }
        };
        units += begun_units;

        let paid = (|| -> Result<u64, String> {
            let written = self.account(&receipt)?.ok_or("missing withdrawal receipt")?;
            let statement = wire_bridged::statement_asset(&self.vault_address, &head.state, id, &token.mint, &w.to, token.decimals, balance).to_bytes();
            if written.owner != program.to_bytes() || written.data.get(136..392) != Some(&statement[..]) {
                return Err(format!("receipt {receipt} does not match the requested vault, state, mint, recipient and {balance} token units"));
            }
            self.escape_frozen(receipt.to_bytes(), token.destination)
        })();

        let closed = |run, result: Result<u64, String>| {
            result.unwrap_or_else(|e| {
                eprintln!("could not reclaim rent from {run}: {e}");
                0
            })
        };
        units += closed(receipt, self.send(&[ix(vec![signer(payer), rw(receipt), rw(by)], vec![item::CLOSE])], &[payer], CALL_UNITS));
        if let Some(run) = owned_consent {
            units += self.close_consent_run(program, run);
        }
        paid.map(|u| units + u)
    }
}
