// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Discovery for the standard outputs of an atomic CoReceipt funding spend.
use super::*;

/// Opcode 98 appends the typed order, then the two standard outputs. Their
/// openings never leave the wallet in clear, including for an exact spend.
pub(super) struct Funding {
    pub(super) args: SpendPool5PrivateArgs,
    pair: Box<DiscoveryPair>,
}

impl Funding {
    pub(super) fn parse(
        body: &Value,
        stmt: &Pool5SpendPublic,
        terms: &ShieldedCoReceiptTerms,
        order_salt: &[u8; 24],
        maker: &Pool5WalletDescriptor,
        cfg: &DevnetConfig,
    ) -> Result<Self, String> {
        // The owner root alone does not commit to a discovery key. The order
        // commits to the nonce via its app tag, including the exact proceeds key.
        if terms.owner_root != maker.owner_root
            || terms.receive_precommit != maker.owner_root
            || maker.receive_precommit != maker.owner_root
            || terms.nonce
                != keccak256_parts(&[b"DRGPOOL5/SWAP-DESCRIPTOR/v1", order_salt, &maker.encode()])
        {
            return Err("atomic funding must bind the maker's receive descriptor".into());
        }
        if stmt.cm_out.contains(&[0; 32]) {
            return Err("atomic funding requires an order and two committed outputs".into());
        }
        if body.get("drgdisc2_memos").is_some() || body.get("expected_leaf_index").is_some() {
            return Err("atomic funding requires placement-independent discovery".into());
        }
        let memo_hash =
            hex_decode_fixed::<32>(body["memo_hash"].as_str().ok_or("missing memo_hash")?)?;
        let pair = DiscoveryPair::parse(body, LeafTree::Pool5L1, &memo_hash, Some(maker))?;
        let program = Address::from_str(&cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
        let relayer = Address::from_str(&cfg.relayer_pubkey).map_err(|e| e.to_string())?;
        let pool_id = hex_decode_fixed::<32>(&cfg.pool_id_hex)?;
        let binding = pool5_spend_binding(
            program.as_array(),
            &pool_id,
            relayer.as_array(),
            &[0; 32],
            0,
            &memo_hash,
        );
        if stmt.pub_out != 0 || stmt.pub_asset != [0; 32] || stmt.binding != binding {
            return Err(
                "private funding must bind this pool, relayer and encrypted outputs".into(),
            );
        }
        Ok(Self {
            args: SpendPool5PrivateArgs {
                pool_root: stmt.pool_root,
                nf0: stmt.nf0,
                nf1: stmt.nf1,
                cm_out: stmt.cm_out,
                pub_asset: stmt.pub_asset,
                pub_out: stmt.pub_out,
                memo_hash,
                decimals: 0,
            },
            pair,
        })
    }

    /// The change and fee frames the relay publishes on chain before the spend.
    pub(super) fn frames(&self) -> &[String] {
        &self.pair.memos
    }

    /// Under the settlement lock and rollback snapshot. Persist only with
    /// the proceeds in the same signed candidate as the four instructions.
    pub(super) fn append(
        self,
        st: &mut DaemonState,
        signature: &str,
        root: [u8; 32],
    ) -> Result<(), String> {
        let [order, change, fee] = self.args.cm_out;
        st.record_leaf(order)?;
        let (_, _, actual) =
            st.append_discovery_pair(LeafTree::Pool5L1, [change, fee], self.pair, signature)?;
        if actual != root {
            return Err("projected order root mismatch".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::{onchain_pool5_stand_in, test_daemon_state};
    use panzk_passkey::prf_custody::compute_dir_id;
    use panzk_passkey_wasm::pool5::seal_pool5_joinsplit_memo;

    #[test]
    fn atomic_swap_reopens_encrypted_funding_after_a_lost_reply() {
        for amount in [15, 0] {
            let (dir, state) = test_daemon_state();
            let mut st = state.lock().unwrap();
            let mut chain = onchain_pool5_stand_in();
            let cfg = st.cfg.clone();
            let vault = WasmPool5Vault::open([71; 32], None).unwrap();
            let maker = vault.descriptor();
            let scope = hex_decode_fixed::<32>(&cfg.pool_scope_hex).unwrap();
            let salt = [29; 24];
            let terms = ShieldedCoReceiptTerms {
                sell_mint: Address::from_str(&cfg.usdc.mint).unwrap().to_bytes(),
                buy_mint: Address::from_str(&cfg.wsol.mint).unwrap().to_bytes(),
                total_sell: 10,
                start_min_buy: 2,
                end_min_buy: 2,
                auction_start_slot: 1,
                auction_end_slot: 1,
                expiry_slot: 50,
                min_lot: 1,
                receive_precommit: maker.owner_root,
                owner_root: maker.owner_root,
                predicate_vk_digest: [0; 32],
                linked_context_digest: [0; 32],
                nonce: keccak256_parts(&[b"DRGPOOL5/SWAP-DESCRIPTOR/v1", &salt, &maker.encode()]),
            };
            let order = terms.initial_note(&[42; 32], salt).commitment();
            let notes = [
                DrgPool5Note::standard(terms.sell_mint, amount, maker.owner_root, [3; 24]),
                DrgPool5Note::standard(terms.sell_mint, 0, maker.owner_root, [4; 24]),
            ];
            let frames = [0, 1].map(|slot| {
                seal_pool5_joinsplit_memo(
                    &maker.ek_1024,
                    &maker.dir_id,
                    &scope,
                    &notes,
                    TREE_POOL5_L1,
                    slot,
                    &[slot + 5; 32],
                )
                .unwrap()
            });
            let memo_hash = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
            let body = json!({
                "memo_hash": hex_encode(&memo_hash),
                "drgdisc3_memos": frames.each_ref().map(|f| BASE64.encode(f)),
            });
            let binding = |hash: &[u8; 32]| {
                pool5_spend_binding(
                    Address::from_str(&cfg.dreggfi_program_id)
                        .unwrap()
                        .as_array(),
                    &hex_decode_fixed::<32>(&cfg.pool_id_hex).unwrap(),
                    st.relayer.pubkey().as_array(),
                    &[0; 32],
                    0,
                    hash,
                )
            };
            let stmt = Pool5SpendPublic {
                pool_root: st.tree.root(),
                pool_scope: scope,
                nf0: [7; 32],
                nf1: [8; 32],
                cm_out: [order, notes[0].commitment(), notes[1].commitment()],
                pub_asset: [0; 32],
                pub_out: 0,
                binding: binding(&memo_hash),
            };
            let parse = |b: &Value, s: &Pool5SpendPublic, m: &Pool5WalletDescriptor| {
                Funding::parse(b, s, &terms, &salt, m, &cfg)
            };
            assert!(parse(
                &body,
                &Pool5SpendPublic {
                    binding: binding(&[0; 32]),
                    ..stmt
                },
                &maker
            )
            .is_err());
            assert!(parse(&body, &Pool5SpendPublic { pub_out: 1, ..stmt }, &maker).is_err());
            let mut wrong = maker.clone();
            wrong.ek_1024 = WasmPool5Vault::open([72; 32], None)
                .unwrap()
                .descriptor()
                .ek_1024;
            wrong.dir_id = compute_dir_id(&wrong.pk_prf, &wrong.ek_1024);
            wrong.verify().unwrap();
            assert_eq!(
                parse(&body, &stmt, &wrong).err().as_deref(),
                Some("atomic funding must bind the maker's receive descriptor")
            );
            let mut altered = body.clone();
            altered["drgdisc3_memos"].as_array_mut().unwrap().swap(0, 1);
            assert!(parse(&altered, &stmt, &maker).is_err());
            let mut forged = frames.clone();
            *forged[1].last_mut().unwrap() ^= 1;
            altered["drgdisc3_memos"] = json!(forged.each_ref().map(|f| BASE64.encode(f)));
            altered["memo_hash"] = json!(hex_encode(&pool5_joinsplit_memo_hash(&[
                &forged[0], &forged[1]
            ])));
            assert!(parse(&altered, &stmt, &maker).is_err());
            let funding = parse(&body, &stmt, &maker).unwrap();
            // Old JoinSplit records in a pending ledger must remain byte-identical
            // when reserialized for the journal seal check.
            let old = format!(
                r#"{{"tx_signature":"old","memo_hash":"{}","memos":{}}}"#,
                funding.pair.memo_hash, body["drgdisc3_memos"],
            );
            let restored: DiscoveryPair = serde_json::from_str(&old).unwrap();
            assert!(!restored.atomic_swap);
            assert_eq!(serde_json::to_string(&restored).unwrap(), old);
            let ix = funding.args.encode_bytes();
            assert_eq!(ix[0], 98);
            let decoded = SpendPool5PrivateArgs::decode(&ix[1..]).unwrap();
            assert_eq!(decoded.to_public(scope, binding(&decoded.memo_hash)), stmt);

            // A concurrent append moves both actual positions. The ciphertext survives
            // unchanged, including across a crash before publication of the signed ledger.
            st.record_leaf([11; 32]).unwrap();
            chain.insert_leaf([11; 32]).unwrap();
            let mut before = st.ledger.clone();
            let (_, _, projected) = project_order(&st.tree, &stmt.cm_out).unwrap();
            funding.append(&mut st, "signed-swap", projected).unwrap();
            for cm in decoded.cm_out {
                chain.insert_leaf(cm).unwrap();
            }
            st.record_leaf([12; 32]).unwrap();
            chain.insert_leaf([12; 32]).unwrap();
            for nf in [stmt.nf0, stmt.nf1, [13; 32]] {
                st.mark_nullifier_spent(nf);
            }
            st.record_tx("signed-swap", "flash_swap_usdc_to_wsol");
            let lifetime = DepositLifetime {
                blockhash: "fixture".into(),
                last_valid_height: 150,
            };
            let pending = journal_deposit(&st, &before, lifetime).unwrap();
            for note in &notes {
                assert!(!pending.contains(&BASE64.encode(note.preimage())));
            }
            assert!(st.ledger.drgdisc2_memos_b64.is_empty());
            reconcile_pending_deposit(
                dir.path(),
                &cfg,
                &st.relayer,
                &mut before,
                &chain,
                |sig, _| {
                    assert_eq!(sig, "signed-swap");
                    Ok(DepositObservation::Status(
                        json!({"value":[{"confirmationStatus":"finalized","slot":9,"err":null}]}),
                    ))
                },
            )
            .unwrap();
            st.ledger = load_persisted_ledger_strict(dir.path()).unwrap();
            let mut onion = OnionBlindRelayerIngress::new(777);
            let rebuilt = rebuild_state_from_ledger(&cfg, &st.ledger, &mut onion).unwrap();
            check_pool5_mirror_parity(&chain, &rebuilt.tree).unwrap();
            st.tree = rebuilt.tree;
            st.clean_assoc = rebuilt.clean_assoc;
            st.spent_nullifiers = rebuilt.spent_nullifiers;
            assert!(st.check_local_inputs_unspent([stmt.nf0, stmt.nf1]).is_err());
            drop(st);
            assert_eq!(
                handle_intent_swap(&state, &json!({"change_note":null})).1["error"],
                "plaintext change_note is not accepted"
            );
            let (_, page) = handle_sync(&state, 2, 1);
            let pair = &page["drgdisc3_pairs"][0];
            assert_eq!(pair["first_leaf_index"], "2");
            assert_eq!(pair["atomic_swap"], true);
            assert_eq!(pair["tx_signature"], "signed-swap");
            assert_eq!(pair["memos"], body["drgdisc3_memos"]);
            assert_eq!(pair["memo_hash"], body["memo_hash"]);
            let cms = ["cm_out0", "cm_out1"]
                .map(|k| hex_decode_fixed::<32>(pair[k].as_str().unwrap()).unwrap());
            let paths = ["2", "3"].map(|k| parse_sync_path(&page["paths"][k]).unwrap());
            let recovered = WasmPool5Vault::open([71; 32], None)
                .unwrap()
                .scan_pool5_joinsplit_memos(
                    &scope,
                    TREE_POOL5_L1,
                    &chain.current_root(),
                    2,
                    &cms,
                    [&paths[0], &paths[1]],
                    &memo_hash,
                    [&frames[0], &frames[1]],
                )
                .unwrap();
            assert_eq!(recovered.len(), 2);
            for (slot, opened) in recovered.iter().enumerate() {
                assert_eq!(opened.leaf_idx, slot as u64 + 2);
                assert_eq!(opened.note, notes[slot]);
            }
        }
    }
}
