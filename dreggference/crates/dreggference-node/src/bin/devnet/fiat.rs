//! Fiat escrows on chain (opcode `124`, [`dreggference_wire::fiat_escrow`]). The relay pays the
//! fees and operates the devnet notary seats; it holds no escrow state.
//!
//! * Funding (`POST /v1/fiat/escrow`): the maker sends its [`FiatEscrowSpec`] and the JoinSplit
//!   that funds it (first output the escrow note, memo hash the spec digest, both inputs'
//!   association batch). The relay records the spec (`OPEN`) and sends `121`, `103` and `BIND` in
//!   one transaction: from then on the program holds the escrow note's spend.
//! * Settlement (onion route 3): the taker sends the bank's `pqtlsn` receipt, the payment the
//!   escrow pins (`payment_terms`) and the opening of its proceeds note, which the statement's
//!   context names. As the operator of the devnet seats, the relay checks the receipt for the
//!   payment's bank name under `config.json` `fiat_trust_anchors_der_b64` and its response
//!   against the payment ([`verify_fiat_payment_receipt`]) and endorses, for each seat whose
//!   ML-DSA-87 signature on the statement checks, with that seat's Jorts key; then it posts the
//!   statement and releases. The program decides each step (`FiatRelease`).
//! * Reclaim (`POST /v1/fiat/reclaim`): after `terms.expiry_slot`, an escrow no seat endorsed
//!   returns to the maker.
//!
//! A seat's Jorts key is derived from its ML-DSA-87 seed file, so the seed files are the whole
//! committee; each seat's next one-time leaf is the `0600` counter file
//! `pqtlsn_notary_seat_{i}.jorts_leaf`, advanced and synced before the leaf signs.
use super::*;
use dreggference_sdk::fiat_escrow::{
    escrow_endorsement, fiat_claim_pda, fiat_escrow_pda, ix_fiat_bind, ix_fiat_endorse, ix_fiat_open,
    ix_fiat_post, ix_fiat_reclaim, ix_fiat_release, payment_terms_digest, FiatSeat,
};
use dreggference_wire::fiat_escrow::{
    fact, proceeds_note, read_statement, statement_facts, status, FiatClaim, FiatEscrow, FiatEscrowSpec, SeatPin,
    MAX_SEATS,
};
use panzk_zktls::pqtlsn_receipt::verify_signed_statement;

/// One-time leaves of each devnet seat's Jorts key (its tree has `2^10`).
const SEAT_LEAVES: usize = 1024;

/// The devnet committee the relay operates: the pinned ML-DSA-87 seats, each with a Jorts key.
pub(super) struct FiatCommittee {
    seats: Vec<FiatSeat>,
    threshold: u8,
    seat_keys: [u8; 32],
}

impl FiatCommittee {
    /// The committee of the `pqtlsn_notary_seat_{i}.key` seed files: seat `i`'s id is its ML-DSA-87
    /// pin and its Jorts key is derived from the same seed. `None` when `config.json` pins seats
    /// whose keys the relay does not hold.
    pub(super) fn load(state_dir: &Path, pinned: &PinnedPqtlsnSeats, configured: bool) -> Result<Option<Self>, String> {
        if configured {
            return Ok(None);
        }
        let mut seats = Vec::with_capacity(pinned.seat_pins.len());
        for (i, pin) in pinned.seat_pins.iter().enumerate() {
            let seed = devnet_notary_seat_seed(state_dir, i)?;
            let sk = keccak256_parts(&[b"DREGGFI/FIAT-SEAT/JORTS-SK/v1", &seed[..]]);
            let pk = keccak256_parts(&[b"DREGGFI/FIAT-SEAT/JORTS-PK/v1", &seed[..]]);
            let mut pk_seed = [0u8; 20];
            pk_seed.copy_from_slice(&pk[..20]);
            seats.push(FiatSeat::generate(*pin, sk, pk_seed, SEAT_LEAVES));
        }
        let threshold = u8::try_from(seats.len() / 2 + 1).map_err(|_| "too many seats")?;
        Ok(Some(Self { seats, threshold, seat_keys: pinned.seat_pins_digest }))
    }

    /// The pins a spec names for this committee.
    pub(super) fn pins(&self) -> [SeatPin; MAX_SEATS] {
        let mut pins = [SeatPin::NONE; MAX_SEATS];
        for (p, s) in pins.iter_mut().zip(&self.seats) {
            *p = s.pin();
        }
        pins
    }

    fn admits(&self, spec: &FiatEscrowSpec) -> bool {
        usize::from(spec.seats) == self.seats.len()
            && spec.threshold == self.threshold
            && spec.seat_keys == self.seat_keys
            && spec.pins == self.pins()
    }

    pub(super) fn status_json(&self) -> Value {
        json!({
            "threshold": self.threshold,
            "seat_keys": hex_encode(&self.seat_keys),
            "seats": self.seats.iter().map(|s| {
                let p = s.pin();
                json!({"seat": hex_encode(&p.seat), "jorts": hex_encode(&p.jorts), "height": p.height})
            }).collect::<Vec<_>>(),
        })
    }
}

/// Seat `i`'s next one-time leaf, reserved: the counter file holds the leaf after it, synced,
/// before the caller signs.
fn reserve_leaf(state_dir: &Path, i: usize) -> Result<u32, String> {
    let path = state_dir.join(format!("pqtlsn_notary_seat_{i}.jorts_leaf"));
    let next = match fs::read(&path) {
        Ok(b) => u32::from_le_bytes(b.as_slice().try_into().map_err(|_| format!("corrupt {}", path.display()))?),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => 0,
        Err(e) => return Err(format!("read {}: {e}", path.display())),
    };
    if next as usize >= SEAT_LEAVES {
        return Err(format!("seat {i} has signed with every leaf of its Jorts key"));
    }
    let tmp = path.with_extension("jorts_leaf.tmp");
    let mut f = OpenOptions::new().create(true).write(true).truncate(true).mode_0600().open(&tmp)
        .map_err(|e| format!("create {}: {e}", tmp.display()))?;
    f.write_all(&(next + 1).to_le_bytes()).and_then(|_| f.sync_all()).map_err(|e| format!("write leaf counter: {e}"))?;
    fs::rename(&tmp, &path).map_err(|e| format!("rename leaf counter: {e}"))?;
    sync_directory(state_dir)?;
    Ok(next)
}

trait Mode0600 {
    fn mode_0600(&mut self) -> &mut Self;
}

impl Mode0600 for OpenOptions {
    fn mode_0600(&mut self) -> &mut Self {
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            self.mode(0o600);
        }
        self
    }
}

/// Send `ixs` as one v1 transaction paid and signed by the relay.
fn send_v1(st: &DaemonState, ixs: &[Instruction]) -> Result<String, String> {
    let wire = signed_upload_v1(&st.relayer, ixs, get_latest_blockhash(&st.cfg.rpc_url)?)?;
    send_raw_wire_and_confirm(&st.cfg.rpc_url, &wire).map_err(|e| e.to_string())
}

fn ids(st: &DaemonState) -> (Address, [u8; 32], [u8; 32]) {
    (
        Address::from_str(&st.cfg.dreggfi_program_id).unwrap(),
        hex_decode_fixed::<32>(&st.cfg.pool_id_hex).unwrap(),
        hex_decode_fixed::<32>(&st.cfg.pool_scope_hex).unwrap(),
    )
}

fn read_escrow(st: &DaemonState, escrow: &Address) -> Result<FiatEscrow, (u16, Value)> {
    let raw = st.rpc.get_account_data(escrow)
        .map_err(|e| (502, json!({"error": format!("read fiat escrow: {e}")})))?
        .ok_or((404, json!({"error": "no fiat escrow at that address"})))?;
    let e = FiatEscrow::unpack(&raw).ok_or((502, json!({"error": "not a fiat escrow account"})))?;
    if e.pool_id != ids(st).1 {
        return Err((400, json!({"error": "fiat escrow of another pool"})));
    }
    Ok(e)
}

fn bad(e: impl std::fmt::Display) -> (u16, Value) {
    (400, json!({"error": e.to_string()}))
}

/// `POST /v1/fiat/escrow`: `{spec_b64, funding_joinsplit}`. The JoinSplit is a relay request as
/// `/v1/relay/joinsplit` takes it (with `association` and `recipient`); its first output is the
/// escrow note and its memo hash the spec's digest, with no public outflow.
pub(super) fn handle_escrow(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let spec = match body.get("spec_b64").and_then(Value::as_str).map(|b| BASE64.decode(b)) {
        Some(Ok(raw)) => match FiatEscrowSpec::decode(&raw) {
            Some(s) if s.well_formed() => s,
            _ => return bad("spec_b64 is not a well-formed FiatEscrowSpec"),
        },
        _ => return bad("missing spec_b64"),
    };
    let Some(funding_body) = body.get("funding_joinsplit").filter(|v| v.is_object()) else {
        return bad("missing funding_joinsplit");
    };
    let funding = match parse_joinsplit_request(funding_body, None, None) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let (program, pool_id, pool_scope) = ids(&state.lock().unwrap());
    let digest = spec.digest(program.as_array(), &pool_id);
    let escrow = fiat_escrow_pda(&program, &pool_id, &digest);
    {
        let st = state.lock().unwrap();
        let Some(committee) = &st.fiat_committee else {
            return (503, json!({"error": "this relay operates no notary seats"}));
        };
        if !committee.admits(&spec) {
            return bad("the spec's committee is not this relay's (GET /v1/status fiat_committee)");
        }
        if [&st.cfg.wsol, &st.cfg.usdc, &st.cfg.dregg].iter().all(|a| a.mint != Address::new_from_array(spec.terms.sell_mint).to_string()) {
            return bad("the escrow sells an asset this pool does not hold");
        }
    }
    let s = &funding.stmt;
    if funding.memo_hash != digest || s.cm_out0 != spec.escrow_note().commitment() {
        return bad("the funding JoinSplit must have the escrow note as cm_out0 and the spec digest as memo_hash");
    }
    if s.public_withdraw_amount != 0 || s.relayer_fee != 0 {
        return bad("the funding JoinSplit keeps all value shielded");
    }
    let st = match verify_before_settlement(state, &funding, funding_body, None) {
        Ok(st) => st,
        Err(e) => return e,
    };
    match st.rpc.get_account_data(&escrow) {
        Ok(None) => {
            if let Err(e) = send_v1(&st, &[ix_fiat_open(&program, &st.relayer.pubkey(), &pool_id, &spec)]) {
                return (502, json!({"error": format!("recording the escrow failed: {e}")}));
            }
        }
        Ok(Some(raw)) if FiatEscrow::unpack(&raw).is_some_and(|e| e.status == status::UNFUNDED) => {}
        Ok(Some(_)) => return (409, json!({"error": "this escrow is already funded"})),
        Err(e) => return (502, json!({"error": format!("read fiat escrow: {e}")})),
    }
    let note = spec.escrow_note().commitment();
    let fill_key = spec.fill_key;
    let bind = move |st: &DaemonState| {
        let nf = pool5_nullifier(&fill_key, &note, u64::from(st.tree.len()), &pool_scope);
        vec![ix_fiat_bind(&program, &st.relayer.pubkey(), &pool_id, &digest, &nf)]
    };
    let verified = match joinsplit_context(&st, &funding) {
        Ok(context) => context,
        Err(response) => return response,
    };
    let recheck = |st: &DaemonState| recheck_joinsplit(st, &funding, &verified);
    let (mut st, tx_sig) = match settle_joinsplit_on_l1(state, st, &funding, &[], &recheck, &bind) {
        Ok(settled) => settled,
        Err(e) => return e,
    };
    let leaf_index = st.tree.len();
    let nf = pool5_nullifier(&fill_key, &note, u64::from(leaf_index), &pool_scope);
    let snap = st.snapshot_mirror();
    let committed = (|| -> Result<(), String> {
        st.record_leaf(s.cm_out0)?;
        st.record_leaf(s.cm_out1)?;
        for spent in [s.nf0, s.nf1, nf] {
            st.mark_nullifier_spent(spent);
        }
        st.record_tx(&tx_sig, "fiat_escrow_funding");
        st.save_ledger()
    })();
    if let Err(e) = committed {
        st.restore_mirror(snap);
        let failed = mirror_error(500, Some(&tx_sig), format!("post-settlement mirror commit failed: {e}"));
        st.quarantine(failed.1.clone());
        return failed;
    }
    (200, json!({
        "funded": true,
        "escrow": escrow.to_string(),
        "spec_digest": hex_encode(&digest),
        "escrow_leaf_index": leaf_index.to_string(),
        "escrow_nullifier": hex_encode(&nf),
        "tx_signature": tx_sig,
        "explorer_url": explorer_url(&tx_sig),
    }))
}

fn payment_spec(v: &Value, total_sell: u64) -> Result<PqtlsnFiatPaymentSpec, (u16, Value)> {
    let text = |k: &str| v.get(k).and_then(Value::as_str).map(str::to_string).ok_or_else(|| bad(format!("missing payment.{k}")));
    Ok(PqtlsnFiatPaymentSpec {
        server_name: text("server_name")?,
        request_prefix: text("request_prefix")?,
        expected_status: text("expected_status")?,
        expected_reference: text("expected_reference")?,
        expected_recipient_iban_hash: text("expected_recipient_iban_hash")?,
        expected_currency: text("expected_currency")?,
        min_amount_cents: getu64_field(v, "min_amount_cents").map_err(bad)?,
        escrow_usdc_amount: total_sell,
    })
}

/// Onion route 3 (`PqtlsnFiatCoReceipt`): `{escrow, receipt_b64, payment, proceeds_owner_root,
/// proceeds_salt, recipient_descriptor_b64}`.
pub(super) fn handle_settlement(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let Some(escrow) = body.get("escrow").and_then(Value::as_str).and_then(|s| Address::from_str(s).ok()) else {
        return bad("missing escrow address");
    };
    let receipt = match body.get("receipt_b64").and_then(Value::as_str).map(|b| BASE64.decode(b)) {
        Some(Ok(r)) => r,
        _ => return bad("missing receipt_b64"),
    };
    let field32 = |k: &str| body.get(k).and_then(Value::as_str).ok_or(format!("missing {k}")).and_then(hex_decode_fixed::<32>);
    let (owner_root, salt) = match (field32("proceeds_owner_root"), body.get("proceeds_salt").and_then(Value::as_str).map(hex_decode_fixed::<24>)) {
        (Ok(o), Some(Ok(s))) => (o, s),
        _ => return bad("missing proceeds_owner_root or proceeds_salt"),
    };
    let desc = match body.get("recipient_descriptor_b64").and_then(Value::as_str).map(|b| BASE64.decode(b)) {
        Some(Ok(raw)) => match Pool5WalletDescriptor::decode(&raw) {
            Ok(d) if d.owner_root == owner_root => d,
            _ => return bad("recipient_descriptor_b64 must be the proceeds owner's descriptor"),
        },
        _ => return bad("missing recipient_descriptor_b64"),
    };
    let mut st = state.lock().unwrap();
    if st.fiat_committee.is_none() {
        return (503, json!({"error": "this relay operates no notary seats"}));
    }
    let e = match read_escrow(&st, &escrow) {
        Ok(e) => e,
        Err(r) => return r,
    };
    if e.status != status::OPEN {
        return (409, json!({"error": "the escrow is not open"}));
    }
    let payment = match payment_spec(body.get("payment").unwrap_or(&Value::Null), e.spec.terms.total_sell) {
        Ok(p) => p,
        Err(r) => return r,
    };
    if payment_terms_digest(&payment) != e.spec.payment_terms {
        return bad("payment is not the one this escrow pins");
    }
    // The seats' operator reads the response: the program checks the statement, not the bank's JSON.
    let anchors = match st.cfg.fiat_trust_anchors_der_b64.iter().map(|b| BASE64.decode(b)).collect::<Result<Vec<_>, _>>() {
        Ok(a) => a,
        Err(err) => return (500, json!({"error": format!("config.json fiat_trust_anchors_der_b64: {err}")})),
    };
    let paid = match verify_fiat_payment_receipt(
        &receipt, &st.pqtlsn_seats.seat_pins, &anchors, e.spec.not_before, e.spec.not_after, &payment,
    ) {
        Ok(p) => p,
        Err(err) => return bad(format!("pqtlsn payment receipt refused: {err:?}")),
    };
    let Some((shared, digest)) = read_statement(&paid.statement) else {
        return bad("the receipt's statement is not a shared pqtlsn statement");
    };
    let proceeds = proceeds_note(&e.spec, &owner_root, salt);
    let facts = statement_facts(&e, &shared, &proceeds.commitment());
    if facts != fact::ALL {
        return bad(format!("the statement does not release this escrow to this proceeds note (facts {facts:#04x})"));
    }
    let signers = match verify_signed_statement(&paid.statement, &st.pqtlsn_seats.seat_pins, &paid.fact.signatures) {
        Ok((_, s)) => s,
        Err(err) => return bad(format!("seat signatures: {err:?}")),
    };
    let (program, pool_id, pool_scope) = ids(&st);
    let claim = fiat_claim_pda(&program, &escrow, &digest);
    let result = (|| -> Result<String, String> {
        let mut endorsed = match st.rpc.get_account_data(&claim).map_err(|e| e.to_string())? {
            Some(raw) => FiatClaim::unpack(&raw).ok_or("not a fiat claim account")?.endorsed,
            None => {
                send_v1(&st, &[ix_fiat_post(&program, &st.relayer.pubkey(), &escrow, &shared, &owner_root, &salt)])?;
                0
            }
        };
        let committee = st.fiat_committee.as_ref().ok_or("no committee")?;
        for i in signers {
            if (endorsed.count_ones() as u8) >= committee.threshold {
                break;
            }
            if endorsed & (1 << i) != 0 {
                continue;
            }
            let seat = &committee.seats[i];
            let endorsement = escrow_endorsement(&program, &escrow, &seat.pin().seat, &shared, &digest);
            let leaf = reserve_leaf(&st.state_dir, i)?;
            let sig = seat.sign(leaf, &endorsement).ok_or("Jorts signing failed")?;
            send_v1(&st, &[ix_fiat_endorse(&program, &escrow, i as u8, &endorsement, &sig)])?;
            endorsed |= 1 << i;
        }
        send_v1(&st, &[ix_fiat_release(&program, &pool_id, &escrow, &digest)])
    })();
    let tx_sig = match result {
        Ok(sig) => sig,
        Err(err) => return (502, json!({"error": format!("on-chain fiat settlement failed: {err}")})),
    };
    if let Err(err) = native_history::refresh(&mut st) {
        let failed = mirror_error(502, Some(&tx_sig), format!("mirror refresh after release: {err}"));
        st.quarantine(failed.1.clone());
        return failed;
    }
    let cm = proceeds.commitment();
    let Some(leaf_index) = st.ledger.leaves.iter().rposition(|l| l.note_cm_hex == hex_encode(&cm)) else {
        return mirror_error(502, Some(&tx_sig), "released proceeds note missing from the mirror".into());
    };
    let mut seed = [0u8; 32];
    OsRng.fill_bytes(&mut seed);
    let delivered = seal_pool5_discovery_memo_scoped(&desc.ek_1024, &desc.dir_id, &pool_scope, &proceeds, leaf_index as u64, b"pqtlsn-fiat", &seed)
        .and_then(|memo| {
            let memo = BASE64.encode(memo);
            st.publish_delivery(&memo)?;
            st.ledger.drgdisc2_memos_b64.push(memo);
            st.record_tx(&tx_sig, "fiat_escrow_release");
            st.save_ledger()
        });
    (200, json!({
        "settled": true,
        "route": "pqtlsn_fiat_coreceipt",
        "escrow": escrow.to_string(),
        "statement_digest": hex_encode(&digest),
        "proceeds_cm": hex_encode(&cm),
        "proceeds_leaf_index": leaf_index.to_string(),
        "tx_signature": tx_sig,
        "explorer_url": explorer_url(&tx_sig),
        "delivery_error": delivered.err(),
        "commit48": hex_encode(&pqtlsn_statement_commit48(SCHEMA_PQTLSN_ORACLE_V1, &paid.statement)),
    }))
}

/// `POST /v1/fiat/reclaim`: `{escrow}`. The program returns the escrow to its maker only after
/// `terms.expiry_slot` and only if no seat endorsed.
pub(super) fn handle_reclaim(state: &Arc<Mutex<DaemonState>>, body: &Value) -> (u16, Value) {
    let Some(escrow) = body.get("escrow").and_then(Value::as_str).and_then(|s| Address::from_str(s).ok()) else {
        return bad("missing escrow address");
    };
    let mut st = state.lock().unwrap();
    if let Err(r) = read_escrow(&st, &escrow) {
        return r;
    }
    let (program, pool_id, _) = ids(&st);
    let tx_sig = match send_v1(&st, &[ix_fiat_reclaim(&program, &pool_id, &escrow)]) {
        Ok(s) => s,
        Err(e) => return (502, json!({"error": format!("reclaim refused or failed: {e}")})),
    };
    if let Err(err) = native_history::refresh(&mut st) {
        let failed = mirror_error(502, Some(&tx_sig), format!("mirror refresh after reclaim: {err}"));
        st.quarantine(failed.1.clone());
        return failed;
    }
    st.record_tx(&tx_sig, "fiat_escrow_reclaim");
    let saved = st.save_ledger();
    (200, json!({"reclaimed": true, "escrow": escrow.to_string(), "tx_signature": tx_sig, "ledger_error": saved.err()}))
}
