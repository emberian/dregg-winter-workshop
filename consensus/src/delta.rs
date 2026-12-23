//! Agave 4.5 account differences for ordinary banks without hard-fork suffixes.
//! The caller supplies a certified bank and tick. Interpreting the signed sum
//! as individual changes requires the bounded relation assumption in
//! research/difference. An omitted key says nothing about unchanged state.
use curve25519_dalek::edwards::CompressedEdwardsY;
use dsig_solana_wire::{
    keccak::{HostKeccak256 as H, Keccak256Oracle},
    vault_order::{scope, Order, Outcome, MAGIC},
};
use serde_json::Value;
use sha2::{Digest, Sha256};

type Key = [u8; 32];
pub type Vector = [u8; 2048];
type Check<T> = Result<T, String>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Image {
    pub lamports: u64,
    pub data: Vec<u8>,
    pub executable: bool,
    pub owner: Key,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Change {
    pub key: Key,
    pub old: Option<Image>,
    pub new: Option<Image>,
}

#[derive(Debug, Clone)]
pub struct Opened {
    pub rows: Vec<Change>,
    /// Parent Clock timestamp available to transactions in this slot.
    pub now: u64,
}

pub(crate) fn fixed<const N: usize>(v: &Value) -> Check<[u8; N]> {
    let mut out = [0; N];
    hex::decode_to_slice(v.as_str().ok_or("hex field")?, &mut out)
        .map_err(|_| "invalid hex length or digits")?;
    Ok(out)
}

/// Decode large account bodies in a single pass with one output allocation.
/// Accumulate invalid digits so validation does not branch on every byte.
pub fn hex_decode(input: &str) -> Check<Vec<u8>> {
    const HEX: [u8; 256] = {
        let mut table = [0xff; 256];
        let mut i = 0;
        while i < 16 {
            if i < 10 {
                table[b'0' as usize + i] = i as u8;
            } else {
                table[b'a' as usize + i - 10] = i as u8;
                table[b'A' as usize + i - 10] = i as u8;
            }
            i += 1;
        }
        table
    };
    let (pairs, rest) = input.as_bytes().as_chunks::<2>();
    if !rest.is_empty() {
        return Err("odd hex length".into());
    }
    let mut invalid = 0u8;
    let bytes = pairs
        .iter()
        .map(|[a, b]| {
            let (hi, lo) = (HEX[*a as usize], HEX[*b as usize]);
            invalid |= hi | lo;
            hi << 4 | lo
        })
        .collect();
    if invalid > 15 {
        return Err("invalid hex digit".into());
    }
    Ok(bytes)
}

fn image_field(row: &Value, field: &str) -> Check<Option<Image>> {
    let v = row.get(field).ok_or("missing image field")?;
    if v.is_null() {
        return Ok(None);
    }
    let data = v["data"].as_str().ok_or("image data")?;
    // Agave MAX_PERMITTED_DATA_LENGTH = 10 MiB per account.
    if data.len() > 2 * 10 * 1024 * 1024 {
        return Err("oversize account".into());
    }
    Ok(Some(Image {
        lamports: v["lamports"]
            .as_u64()
            .filter(|n| *n > 0)
            .ok_or("lamports")?,
        owner: fixed(&v["owner"])?,
        executable: v["executable"].as_bool().ok_or("executable")?,
        data: hex_decode(data)?,
    }))
}

impl Image {
    /// Feed the canonical preimage in parts to avoid copying large ProgramData.
    fn vector(&self, key: &Key) -> Check<Vector> {
        if self.lamports == 0 {
            return Err("zero is represented only by absence".into());
        }
        let mut out = [0; 2048];
        blake3::Hasher::new()
            .update(&self.lamports.to_le_bytes())
            .update(&self.data)
            .update(&[u8::from(self.executable)])
            .update(&self.owner)
            .update(key)
            .finalize_xof()
            .fill(&mut out);
        Ok(out)
    }
}

/// Componentwise wrapping arithmetic in (Z/65536)^1024.
pub fn update(mut raw: Vector, rows: &[Change]) -> Check<Vector> {
    let mut previous = None;
    for row in rows {
        if previous.is_some_and(|key| key >= row.key) {
            return Err("keys must increase".into());
        }
        previous = Some(row.key);
        if row.old == row.new {
            return Err("cancelled term".into());
        }
        for (add, side) in [(false, &row.old), (true, &row.new)] {
            let Some(side) = side else { continue };
            let v = side.vector(&row.key)?;
            for (dst, src) in raw
                .as_chunks_mut::<2>()
                .0
                .iter_mut()
                .zip(v.as_chunks::<2>().0)
            {
                let x = u16::from_le_bytes(*dst);
                let y = u16::from_le_bytes(*src);
                *dst = if add {
                    x.wrapping_add(y)
                } else {
                    x.wrapping_sub(y)
                }
                .to_le_bytes();
            }
        }
    }
    Ok(raw)
}

/// Compare the computed child with the caller's bank. Neither the bank nor
/// the last tick is sourced from a sender's JSON labels.
pub fn authenticate(w: &Value, bank: Key, last: Key) -> Check<Vec<Change>> {
    let parent_raw: Vector = fixed(&w["parent_raw"])?;
    let parent_inner: Key = fixed(&w["parent_inner"])?;
    let signatures = w["signatures"].as_u64().ok_or("signatures")?;
    let rows = parse_rows(w, false)?;
    let raw = update(parent_raw, &rows)?;
    let parent = Sha256::new()
        .chain_update(parent_inner)
        .chain_update(parent_raw)
        .finalize();
    let inner = Sha256::new()
        .chain_update(parent)
        .chain_update(signatures.to_le_bytes())
        .chain_update(last)
        .finalize();
    let computed: Key = Sha256::new()
        .chain_update(inner)
        .chain_update(raw)
        .finalize()
        .into();
    if computed != bank {
        return Err("bank hash".into());
    }
    Ok(rows)
}

pub(crate) fn sysvar(s: &str) -> Key {
    let mut key = [0; 32];
    assert_eq!(bs58::decode(s).onto(&mut key).unwrap(), 32);
    key
}

fn clock(a: Option<&Image>, slot: u64) -> Option<u64> {
    let a = a?;
    if a.executable
        || a.owner != sysvar("Sysvar1111111111111111111111111111111111111")
        || a.data.len() != 40
        || a.data[..8] != slot.to_le_bytes()
    {
        return None;
    }
    i64::from_le_bytes(a.data[32..].try_into().ok()?)
        .try_into()
        .ok()
}

pub fn open_bank(w: &Value, bank: Key, last: Key, nanos: Option<u64>) -> Check<Opened> {
    check_clock(w, authenticate(w, bank, last)?, nanos)
}

/// Decode plaintext rows only AFTER bank-xof verified this exact manifest.
/// This function does no bank authentication. A row with either image
/// opaque is omitted entirely, never interpreted as a creation or deletion.
pub fn opened_projection(w: &Value, nanos: u64) -> Check<Opened> {
    check_clock(w, parse_rows(w, true)?, Some(nanos))
}

fn parse_rows(w: &Value, projection: bool) -> Check<Vec<Change>> {
    let changes = w["changes"].as_array().ok_or("changes")?;
    if changes.len() > 65536 {
        return Err("model row budget".into());
    }
    let mut rows = Vec::with_capacity(changes.len());
    let mut previous = None;
    for row in changes {
        let key = fixed(&row["key"])?;
        if previous.is_some_and(|p| p >= key) {
            return Err("keys must increase".into());
        }
        previous = Some(key);
        let mut skip = false;
        for side in ["old", "new"] {
            let v = row.get(side).ok_or("missing image field")?;
            if v.get("body").is_some() || v.get("deployment").is_some() {
                if !projection || v.get("data").is_some() {
                    return Err("opaque image".into());
                }
                skip = true;
            }
        }
        if skip {
            continue;
        }
        let old = image_field(row, "old")?;
        let new = image_field(row, "new")?;
        if old == new {
            return Err("cancelled term".into());
        }
        rows.push(Change { key, old, new });
    }
    Ok(rows)
}

fn check_clock(w: &Value, rows: Vec<Change>, nanos: Option<u64>) -> Check<Opened> {
    let slot = w["slot"].as_u64().ok_or("slot")?;
    let key = sysvar("SysvarC1ock11111111111111111111111111111111");
    let row = lookup(&rows, &key).ok_or("missing Clock")?;
    let frozen = clock(row.new.as_ref(), slot).ok_or("clock")?;
    // This receiver only handles consecutive slots.
    let now = clock(row.old.as_ref(), slot.checked_sub(1).ok_or("slot")?).ok_or("old Clock")?;
    if now == 0 || now > frozen || nanos.is_some_and(|n| n / 1_000_000_000 != frozen) {
        return Err("footer clock".into());
    }
    Ok(Opened { rows, now })
}

fn lookup<'a>(rows: &'a [Change], key: &Key) -> Option<&'a Change> {
    rows.binary_search_by_key(key, |row| row.key)
        .ok()
        .map(|i| &rows[i])
}

/// Search the Solana PDA bump space in descending order.
pub fn pda(program: Key, seeds: &[&[u8]]) -> Check<Key> {
    if seeds.len() >= 16 || seeds.iter().any(|s| s.len() > 32) {
        return Err("PDA seeds".into());
    }
    let mut prefix = Sha256::new();
    for seed in seeds {
        prefix.update(seed);
    }
    for bump in (0..=255u8).rev() {
        let key: Key = prefix
            .clone()
            .chain_update([bump])
            .chain_update(program)
            .chain_update(b"ProgramDerivedAddress")
            .finalize()
            .into();
        if CompressedEdwardsY(key).decompress().is_none() {
            return Ok(key);
        }
    }
    Err("PDA exhausted".into())
}

impl Opened {
    pub fn change(&self, key: &Key) -> Option<&Change> {
        lookup(&self.rows, key)
    }
    pub fn live(&self, key: &Key) -> Option<&Image> {
        self.change(key)?.new.as_ref()
    }

    /// The record of an independently funded order of `vault`, as the
    /// escrow's `settle` takes it. Use the deployed program's order and outcome
    /// codecs for the deadline, intent, payment direction and payee checks.
    pub fn record(
        &self,
        genesis: Key,
        program: Key,
        vault: Key,
        terms: &[u8],
        pin: Key,
    ) -> Check<[u8; 197]> {
        let domain = scope(&H, &program, &genesis, &vault);
        let order = Order::parse(&H, terms, &domain).ok_or("terms scope or order")?;
        let address = pda(program, &[MAGIC, &order.intent_id])?;
        let mut out = [0; 197];
        out[..32].copy_from_slice(&program);
        out[32..64].copy_from_slice(&genesis);
        out[64..96].copy_from_slice(&address);
        if H.keccak256(&out[..96]) != pin {
            return Err("escrow pin".into());
        }
        let marker = self
            .live(&address)
            .filter(|x| x.owner == program && !x.executable)
            .ok_or("absent, wrong owner or executable")?;
        Outcome::decode(&order, &marker.data).ok_or("outcome")?;
        out[96..].copy_from_slice(&marker.data);
        Ok(out)
    }
}

/// The vault that a captured request names. The Run10 captures and those before it are of the program before SolanaSquared's, which kept
/// one pool for each tier of its proofs, at an address derived from the tier.
pub fn vault_of(program: Key, genesis: Key, request: &Value) -> Check<Key> {
    if let Some(vault) = request.get("vault") {
        return fixed(vault);
    }
    match request["tier"].as_u64() {
        Some(tier @ (1 | 2)) => pda(program, &[b"JSP2SOL1", &genesis, &[tier as u8]]),
        _ => Err("vault or tier".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use flate2::read::GzDecoder;
    use serde_json::json;
    use std::collections::HashSet;

    fn fixtures() -> Value {
        let packed = include_bytes!("../agave/changes.json.gz");
        serde_json::from_reader(GzDecoder::new(&packed[..])).unwrap()
    }

    #[test]
    fn hex_oracle() {
        let bytes: Vec<u8> = (0..=255).collect();
        assert_eq!(hex_decode(&hex::encode(&bytes)).unwrap(), bytes);
        assert_eq!(hex_decode(&hex::encode_upper(&bytes)).unwrap(), bytes);
        for b in 0..=127u8 {
            for s in [format!("{}0", b as char), format!("0{}", b as char)] {
                assert_eq!(hex_decode(&s).ok(), hex::decode(&s).ok());
            }
        }
        for s in ["0", "é", "FF\n0"] {
            assert!(hex_decode(s).is_err());
        }
    }

    // Independent encoding, no per-term reduction. Mirrors the integer
    // sum in panzk/lean/Solana/Difference.lean before the final modulo.
    fn integer_sum(raw: Vector, rows: &[Change]) -> Vector {
        let mut support = HashSet::new();
        let mut words = [0_i64; 1024];
        for (word, pair) in words.iter_mut().zip(raw.as_chunks::<2>().0) {
            *word = i64::from(u16::from_le_bytes(*pair));
        }
        for row in rows {
            for (sign, side) in [(1, &row.new), (-1, &row.old)] {
                let Some(side) = side else { continue };
                let preimage = [
                    &side.lamports.to_le_bytes()[..],
                    &side.data,
                    &[u8::from(side.executable)],
                    &side.owner,
                    &row.key,
                ]
                .concat();
                let mut vector = [0; 2048];
                blake3::Hasher::new()
                    .update(&preimage)
                    .finalize_xof()
                    .fill(&mut vector);
                assert!(support.insert(preimage));
                for (word, pair) in words.iter_mut().zip(vector.as_chunks::<2>().0) {
                    *word += sign * i64::from(u16::from_le_bytes(*pair));
                }
            }
        }
        let mut result = [0; 2048];
        for (pair, word) in result.as_chunks_mut::<2>().0.iter_mut().zip(words) {
            *pair = (word.rem_euclid(65536) as u16).to_le_bytes();
        }
        result
    }

    #[test]
    fn audit() {
        // Use captured bank labels only as regression oracles. Certificate
        // checks and deployment assumptions belong to the receiver.
        let cases = fixtures();
        let pins: Value = serde_json::from_str(include_str!("../agave/pins.json")).unwrap();
        for (name, counts) in [
            ("fill", (11, 9, 11)),
            ("boundary", (11, 9, 11)),
            ("credit", (9, 9, 9)),
            ("rollback", (8, 8, 8)),
            ("expire", (10, 8, 10)),
            ("second", (10, 8, 10)),
        ] {
            let w = &cases[format!("{name}.json")];
            let bank = fixed(&w["bank"]).unwrap();
            let last = fixed(&w["last"]).unwrap();
            let marker = hex::decode(w["footer"]["shreds"][1][1].as_str().unwrap()).unwrap();
            let ns = u64::from_le_bytes(marker[46..54].try_into().unwrap());
            let opened = open_bank(w, bank, last, Some(ns)).unwrap();
            let rows = &opened.rows;
            assert_eq!(
                counts,
                (
                    rows.len(),
                    rows.iter().filter(|r| r.old.is_some()).count(),
                    rows.iter().filter(|r| r.new.is_some()).count()
                )
            );
            let raw = fixed(&w["parent_raw"]).unwrap();
            assert_eq!(integer_sum(raw, rows), update(raw, rows).unwrap());
            let (a, p) = match name {
                "boundary" => (&pins["boundary_anchor"], &pins["boundary_order"]),
                "rollback" => (&pins["anchor"], &pins["policy"]["fill"]),
                _ => (&pins["anchor"], &pins["policy"][name]),
            };
            let (genesis, program) = (
                fixed(&a["genesis"]).unwrap(),
                fixed(&a["program"]).unwrap(),
            );
            let outcome = opened.record(
                genesis,
                program,
                vault_of(program, genesis, p).unwrap(),
                &hex::decode(p["terms"].as_str().unwrap()).unwrap(),
                fixed(&p["pin"]).unwrap(),
            );
            if name == "rollback" {
                assert_eq!(outcome.unwrap_err(), "absent, wrong owner or executable");
            } else {
                assert_eq!(hex::encode(outcome.unwrap()), w["record"]);
            }
            if name == "boundary" {
                assert_eq!(opened.now + 1, ns / 1_000_000_000);
                assert_eq!(
                    open_bank(w, bank, last, Some(opened.now * 1_000_000_000)).unwrap_err(),
                    "footer clock"
                );
            }
        }
    }

    #[test]
    fn placement_effects() {
        // This earlier run has a separately pinned BlockId and no Votor
        // certificate. Recompute the bank from its authenticated footer.
        let pins: Value = serde_json::from_str(include_str!(
            "../../panzk/research/bank/fixtures/fill.policy.json"
        ))
        .unwrap();
        let packed = include_bytes!("../../panzk/research/bank/fixtures/fill.json.gz");
        let w: Value = serde_json::from_reader(GzDecoder::new(&packed[..])).unwrap();
        let slot = pins["slot"].as_u64().unwrap();
        assert_eq!(w["slot"], slot);
        let f = crate::footer::open(
            slot,
            u16::try_from(pins["version"].as_u64().unwrap()).unwrap(),
            fixed(&pins["block"]).unwrap(),
            &w["footer"],
        )
        .unwrap();
        let bank = open_bank(&w, f.bank, f.last, Some(f.producer_ns)).unwrap();
        let [p] = pins["routes"].as_array().unwrap().as_slice() else {
            panic!("one funded route expected")
        };
        let (genesis, program) = (
            fixed(&p["genesis"]).unwrap(),
            fixed(&p["program"]).unwrap(),
        );
        let record = bank
            .record(
                genesis,
                program,
                vault_of(program, genesis, p).unwrap(),
                &hex::decode(p["terms"].as_str().unwrap()).unwrap(),
                fixed(&p["pin"]).unwrap(),
            )
            .unwrap();
        assert_eq!(record, fixed(&w["record"]).unwrap());
        assert_eq!(record[136], 1);
        let images = bank
            .rows
            .iter()
            .flat_map(|row| row.old.iter().chain(&row.new));
        let count = images.clone().count();
        let bytes: usize = images.map(|x| 73 + x.data.len()).sum();
        let blocks = count * std::mem::size_of::<Vector>() / 64;
        assert_eq!(
            (slot, bank.rows.len(), count, bytes, blocks),
            (5, 11, 20, 326_111, 640)
        );
        for i in 0..bank.rows.len() {
            let mut missing = w.clone();
            missing["changes"].as_array_mut().unwrap().remove(i);
            assert_eq!(
                authenticate(&missing, f.bank, f.last).unwrap_err(),
                "bank hash"
            );
        }
        let leaf = H.keccak256_slices(&[b"JSP2REV1/ACCOUNT/v1", &record]);
        println!("Agave slot {slot}, {} changes, {count} images, {bytes} hash input bytes, {blocks} XOF output blocks, every single-row omission rejected, leaf {}",bank.rows.len(),hex::encode(leaf));
    }

    #[test]
    fn cancellation_and_noncanonical_absence() {
        let image = Image {
            lamports: 1,
            owner: [0; 32],
            data: vec![],
            executable: false,
        };
        let mut add = Change {
            key: [1; 32],
            old: None,
            new: Some(image.clone()),
        };
        let remove = Change {
            key: add.key,
            old: add.new.clone(),
            new: None,
        };
        let raw = [0xff; 2048];
        assert_eq!(
            update(
                update(raw, std::slice::from_ref(&add)).unwrap(),
                std::slice::from_ref(&remove)
            )
            .unwrap(),
            raw
        );
        assert_eq!(
            update(raw, &[add.clone(), remove]).unwrap_err(),
            "keys must increase"
        );
        add.old = add.new.clone();
        assert_eq!(update(raw, &[add.clone()]).unwrap_err(), "cancelled term");
        add.old = None;
        add.new = Some(Image {
            lamports: 0,
            ..image
        });
        assert_eq!(
            update(raw, &[add]).unwrap_err(),
            "zero is represented only by absence"
        );
        assert_eq!(
            image_field(&json!({}), "old").unwrap_err(),
            "missing image field"
        );
    }

    #[test]
    fn fragment_never_interprets_an_opaque_old_image_as_absence() {
        let mut cases = fixtures();
        let w = &mut cases["credit.json"];
        let marker = fixed::<197>(&w["record"]).unwrap();
        let address: Key = marker[64..96].try_into().unwrap();
        let key = hex::encode(address);
        let index = w["changes"]
            .as_array()
            .unwrap()
            .iter()
            .position(|row| row["key"] == key)
            .unwrap();
        let ns = u64::from_le_bytes(
            hex::decode(w["footer"]["shreds"][1][1].as_str().unwrap()).unwrap()[46..54]
                .try_into()
                .unwrap(),
        );
        assert!(opened_projection(w, ns).unwrap().live(&address).is_some());
        w["changes"][index]["old"]["body"] = json!([101, 1, 0]);
        assert_eq!(opened_projection(w, ns).unwrap_err(), "opaque image");
        w["changes"][index]["old"]
            .as_object_mut()
            .unwrap()
            .remove("data");
        assert!(opened_projection(w, ns).unwrap().change(&address).is_none());
        assert_eq!(
            authenticate(w, [0; 32], [0; 32]).unwrap_err(),
            "opaque image"
        );
    }

    #[test]
    fn agave_xof_checksum_and_deadline() {
        let mut bytes = [0; 2048];
        blake3::Hasher::new()
            .update(b"world!")
            .finalize_xof()
            .fill(&mut bytes);
        assert_eq!(
            blake3::hash(&bytes).as_bytes(),
            &[
                171, 53, 185, 10, 179, 49, 48, 151, 87, 43, 141, 13, 43, 152, 121, 1, 144, 7, 120,
                188, 115, 248, 214, 220, 229, 210, 175, 134, 215, 231, 18, 245
            ]
        );
        let pins: Value = serde_json::from_str(include_str!("../agave/pins.json")).unwrap();
        let program: Key = fixed(&pins["anchor"]["program"]).unwrap();
        let genesis: Key = fixed(&pins["anchor"]["genesis"]).unwrap();
        let p = &pins["policy"]["fill"];
        let pin: Key = fixed(&p["pin"]).unwrap();
        let terms = hex::decode(p["terms"].as_str().unwrap()).unwrap();
        let deadline = u64::from_be_bytes(terms[288..296].try_into().unwrap());
        let cases = fixtures();
        let w = &cases["fill.json"];
        let mut opened = open_bank(
            w,
            fixed(&w["bank"]).unwrap(),
            fixed(&w["last"]).unwrap(),
            None,
        )
        .unwrap();
        let vault = vault_of(program, genesis, p).unwrap();
        let record = opened
            .record(genesis, program, vault, &terms, pin)
            .unwrap();
        let i = opened
            .rows
            .iter()
            .position(|r| r.key == record[64..96])
            .unwrap();
        // Exercise just the projection on both sides of the boundary.
        // Mutated bytes do not open the actual bank.
        for (kind, stamp, ok) in [
            (1, deadline, true),
            (1, deadline + 1, false),
            (2, deadline, false),
            (2, deadline + 1, true),
        ] {
            let data = &mut opened.rows[i].new.as_mut().unwrap().data;
            data[40] = kind;
            data[41..49].copy_from_slice(&stamp.to_be_bytes());
            if kind == 2 {
                data[81..].fill(0)
            }
            assert_eq!(
                opened.record(genesis, program, vault, &terms, pin).is_ok(),
                ok
            );
        }
    }

    /// The record of an order that names a SolanaSquared vault, among the changes of an opened bank.
    #[test]
    fn a_vaults_order_has_its_record() {
        use dsig_solana_wire::vault_order::{Invoice, FILLED, TERMS};
        let (program, genesis, vault) = ([1; 32], [2; 32], [3; 32]);
        let domain = scope(&H, &program, &genesis, &vault);
        let invoice = Invoice {
            scope: domain,
            amount: 5_000_000,
            to: [9; 50],
            back: [8; 32],
        };
        let mut terms = [5; TERMS];
        terms[32..64].copy_from_slice(&domain);
        terms[96..128].fill(0);
        terms[144..176].fill(0);
        terms[176..192].copy_from_slice(&u128::from(invoice.amount).to_be_bytes());
        terms[192..224].copy_from_slice(&invoice.pin(&H));
        terms[256..288].copy_from_slice(&invoice.pin(&H));
        terms[288..296].copy_from_slice(&1_000u64.to_be_bytes());
        let order = Order::parse(&H, &terms, &domain).unwrap();
        let marker = pda(program, &[MAGIC, &order.intent_id]).unwrap();
        let outcome = Outcome {
            intent_id: order.intent_id,
            kind: FILLED,
            timestamp: 1_000,
            payer: [6; 32],
            payee: [7; 20],
        };
        let opened = |owner: Key| Opened {
            rows: vec![Change {
                key: marker,
                old: None,
                new: Some(Image {
                    lamports: 1,
                    data: outcome.encode().to_vec(),
                    executable: false,
                    owner,
                }),
            }],
            now: 1_000,
        };
        let pin = H.keccak256_slices(&[&program, &genesis, &marker]);
        let got = opened(program)
            .record(genesis, program, vault, &terms, pin)
            .unwrap();
        assert_eq!(
            got[..],
            [&program[..], &genesis, &marker, &outcome.encode()].concat()
        );
        let refused = |bank: Opened, genesis, vault, pin| {
            bank.record(genesis, program, vault, &terms, pin)
                .unwrap_err()
        };
        let scope_error = "terms scope or order";
        assert_eq!(refused(opened(program), genesis, [4; 32], pin), scope_error);
        assert_eq!(refused(opened(program), [4; 32], vault, pin), scope_error);
        assert_eq!(refused(opened(program), genesis, vault, [0; 32]), "escrow pin");
        assert_eq!(
            refused(opened([4; 32]), genesis, vault, pin),
            "absent, wrong owner or executable"
        );
        // A request names its vault; an old one the tier of its pool.
        let named = json!({"vault": hex::encode(vault), "tier": 1});
        assert_eq!(vault_of(program, genesis, &named).unwrap(), vault);
        let pool = |tier: u8| pda(program, &[b"JSP2SOL1", &genesis, &[tier]]).unwrap();
        for tier in [1, 2] {
            let old = vault_of(program, genesis, &json!({"tier": tier}));
            assert_eq!(old.unwrap(), pool(tier));
        }
        assert!(vault_of(program, genesis, &json!({"tier": 3})).is_err());
        assert!(vault_of(program, genesis, &json!({})).is_err());
    }
}
