//! Offline Ed25519 migration and staged threshold treasury spends.
use qsag_accel::sha2::sha256_tagged;
use qsag_agg::zk_hem::v2::params::Profile;
use qsag_core::belt_latch::{
    BELT_LATCH_MAX_STATE_BYTES, BeltLatch, BeltLatchError, FsBeltWal,
};
use qsag_fts::{
    COMPACT1122_CURSOR_BYTES, COMPACT1122_SIG_BYTES, FrontierDpTable, FrontierFtsProfile,
    FrontierFtsSigningKey, FsWalFtsEpochLatch, verify_compact1122_wire,
    verify_compact1122_wire_sbf,
};
use qsag_migrate::hem::relations::{
    Credential, KeySource, Lock, OwnershipError, OwnershipProof, OwnershipStatement,
    OwnershipWitness, prove_ownership, verify_ownership,
};
use qsag_quorum::hem_quorum::{
    HEM_JORTS_PK_BYTES, HEM_JORTS_SIG_BYTES, HemDynamicShamirQuorum, HemJortsPublicKey,
    HemQuorumError, verify_hem_jorts_signature_wire,
};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

const REGIME: Profile = Profile::TurboShakeJohnson400;

fn random() -> [u8; 32] {
    let mut out = [0; 32];
    qsag_asm::fill_os_random(&mut out).expect("OS entropy");
    out
}

fn committee_id(quorum: &HemDynamicShamirQuorum) -> [u8; 32] {
    let (t, n) = quorum.threshold_and_size();
    let mut bytes = vec![t as u8, n as u8];
    bytes.extend(quorum.public_key().to_bytes());
    sha256_tagged(b"Solana treasury committee v1", &bytes)
}

fn migrate(dir: &Path, domain: [u8; 32], committee: [u8; 32]) -> OwnershipStatement {
    let owner = generate_wallet(dir, "owner.pem");
    // RFC 8410 PKCS#8 wraps the RFC 8032 seed in two OCTET STRINGs.
    let der = qsag_core::wipe::SecretBuffer::new(openssl(
        dir,
        &["pkey", "-in", "owner.pem", "-outform", "DER"],
    ));
    let seed = der
        .strip_prefix(
            &[
                0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22,
                0x04, 0x20,
            ][..],
        )
        .unwrap();
    let witness = OwnershipWitness::ed25519_seed(seed.try_into().unwrap());
    drop(der);
    let statement = OwnershipStatement::derive(
        Lock::Ed25519,
        KeySource::Ed25519Seed,
        &witness,
        committee,
        domain,
        0,
    )
    .unwrap();
    assert_eq!(statement.credential, Credential::Ed25519Key(owner));
    reject_wrong_seed(&statement);
    let wire = prove_ownership(&statement, &witness, REGIME, &random())
        .unwrap()
        .to_bytes();
    assert_eq!(&wire[9..17], b"QSAGZKH2");
    let proof = OwnershipProof::from_bytes(&wire, &statement).unwrap();
    assert!(verify_ownership(&statement, REGIME, &proof));
    let mut other = statement.clone();
    other.pq_commitment[0] ^= 1;
    assert!(!verify_ownership(&other, REGIME, &proof));
    let mut registry =
        qsag_migrate::hem::registry::NullifierRegistry::create(dir.join("migration"), random())
            .unwrap();
    registry.enroll(&statement.binding()).unwrap();
    registry.finalize(&statement.binding()).unwrap();
    println!(
        "Verified Ed25519 ownership and enrolled the committee ({} proof bytes)",
        wire.len()
    );
    statement
}

fn reject_wrong_seed(statement: &OwnershipStatement) {
    let wrong = OwnershipWitness::ed25519_seed(&random());
    assert_eq!(
        prove_ownership(statement, &wrong, REGIME, &random()),
        Err(OwnershipError::WitnessMismatch)
    );
}

// Each invocation creates new keys. A private directory owns its temporary journals.
struct DemoDir(PathBuf);

impl DemoDir {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "qsag-treasury-{:016x}",
            u64::from_le_bytes(random()[..8].try_into().unwrap())
        ));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        builder.create(&path).unwrap();
        Self(path)
    }
}

impl Drop for DemoDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const COMPACT: FrontierFtsProfile = FrontierFtsProfile::Compact1122;
const MTU: usize = 1232;
// Amount, one-time public key, committee approval, one-time signature.
const APPROVAL_END: usize = 8 + 64 + HEM_JORTS_SIG_BYTES;
const SPEND_BYTES: usize = APPROVAL_END + 1122;

struct Treasury {
    domain: [u8; 32],
    vault: [u8; 32],
    committee: HemJortsPublicKey,
    next_leaf: u32,
    lamports: u64,
    credits: BTreeMap<[u8; 32], u64>,
}

impl Treasury {
    fn spend_digest(
        &self,
        recipient: &[u8; 32],
        amount: u64,
        leaf: u32,
        pk_seed: &[u8; 32],
        pk_root: &[u8; 32],
    ) -> [u8; 32] {
        let mut frame = [0u8; 32 + 32 + HEM_JORTS_PK_BYTES + 32 + 8 + 4 + 32 + 32];
        frame[0..32].copy_from_slice(&self.domain);
        frame[32..64].copy_from_slice(&self.vault);
        frame[64..64 + HEM_JORTS_PK_BYTES].copy_from_slice(&self.committee.to_bytes());
        let mut p = 64 + HEM_JORTS_PK_BYTES;
        frame[p..p + 32].copy_from_slice(recipient);
        p += 32;
        frame[p..p + 8].copy_from_slice(&amount.to_le_bytes());
        p += 8;
        frame[p..p + 4].copy_from_slice(&leaf.to_le_bytes());
        p += 4;
        frame[p..p + 32].copy_from_slice(pk_seed);
        p += 32;
        frame[p..p + 32].copy_from_slice(pk_root);
        sha256_tagged(b"Solana treasury spend v1", &frame)
    }

    /// Both authorizations cover the same transfer. Verification runs in `0 B` heap (`no_std`
    /// wire slices) before committing the debit and monotonic leaf replay counter together.
    fn execute(&mut self, recipient: &[u8; 32], bytes: &[u8]) -> Result<(), &'static str> {
        if bytes.len() != SPEND_BYTES {
            return Err("spend length");
        }
        let amount = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        let pk_seed: &[u8; 32] = bytes[8..40].try_into().unwrap();
        let pk_root: &[u8; 32] = bytes[40..72].try_into().unwrap();
        let approval_bytes: &[u8; HEM_JORTS_SIG_BYTES] =
            bytes[72..APPROVAL_END].try_into().unwrap();
        let compact_bytes: &[u8; COMPACT1122_SIG_BYTES] =
            bytes[APPROVAL_END..].try_into().unwrap();

        let leaf = u32::from_le_bytes(approval_bytes[32..36].try_into().unwrap());
        if (leaf as usize) >= qsag_quorum::hem_quorum::HEM_JORTS_MAX_LEAVES {
            return Err("committee encoding");
        }
        if leaf < self.next_leaf {
            return Err("unexpected leaf");
        }
        let digest = self.spend_digest(recipient, amount, leaf, pk_seed, pk_root);
        let committee_bytes = self.committee.to_bytes();

        let start = Instant::now();
        let Some(verified_leaf) =
            verify_hem_jorts_signature_wire(&committee_bytes, &digest, approval_bytes)
        else {
            return Err("committee signature");
        };
        debug_assert_eq!(verified_leaf, leaf);
        let jorts_us = start.elapsed().as_micros();

        let start = Instant::now();
        verify_compact1122_wire(pk_seed, pk_root, &digest, compact_bytes)
            .map_err(|_| "compact signature")?;
        let compact_us = start.elapsed().as_micros();
        let start_sbf = Instant::now();
        verify_compact1122_wire_sbf(pk_seed, pk_root, &digest, compact_bytes)
            .map_err(|_| "compact signature")?;
        let compact_sbf_us = start_sbf.elapsed().as_micros();

        if *recipient == self.vault {
            return Err("self transfer");
        }
        let credit = self
            .credits
            .get(recipient)
            .copied()
            .unwrap_or(0)
            .checked_add(amount)
            .ok_or("recipient overflow")?;
        let balance = self
            .lamports
            .checked_sub(amount)
            .ok_or("insufficient balance")?;
        self.next_leaf = leaf.checked_add(1).ok_or("exhausted")?;
        self.lamports = balance;
        // Map keys already present in `credits` update in place (`0 B` allocation); reserve
        // `credits` outside the cryptographic verifier path above.
        self.credits.insert(*recipient, credit);
        println!(
            "Leaf {} debited {amount} lamports, balance {balance}. Verification (0 B heap): Jorts {jorts_us} µs, Compact1122 SIMD {compact_us} µs (scalar SBF {compact_sbf_us} µs)",
            verified_leaf
        );
        Ok(())
    }
}

fn authorize(
    dir: &Path,
    quorum: &mut HemDynamicShamirQuorum,
    latch: &mut BeltLatch<FsBeltWal>,
    treasury: &Treasury,
    recipient: &[u8; 32],
    amount: u64,
    table: &FrontierDpTable,
) -> Vec<u8> {
    let index = u32::try_from(quorum.high_water_leaf()).unwrap();
    let key = FrontierFtsSigningKey::keygen(
        COMPACT,
        random(),
        random(),
        random(),
        true,
        &qsag_accel::CpuReferenceBackend::new(),
    );
    let wal = FsWalFtsEpochLatch::create(
        dir.join(format!("compact-{index}")),
        key.wal_key(),
        random(),
    )
    .unwrap();
    let mut key = key.attach_wal(Box::new(wal)).unwrap();
    let pk_root: &[u8; 32] = key.pk.root.as_slice().try_into().unwrap();
    let digest = treasury.spend_digest(recipient, amount, index, &key.pk.pk_seed, pk_root);
    let (t, n) = quorum.threshold_and_size();
    let signers: Vec<_> = (0..t).map(|i| (i + index as usize) % n).collect();
    let ackers: Vec<_> = (0..n).collect();
    assert!(matches!(
        quorum.reserve_leaf(&signers[..t - 1], &ackers, &digest),
        Err(HemQuorumError::NotEnoughSigners { .. })
    ));
    // Reserve the coordinator's leaf on disk before opening either signature.
    latch
        .bind_consensus_slot(index.into(), &digest, &random(), &[])
        .unwrap();
    let (used, approval) = quorum.sign_quorum(&signers, &ackers, &digest).unwrap();
    assert_eq!(used, u64::from(index));
    assert_eq!(
        latch.bind_consensus_slot(used, &digest, &random(), &[]),
        Err(BeltLatchError::EpochConsumed)
    );
    let signature = key
        .sign(table, &digest, &random())
        .unwrap()
        .to_bytes(COMPACT);
    assert_eq!(signature.len(), 1122);
    let mut bytes = amount.to_le_bytes().to_vec();
    bytes.extend(key.pk.pk_seed);
    bytes.extend(&key.pk.root);
    bytes.extend(approval.to_bytes());
    bytes.extend(signature);
    assert_eq!(bytes.len(), SPEND_BYTES);
    bytes
}

// OpenSSL generates the legacy wallet and signs each ordinary fee-payer message.
fn openssl(dir: &Path, args: &[&str]) -> Vec<u8> {
    let output = Command::new("openssl")
        .current_dir(dir)
        .args(args)
        .output()
        .expect("OpenSSL 3 or later");
    assert!(
        output.status.success(),
        "openssl: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn generate_wallet(dir: &Path, name: &str) -> [u8; 32] {
    openssl(dir, &["genpkey", "-algorithm", "ED25519", "-out", name]);
    let der = openssl(dir, &["pkey", "-in", name, "-pubout", "-outform", "DER"]);
    // RFC 8410 SubjectPublicKeyInfo, id-Ed25519 and a 32-byte public key.
    der.strip_prefix(
        &[
            0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0,
        ][..],
    )
    .unwrap()
    .try_into()
    .unwrap()
}

struct PacketWriter<'a> {
    dir: &'a Path,
    // Legacy account key order: signer, three writable accounts, read-only program.
    accounts: [[u8; 32]; 5],
    blockhash: [u8; 32],
}

impl<'a> PacketWriter<'a> {
    fn new(dir: &'a Path, vault: [u8; 32], recipient: [u8; 32], program: [u8; 32]) -> Self {
        let payer = generate_wallet(dir, "payer.pem");
        Self {
            dir,
            accounts: [payer, vault, recipient, random(), program],
            blockhash: random(),
        }
    }

    fn transaction(&self, data: &[u8]) -> Vec<u8> {
        let mut message = vec![1, 0, 1, 5];
        message.extend(self.accounts.as_flattened());
        message.extend(self.blockhash);
        // One instruction at program index four, with vault, payee and staging accounts.
        message.extend([1, 4, 3, 1, 2, 3]);
        let mut len = u16::try_from(data.len()).unwrap();
        while len >= 128 {
            message.push((len as u8 & 127) | 128);
            len >>= 7;
        }
        message.push(len as u8);
        message.extend(data);
        std::fs::write(self.dir.join("message"), &message).unwrap();
        let signature = openssl(
            self.dir,
            &[
                "pkeyutl",
                "-sign",
                "-rawin",
                "-inkey",
                "payer.pem",
                "-in",
                "message",
            ],
        );
        assert_eq!(signature.len(), 64);
        let mut packet = vec![1];
        packet.extend(signature);
        packet.extend(message);
        packet
    }

    /// Serialize every packet with the same accounts used by the spend verifier.
    fn transport(&self, envelope: &[u8]) -> Vec<u8> {
        let inline = self.transaction(&envelope[APPROVAL_END..]).len();
        let overhead = inline - COMPACT.signature_bytes();
        assert!(inline > MTU);
        // The append instruction needs one opcode and a two-byte offset.
        // All full chunks have the same two-byte short_vec length as the inline signature.
        let chunk_size = MTU - 1 - overhead - 3;
        let mut staged = Vec::new();
        let mut sizes = Vec::new();
        for (i, chunk) in envelope.chunks(chunk_size).enumerate() {
            let offset = i * chunk_size;
            let last = offset + chunk.len() == envelope.len();
            let mut data = vec![u8::from(last)];
            data.extend(u16::try_from(offset).unwrap().to_le_bytes());
            data.extend(chunk);
            let packet = self.transaction(&data);
            assert!(packet.len() < MTU);
            sizes.push(packet.len());
            // A Solana program receives instruction data after runtime account resolution.
            assert_eq!(append_chunk(&mut staged, &data), Ok(last));
        }
        println!("Inline Compact1122 transaction {inline} B. Staged transaction sizes {sizes:?} B");
        staged
    }
}

/// The staged bytes have no spending authority until both complete signatures verify.
fn append_chunk(staged: &mut Vec<u8>, data: &[u8]) -> Result<bool, &'static str> {
    let &[opcode, lo, hi, ref chunk @ ..] = data else {
        return Err("short chunk");
    };
    let offset = usize::from(u16::from_le_bytes([lo, hi]));
    if chunk.is_empty() || offset != staged.len() || offset + chunk.len() > SPEND_BYTES {
        return Err("invalid chunk range");
    }
    let complete = offset + chunk.len() == SPEND_BYTES;
    if opcode != u8::from(complete) {
        return Err("invalid final flag");
    }
    staged.extend(chunk);
    Ok(complete)
}

fn run(t: usize, n: usize, table: &FrontierDpTable) {
    let dir = DemoDir::new();
    let mut quorum = HemDynamicShamirQuorum::stage(random(), t, n, 2).unwrap();
    let program = random();
    let vault = random();
    let genesis = random();
    let domain = sha256_tagged(
        b"Solana treasury migration v1",
        &[genesis, program, vault].concat(),
    );
    let enrollment = migrate(&dir.0, domain, committee_id(&quorum));
    assert_eq!(enrollment.pq_commitment, committee_id(&quorum));
    let mut treasury = Treasury {
        domain: enrollment.migration_domain,
        vault,
        committee: quorum.public_key(),
        next_leaf: 0,
        lamports: 100,
        credits: BTreeMap::new(),
    };
    let wal = FsBeltWal::provision_genesis(dir.0.join("belt"), random()).unwrap();
    let mut latch = BeltLatch::recover_slot_indexed(wal, 1).unwrap();
    println!("{t}-of-{n} treasury, 100 lamports");
    for amount in [12, 23] {
        let recipient = random();
        let envelope = authorize(
            &dir.0,
            &mut quorum,
            &mut latch,
            &treasury,
            &recipient,
            amount,
            table,
        );
        let writer = PacketWriter::new(&dir.0, vault, recipient, program);
        let mut spend = writer.transport(&envelope);
        assert_eq!(
            treasury.execute(&random(), &spend),
            Err("committee signature")
        );
        *spend.last_mut().unwrap() ^= 1;
        assert_eq!(
            treasury.execute(&recipient, &spend),
            Err("compact signature")
        );
        *spend.last_mut().unwrap() ^= 1;
        treasury.execute(&recipient, &spend).unwrap();
        assert_eq!(treasury.credits[&recipient], amount);
        assert_eq!(
            treasury.execute(&recipient, &spend),
            Err("unexpected leaf")
        );
    }
    assert_eq!((treasury.next_leaf, treasury.lamports), (2, 65));
}

fn main() {
    let signer_table = FrontierDpTable::build(COMPACT);
    println!(
        "Compact1122 streaming SBF verifier: 0 B heap, {} B resumable cursor, {} B BeltLatch state",
        COMPACT1122_CURSOR_BYTES, BELT_LATCH_MAX_STATE_BYTES
    );
    run(2, 3, &signer_table);
    run(3, 4, &signer_table);
}

#[cfg(test)]
mod tests {
    use super::*;
    use qsag_core::belt_latch::BeltLatchFixedState;
    use qsag_fts::Compact1122VerifyCursor;

    #[test]
    fn rejects_out_of_order_and_premature_final_chunks() {
        let mut staged = vec![4, 5];
        for invalid in [&[0, 3, 0, 6][..], &[1, 2, 0, 6], &[0, 1, 0, 6]] {
            assert!(append_chunk(&mut staged, invalid).is_err());
            assert_eq!(staged, [4, 5]);
        }
    }

    #[test]
    fn rejects_forged_ed25519_migration_witness() {
        let witness = OwnershipWitness::ed25519_seed(&random());
        let statement = OwnershipStatement::derive(
            Lock::Ed25519,
            KeySource::Ed25519Seed,
            &witness,
            random(),
            random(),
            0,
        )
        .unwrap();
        reject_wrong_seed(&statement);
    }

    fn with_spend(check: impl FnOnce(Treasury, Vec<u8>, [u8; 32], &FrontierDpTable)) {
        let dir = DemoDir::new();
        let mut quorum = HemDynamicShamirQuorum::stage(random(), 2, 3, 1).unwrap();
        let treasury = Treasury {
            domain: random(),
            vault: random(),
            committee: quorum.public_key(),
            next_leaf: 0,
            lamports: 100,
            credits: BTreeMap::new(),
        };
        let recipient = random();
        let table = FrontierDpTable::build(COMPACT);
        let wal = FsBeltWal::provision_genesis(dir.0.join("belt"), random()).unwrap();
        let mut latch = BeltLatch::recover_slot_indexed(wal, 1).unwrap();
        let bytes = authorize(
            &dir.0,
            &mut quorum,
            &mut latch,
            &treasury,
            &recipient,
            17,
            &table,
        );
        check(treasury, bytes, recipient, &table);
    }

    #[test]
    fn rejects_reused_leaf_index() {
        with_spend(|mut treasury, bytes, recipient, _table| {
            treasury.execute(&recipient, &bytes).unwrap();
            assert_eq!(
                treasury.execute(&recipient, &bytes),
                Err("unexpected leaf")
            );
            assert_eq!(treasury.lamports, 83);
        });
    }

    #[test]
    fn rejects_corrupted_compact1122_sig() {
        with_spend(|mut treasury, mut bytes, recipient, _table| {
            *bytes.last_mut().unwrap() ^= 1;
            assert_eq!(
                treasury.execute(&recipient, &bytes),
                Err("compact signature")
            );
            assert_eq!((treasury.next_leaf, treasury.lamports), (0, 100));
        });
    }

    #[test]
    fn rejects_wrong_quorum_root() {
        with_spend(|mut treasury, bytes, recipient, _table| {
            let other = HemDynamicShamirQuorum::stage(random(), 2, 3, 1).unwrap();
            treasury.committee = other.public_key();
            assert_eq!(
                treasury.execute(&recipient, &bytes),
                Err("committee signature")
            );
            assert_eq!((treasury.next_leaf, treasury.lamports), (0, 100));
        });
    }

    #[test]
    fn streaming_cursor_and_fixed_belt_latch_match_wire_verification() {
        with_spend(|treasury, bytes, recipient, _table| {
            let amount = u64::from_le_bytes(bytes[..8].try_into().unwrap());
            let pk_seed: &[u8; 32] = bytes[8..40].try_into().unwrap();
            let pk_root: &[u8; 32] = bytes[40..72].try_into().unwrap();
            let approval_bytes: &[u8; HEM_JORTS_SIG_BYTES] =
                bytes[72..APPROVAL_END].try_into().unwrap();
            let compact_bytes: &[u8; COMPACT1122_SIG_BYTES] =
                bytes[APPROVAL_END..].try_into().unwrap();
            let leaf = u32::from_le_bytes(approval_bytes[32..36].try_into().unwrap());
            let digest = treasury.spend_digest(&recipient, amount, leaf, pk_seed, pk_root);

            assert_eq!(
                verify_hem_jorts_signature_wire(
                    &treasury.committee.to_bytes(),
                    &digest,
                    approval_bytes
                ),
                Some(leaf)
            );
            verify_compact1122_wire_sbf(pk_seed, pk_root, &digest, compact_bytes).unwrap();

            let mut cursor =
                Compact1122VerifyCursor::init(pk_seed, pk_root, &digest, compact_bytes).unwrap();
            while !cursor
                .step(pk_seed, pk_root, &digest, compact_bytes, 400)
                .unwrap()
            {
                let raw = cursor.to_bytes();
                cursor = Compact1122VerifyCursor::from_bytes(&raw).unwrap();
            }
            let mut wrong_digest = digest;
            wrong_digest[0] ^= 1;
            assert!(
                cursor
                    .step(pk_seed, pk_root, &wrong_digest, compact_bytes, 400)
                    .is_err()
            );

            let pk_bytes = treasury.committee.to_bytes();
            let mut j_cur =
                qsag_core::poseidon2_mpc::HemJortsVerifyCursor::init(
                    &pk_bytes,
                    &digest,
                    approval_bytes,
                )
                .unwrap();
            assert_eq!(j_cur.step(&pk_bytes, &digest, approval_bytes, 2), Some(None));
            assert_eq!(
                j_cur.step(&pk_bytes, &digest, approval_bytes, usize::MAX),
                Some(Some(leaf))
            );
            assert_eq!(
                j_cur.step(&pk_bytes, &wrong_digest, approval_bytes, 1),
                None
            );

            let mut fixed_latch = BeltLatchFixedState::new_empty();
            let mut latch_buf = [0u8; BELT_LATCH_MAX_STATE_BYTES];
            assert_eq!(
                fixed_latch
                    .bind_consensus_slot(6, leaf.into(), &digest, &[0xAB; 32], &[])
                    .unwrap(),
                u64::from(leaf)
            );
            let encoded_len = fixed_latch.encode_into(&mut latch_buf).unwrap();
            let mut decoded = BeltLatchFixedState::decode_exact(&latch_buf[..encoded_len]).unwrap();
            assert_eq!(
                decoded.bind_consensus_slot(6, leaf.into(), &digest, &[0xAB; 32], &[]),
                Err(BeltLatchError::EpochConsumed)
            );
        });
    }
}
