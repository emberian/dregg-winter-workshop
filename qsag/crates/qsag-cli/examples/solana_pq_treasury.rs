//! Offline Ed25519 migration and Solana native `sol_keccak256` threshold treasury spends:
//! - Default tier: **`Everyday80-1TX`** (`n=20, w=32, v=32, T=640, h=10`, `868 B` sig -> **1 atomic Solana tx `<= 1,232 B`**!)
//! - High-security tier: **`Standard128`** Dual-Auth Cat-5 (`JortsKeccak256-Std128` `2,408 B` +
//!   1-use `WOTS+C-Guard-Std128` `2,084 B` = `4,564 B` payload staged in 5 chunks -> 7 txs total, zero cursor!).
use qsag_accel::keccak::keccak256;
use qsag_accel::sha2::sha256_tagged;
use qsag_agg::zk_hem::v2::params::Profile;
use qsag_core::belt_latch::{
    BELT_LATCH_MAX_STATE_BYTES, BeltLatch, BeltLatchError, BeltLatchFixedState, FsBeltWal,
};
use qsag_core::jorts_keccak::{
    EV80_N, EV80_SIG_BYTES, HostKeccak256, JORTS_KECCAK_MAX_LEAVES, JORTS_KECCAK_TREE_HEIGHT,
    JortsKeccakError, JortsKeccakProfile, JortsKeccakPublicKey, JortsKeccakShamirQuorum,
    PROFILE_ID_EV80_1TX, PROFILE_ID_STD128_JORTS, STD128_DUAL_PAYLOAD_BYTES,
    STD128_GUARD_SIG_BYTES, STD128_JORTS_SIG_BYTES, STD128_N, WotsGuardStd128Key,
    verify_guard_std128_wire, verify_jorts_ev80_wire, verify_jorts_std128_wire,
};
use qsag_migrate::hem::relations::{
    Credential, KeySource, Lock, OwnershipError, OwnershipProof, OwnershipStatement,
    OwnershipWitness, prove_ownership, verify_ownership,
};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

const REGIME: Profile = Profile::TurboShakeJohnson400;
const MTU: usize = 1232;
const MAX_CHUNK: usize = 960;

const DOMAIN_TAG: &[u8; 18] = b"QSAG.SOL.DOMAIN.v2";
const SPEND1_TAG: &[u8; 18] = b"QSAG.SOL.SPEND1.v2";
const SPEND2_TAG: &[u8; 18] = b"QSAG.SOL.SPEND2.v2";

// Standard128 dual-auth payload layout matching `qsag-solana-sbf/src/wire.rs`:
// amount[8] | guard_pk_seed[32] | guard_pk_root[32] | jorts_sig[2408] | guard_sig[2084] = 4,564 B.
const STD128_JORTS_OFF: usize = 8 + 2 * STD128_N;
const STD128_GUARD_OFF: usize = STD128_JORTS_OFF + STD128_JORTS_SIG_BYTES;

fn random() -> [u8; 32] {
    let mut out = [0; 32];
    qsag_asm::fill_os_random(&mut out).expect("OS entropy");
    out
}

fn migration_domain(genesis: &[u8; 32], program: &[u8; 32], vault: &[u8; 32]) -> [u8; 32] {
    let mut frame = [0u8; 18 + 96];
    frame[..18].copy_from_slice(DOMAIN_TAG);
    frame[18..50].copy_from_slice(genesis);
    frame[50..82].copy_from_slice(program);
    frame[82..114].copy_from_slice(vault);
    keccak256(&frame)
}

fn spend_digest_ev80(
    domain: &[u8; 32],
    vault: &[u8; 32],
    pk: &JortsKeccakPublicKey,
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
) -> [u8; 32] {
    let mut frame = [0u8; 18 + 1 + 32 + 32 + 2 * EV80_N + 32 + 8 + 4];
    let mut p = 0;
    frame[p..p + 18].copy_from_slice(SPEND1_TAG);
    p += 18;
    frame[p] = PROFILE_ID_EV80_1TX;
    p += 1;
    frame[p..p + 32].copy_from_slice(domain);
    p += 32;
    frame[p..p + 32].copy_from_slice(vault);
    p += 32;
    frame[p..p + EV80_N].copy_from_slice(&pk.pk_seed);
    p += EV80_N;
    frame[p..p + EV80_N].copy_from_slice(&pk.pk_root);
    p += EV80_N;
    frame[p..p + 32].copy_from_slice(recipient);
    p += 32;
    frame[p..p + 8].copy_from_slice(&amount.to_le_bytes());
    p += 8;
    frame[p..p + 4].copy_from_slice(&leaf.to_le_bytes());
    keccak256(&frame)
}

#[allow(clippy::too_many_arguments)]
fn spend_digest_std128(
    domain: &[u8; 32],
    vault: &[u8; 32],
    pk: &JortsKeccakPublicKey,
    recipient: &[u8; 32],
    amount: u64,
    leaf: u32,
    guard_pk_seed: &[u8; STD128_N],
    guard_pk_root: &[u8; STD128_N],
) -> [u8; 32] {
    let mut frame = [0u8; 18 + 1 + 32 + 32 + 64 + 32 + 8 + 4 + 64];
    let mut p = 0;
    frame[p..p + 18].copy_from_slice(SPEND2_TAG);
    p += 18;
    frame[p] = PROFILE_ID_STD128_JORTS;
    p += 1;
    frame[p..p + 32].copy_from_slice(domain);
    p += 32;
    frame[p..p + 32].copy_from_slice(vault);
    p += 32;
    frame[p..p + STD128_N].copy_from_slice(&pk.pk_seed);
    p += STD128_N;
    frame[p..p + STD128_N].copy_from_slice(&pk.pk_root);
    p += STD128_N;
    frame[p..p + 32].copy_from_slice(recipient);
    p += 32;
    frame[p..p + 8].copy_from_slice(&amount.to_le_bytes());
    p += 8;
    frame[p..p + 4].copy_from_slice(&leaf.to_le_bytes());
    p += 4;
    frame[p..p + STD128_N].copy_from_slice(guard_pk_seed);
    p += STD128_N;
    frame[p..p + STD128_N].copy_from_slice(guard_pk_root);
    keccak256(&frame)
}

fn committee_id(quorum: &JortsKeccakShamirQuorum) -> [u8; 32] {
    let (t, n) = quorum.threshold_and_size();
    let mut bytes = vec![t as u8, n as u8, quorum.public_key().profile.id()];
    bytes.extend(quorum.public_key().to_bytes());
    sha256_tagged(b"Solana treasury committee v2", &bytes)
}

fn migrate(dir: &Path, domain: [u8; 32], committee: [u8; 32]) -> OwnershipStatement {
    let owner = generate_wallet(dir, "owner.pem");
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
        "Verified Ed25519 ownership and enrolled committee ({} proof bytes)",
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

struct Treasury {
    domain: [u8; 32],
    vault: [u8; 32],
    committee: JortsKeccakPublicKey,
    latch: BeltLatchFixedState,
    lamports: u64,
    credits: BTreeMap<[u8; 32], u64>,
}

impl Treasury {
    fn execute_ev80(&mut self, recipient: &[u8; 32], ix_data: &[u8]) -> Result<(), &'static str> {
        if ix_data.len() != 1 + 8 + EV80_SIG_BYTES || ix_data[0] != 1 {
            return Err("spend length");
        }
        let amount = u64::from_le_bytes(ix_data[1..9].try_into().unwrap());
        let sig: &[u8; EV80_SIG_BYTES] = ix_data[9..].try_into().unwrap();
        let leaf = u32::from_le_bytes(sig[0..4].try_into().unwrap());
        if (leaf as usize) >= JORTS_KECCAK_MAX_LEAVES {
            return Err("committee encoding");
        }
        if u64::from(leaf) < self.latch.next_epoch {
            return Err("unexpected leaf");
        }
        let digest = spend_digest_ev80(
            &self.domain,
            &self.vault,
            &self.committee,
            recipient,
            amount,
            leaf,
        );
        let pk_seed: &[u8; EV80_N] = self.committee.pk_seed.as_slice().try_into().unwrap();
        let pk_root: &[u8; EV80_N] = self.committee.pk_root.as_slice().try_into().unwrap();
        let start = Instant::now();
        let verified = verify_jorts_ev80_wire(&HostKeccak256, pk_seed, pk_root, &digest, sig)
            .ok_or("committee signature")?;
        debug_assert_eq!(verified, leaf);
        let us = start.elapsed().as_micros();
        let mut salt32 = [0u8; 32];
        salt32[..EV80_N].copy_from_slice(&sig[8..8 + EV80_N]);
        self.commit_transfer(recipient, amount, leaf, &digest, &salt32)?;
        println!(
            "  [Ev80-1TX] Leaf {leaf} debited {amount} lamports, balance {} (0 B heap verify: {us} µs)",
            self.lamports
        );
        Ok(())
    }

    fn execute_std128(&mut self, recipient: &[u8; 32], bytes: &[u8]) -> Result<(), &'static str> {
        if bytes.len() != STD128_DUAL_PAYLOAD_BYTES {
            return Err("spend length");
        }
        let amount = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        let g_seed: &[u8; STD128_N] = bytes[8..40].try_into().unwrap();
        let g_root: &[u8; STD128_N] = bytes[40..72].try_into().unwrap();
        let jorts_sig: &[u8; STD128_JORTS_SIG_BYTES] =
            bytes[STD128_JORTS_OFF..STD128_GUARD_OFF].try_into().unwrap();
        let guard_sig: &[u8; STD128_GUARD_SIG_BYTES] =
            bytes[STD128_GUARD_OFF..].try_into().unwrap();

        let leaf = u32::from_le_bytes(jorts_sig[0..4].try_into().unwrap());
        if (leaf as usize) >= JORTS_KECCAK_MAX_LEAVES {
            return Err("committee encoding");
        }
        if u64::from(leaf) < self.latch.next_epoch {
            return Err("unexpected leaf");
        }
        let digest = spend_digest_std128(
            &self.domain,
            &self.vault,
            &self.committee,
            recipient,
            amount,
            leaf,
            g_seed,
            g_root,
        );
        let pk_seed: &[u8; STD128_N] = self.committee.pk_seed.as_slice().try_into().unwrap();
        let pk_root: &[u8; STD128_N] = self.committee.pk_root.as_slice().try_into().unwrap();

        let t0 = Instant::now();
        let verified =
            verify_jorts_std128_wire(&HostKeccak256, pk_seed, pk_root, &digest, jorts_sig)
                .ok_or("committee signature")?;
        debug_assert_eq!(verified, leaf);
        let jorts_us = t0.elapsed().as_micros();

        let t1 = Instant::now();
        if !verify_guard_std128_wire(&HostKeccak256, g_seed, g_root, &digest, guard_sig) {
            return Err("guard signature");
        }
        let guard_us = t1.elapsed().as_micros();

        let salt32: &[u8; 32] = jorts_sig[8..40].try_into().unwrap();
        self.commit_transfer(recipient, amount, leaf, &digest, salt32)?;
        println!(
            "  [Std128]   Leaf {leaf} debited {amount} lamports, balance {} (0 B heap verify: Jorts {jorts_us} µs, Guard {guard_us} µs)",
            self.lamports
        );
        Ok(())
    }

    fn commit_transfer(
        &mut self,
        recipient: &[u8; 32],
        amount: u64,
        leaf: u32,
        digest: &[u8; 32],
        salt32: &[u8; 32],
    ) -> Result<(), &'static str> {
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
        self.latch
            .bind_consensus_slot(JORTS_KECCAK_TREE_HEIGHT, leaf.into(), digest, salt32, &[])
            .map_err(|_| "unexpected leaf")?;
        let mut wire = [0u8; BELT_LATCH_MAX_STATE_BYTES];
        let encoded = self.latch.encode_into(&mut wire).ok_or("latch encode")?;
        self.latch = BeltLatchFixedState::decode_exact(&wire[..encoded]).ok_or("latch decode")?;
        self.lamports = balance;
        self.credits.insert(*recipient, credit);
        Ok(())
    }
}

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
    payer: [u8; 32],
    vault: [u8; 32],
    recipient: [u8; 32],
    program: [u8; 32],
    blockhash: [u8; 32],
}

impl<'a> PacketWriter<'a> {
    fn new(dir: &'a Path, vault: [u8; 32], recipient: [u8; 32], program: [u8; 32]) -> Self {
        let payer = generate_wallet(dir, "payer.pem");
        Self {
            dir,
            payer,
            vault,
            recipient,
            program,
            blockhash: random(),
        }
    }

    fn sign_message(&self, message: &[u8]) -> Vec<u8> {
        std::fs::write(self.dir.join("message"), message).unwrap();
        let signature = openssl(
            self.dir,
            &[
                "pkeyutl", "-sign", "-rawin", "-inkey", "payer.pem", "-in", "message",
            ],
        );
        assert_eq!(signature.len(), 64);
        let mut packet = vec![1];
        packet.extend(signature);
        packet.extend(message);
        packet
    }

    /// Legacy Solana transaction with 4 account keys `[payer, vault, recipient, program]` and 1 ix.
    fn atomic_1tx_packet(&self, ix_data: &[u8]) -> Vec<u8> {
        let mut msg = vec![1, 0, 1, 4];
        for key in [self.payer, self.vault, self.recipient, self.program] {
            msg.extend(key);
        }
        msg.extend(self.blockhash);
        // 1 ix: program index 3, 2 account indices [1 (vault), 2 (recipient)].
        msg.extend([1, 3, 2, 1, 2]);
        let mut len = u16::try_from(ix_data.len()).unwrap();
        while len >= 128 {
            msg.push((len as u8 & 127) | 128);
            len >>= 7;
        }
        msg.push(len as u8);
        msg.extend(ix_data);
        self.sign_message(&msg)
    }

    /// Legacy Solana chunk transaction for `Standard128` (`[payer, stage, program]`).
    fn chunk_packet(&self, stage: [u8; 32], ix_data: &[u8]) -> Vec<u8> {
        let mut msg = vec![1, 0, 1, 3];
        for key in [self.payer, stage, self.program] {
            msg.extend(key);
        }
        msg.extend(self.blockhash);
        msg.extend([1, 2, 2, 0, 1]);
        let mut len = u16::try_from(ix_data.len()).unwrap();
        while len >= 128 {
            msg.push((len as u8 & 127) | 128);
            len >>= 7;
        }
        msg.push(len as u8);
        msg.extend(ix_data);
        self.sign_message(&msg)
    }

    fn transport_std128(&self, payload: &[u8]) -> Vec<u8> {
        let stage = random();
        let mut staged = Vec::new();
        let mut sizes = Vec::new();
        for (i, chunk) in payload.chunks(MAX_CHUNK).enumerate() {
            let offset = i * MAX_CHUNK;
            let mut data = vec![3u8]; // STAGE_PQ_PAYLOAD_CHUNK
            data.extend(u16::try_from(offset).unwrap().to_le_bytes());
            data.extend(chunk);
            let packet = self.chunk_packet(stage, &data);
            assert!(packet.len() <= MTU, "{} B exceeds MTU", packet.len());
            sizes.push(packet.len());
            append_chunk(&mut staged, &data).unwrap();
        }
        println!("  [Std128]   5 chunk transactions: {sizes:?} B (all <= {MTU} B, zero cursor)");
        staged
    }
}

fn append_chunk(staged: &mut Vec<u8>, data: &[u8]) -> Result<bool, &'static str> {
    let &[opcode, lo, hi, ref chunk @ ..] = data else {
        return Err("short chunk");
    };
    if opcode != 3 {
        return Err("invalid opcode");
    }
    let offset = usize::from(u16::from_le_bytes([lo, hi]));
    if chunk.is_empty()
        || chunk.len() > MAX_CHUNK
        || offset != staged.len()
        || offset + chunk.len() > STD128_DUAL_PAYLOAD_BYTES
    {
        return Err("invalid chunk range");
    }
    staged.extend(chunk);
    Ok(staged.len() == STD128_DUAL_PAYLOAD_BYTES)
}

fn run_ev80(t: usize, n: usize) {
    let dir = DemoDir::new();
    let mut quorum =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Ev80_1TX, random(), t, n, 2).unwrap();
    let program = random();
    let vault = random();
    let genesis = random();
    let domain = migration_domain(&genesis, &program, &vault);
    let enrollment = migrate(&dir.0, domain, committee_id(&quorum));
    assert_eq!(enrollment.pq_commitment, committee_id(&quorum));

    let mut treasury = Treasury {
        domain: enrollment.migration_domain,
        vault,
        committee: quorum.public_key().clone(),
        latch: BeltLatchFixedState::new_empty(),
        lamports: 100,
        credits: BTreeMap::new(),
    };
    let wal = FsBeltWal::provision_genesis(dir.0.join("belt-ev80"), random()).unwrap();
    let mut coord_latch = BeltLatch::recover_slot_indexed(wal, JORTS_KECCAK_TREE_HEIGHT).unwrap();
    println!("{t}-of-{n} Everyday80-1TX treasury (100 lamports, 1,024-leaf tree, 1 atomic tx/spend)");
    for amount in [12u64, 23] {
        let recipient = random();
        let leaf = u32::try_from(quorum.high_water_leaf()).unwrap();
        let digest = spend_digest_ev80(
            &treasury.domain,
            &treasury.vault,
            &treasury.committee,
            &recipient,
            amount,
            leaf,
        );
        let signers: Vec<usize> = (0..t).map(|i| (i + leaf as usize) % n).collect();
        let ackers: Vec<usize> = (0..n).collect();
        assert!(matches!(
            quorum.sign_quorum(&signers[..t - 1], &ackers, &digest),
            Err(JortsKeccakError::NotEnoughSigners { .. })
        ));
        coord_latch
            .bind_consensus_slot(leaf.into(), &digest, &random(), &[])
            .unwrap();
        let (used, sig) = quorum.sign_quorum(&signers, &ackers, &digest).unwrap();
        assert_eq!(used, u64::from(leaf));
        assert_eq!(
            coord_latch.bind_consensus_slot(used, &digest, &random(), &[]),
            Err(BeltLatchError::EpochConsumed)
        );
        let mut ix_data = vec![1u8]; // SPEND_ATOMIC_1TX
        ix_data.extend(amount.to_le_bytes());
        ix_data.extend(sig.to_bytes());
        let writer = PacketWriter::new(&dir.0, vault, recipient, program);
        let packet = writer.atomic_1tx_packet(&ix_data);
        assert!(packet.len() <= MTU, "{} B > {MTU} B", packet.len());
        println!(
            "  [Ev80-1TX] Single atomic signed Solana transaction: {} B <= {MTU} B (0 staging PDAs!)",
            packet.len()
        );
        assert_eq!(
            treasury.execute_ev80(&random(), &ix_data),
            Err("committee signature")
        );
        let mut tampered = ix_data.clone();
        *tampered.last_mut().unwrap() ^= 1;
        assert_eq!(
            treasury.execute_ev80(&recipient, &tampered),
            Err("committee signature")
        );
        treasury.execute_ev80(&recipient, &ix_data).unwrap();
        assert_eq!(treasury.credits[&recipient], amount);
        assert_eq!(
            treasury.execute_ev80(&recipient, &ix_data),
            Err("unexpected leaf")
        );
    }
    assert_eq!((treasury.latch.next_epoch, treasury.lamports), (2, 65));
}

fn run_std128(t: usize, n: usize) {
    let dir = DemoDir::new();
    let mut quorum =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Std128Jorts, random(), t, n, 2).unwrap();
    let program = random();
    let vault = random();
    let genesis = random();
    let domain = migration_domain(&genesis, &program, &vault);
    let enrollment = migrate(&dir.0, domain, committee_id(&quorum));
    assert_eq!(enrollment.pq_commitment, committee_id(&quorum));

    let mut treasury = Treasury {
        domain: enrollment.migration_domain,
        vault,
        committee: quorum.public_key().clone(),
        latch: BeltLatchFixedState::new_empty(),
        lamports: 100,
        credits: BTreeMap::new(),
    };
    let wal = FsBeltWal::provision_genesis(dir.0.join("belt-std128"), random()).unwrap();
    let mut coord_latch = BeltLatch::recover_slot_indexed(wal, JORTS_KECCAK_TREE_HEIGHT).unwrap();
    println!("{t}-of-{n} Standard128 dual-auth treasury (100 lamports, 1,024-leaf tree, 7 txs/spend)");
    for amount in [12u64, 23] {
        let recipient = random();
        let leaf = u32::try_from(quorum.high_water_leaf()).unwrap();
        let mut guard = WotsGuardStd128Key::keygen(random(), random());
        let g_seed: [u8; STD128_N] = guard.pk.pk_seed.as_slice().try_into().unwrap();
        let g_root: [u8; STD128_N] = guard.pk.pk_root.as_slice().try_into().unwrap();
        let digest = spend_digest_std128(
            &treasury.domain,
            &treasury.vault,
            &treasury.committee,
            &recipient,
            amount,
            leaf,
            &g_seed,
            &g_root,
        );
        let signers: Vec<usize> = (0..t).map(|i| (i + leaf as usize) % n).collect();
        let ackers: Vec<usize> = (0..n).collect();
        coord_latch
            .bind_consensus_slot(leaf.into(), &digest, &random(), &[])
            .unwrap();
        let (used, approval) = quorum.sign_quorum(&signers, &ackers, &digest).unwrap();
        assert_eq!(used, u64::from(leaf));
        let guard_sig = guard.sign_once(&digest, random()).unwrap().to_bytes();

        let mut payload = amount.to_le_bytes().to_vec();
        payload.extend(g_seed);
        payload.extend(g_root);
        payload.extend(approval.to_bytes());
        payload.extend(guard_sig);
        assert_eq!(payload.len(), STD128_DUAL_PAYLOAD_BYTES);

        let writer = PacketWriter::new(&dir.0, vault, recipient, program);
        let mut spend = writer.transport_std128(&payload);
        assert_eq!(
            treasury.execute_std128(&random(), &spend),
            Err("committee signature")
        );
        *spend.last_mut().unwrap() ^= 1;
        assert_eq!(
            treasury.execute_std128(&recipient, &spend),
            Err("guard signature")
        );
        *spend.last_mut().unwrap() ^= 1;
        treasury.execute_std128(&recipient, &spend).unwrap();
        assert_eq!(treasury.credits[&recipient], amount);
        assert_eq!(
            treasury.execute_std128(&recipient, &spend),
            Err("unexpected leaf")
        );
    }
    assert_eq!((treasury.latch.next_epoch, treasury.lamports), (2, 65));
}

fn main() {
    println!(
        "Solana native sol_keccak256 PQ custody: Everyday80-1TX ({EV80_SIG_BYTES} B sig, 1 atomic tx) & Standard128 dual-auth ({STD128_DUAL_PAYLOAD_BYTES} B staged, 7 txs)"
    );
    run_ev80(2, 3);
    run_ev80(3, 4);
    run_std128(2, 3);
    run_std128(3, 4);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_out_of_order_chunks() {
        let mut staged = vec![4, 5];
        for invalid in [&[3u8, 3, 0, 6][..], &[3, 1, 0, 6], &[0, 2, 0, 6]] {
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

    #[test]
    fn ev80_1tx_and_std128_end_to_end_verifiers_and_rejections() {
        let mut q80 =
            JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Ev80_1TX, random(), 2, 3, 2)
                .unwrap();
        let mut t80 = Treasury {
            domain: random(),
            vault: random(),
            committee: q80.public_key().clone(),
            latch: BeltLatchFixedState::new_empty(),
            lamports: 100,
            credits: BTreeMap::new(),
        };
        let to = random();
        let d80 = spend_digest_ev80(&t80.domain, &t80.vault, &t80.committee, &to, 17, 0);
        let (_, sig80) = q80.sign_quorum(&[0, 1], &[0, 1, 2], &d80).unwrap();
        let mut ix80 = vec![1u8];
        ix80.extend(17u64.to_le_bytes());
        ix80.extend(sig80.to_bytes());
        t80.execute_ev80(&to, &ix80).unwrap();
        assert_eq!(t80.execute_ev80(&to, &ix80), Err("unexpected leaf"));
        assert_eq!(t80.lamports, 83);

        let mut q128 =
            JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Std128Jorts, random(), 3, 4, 2)
                .unwrap();
        let mut t128 = Treasury {
            domain: random(),
            vault: random(),
            committee: q128.public_key().clone(),
            latch: BeltLatchFixedState::new_empty(),
            lamports: 100,
            credits: BTreeMap::new(),
        };
        let mut guard = WotsGuardStd128Key::keygen(random(), random());
        let g_seed: [u8; STD128_N] = guard.pk.pk_seed.as_slice().try_into().unwrap();
        let g_root: [u8; STD128_N] = guard.pk.pk_root.as_slice().try_into().unwrap();
        let d128 = spend_digest_std128(
            &t128.domain,
            &t128.vault,
            &t128.committee,
            &to,
            19,
            0,
            &g_seed,
            &g_root,
        );
        let (_, sig128) = q128.sign_quorum(&[0, 1, 2], &[0, 1, 2, 3], &d128).unwrap();
        let gsig = guard.sign_once(&d128, random()).unwrap().to_bytes();
        let mut payload = 19u64.to_le_bytes().to_vec();
        payload.extend(g_seed);
        payload.extend(g_root);
        payload.extend(sig128.to_bytes());
        payload.extend(gsig);
        let mut bad_g = payload.clone();
        *bad_g.last_mut().unwrap() ^= 1;
        assert_eq!(t128.execute_std128(&to, &bad_g), Err("guard signature"));
        t128.execute_std128(&to, &payload).unwrap();
        assert_eq!(t128.execute_std128(&to, &payload), Err("unexpected leaf"));
        assert_eq!(t128.lamports, 81);
    }
}
