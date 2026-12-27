// SPDX-License-Identifier: AGPL-3.0-or-later
fn workshop() -> PathBuf {
    std::env::var_os("WORKSHOP_ROOT").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../../..").into(), Into::into)
}

fn program() -> Vec<u8> {
    let so = std::env::var_os("SOLANA_SQUARED_SBF_SO").map_or_else(|| workshop().join("dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"), Into::into);
    std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))
}

pub(crate) struct Net {
    _dir: tempfile::TempDir,
    keys: PathBuf,
    manifest: NetworkManifest,
    committee: Vec<SigningKey>,
}

pub(crate) fn net() -> Net {
    let dir = tempfile::tempdir().unwrap();
    // These tests feed ordinary step tapes to the prover, without venue legs.
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 1, slot_len: 1, pool: false,
        execution: L1ExecutionKind::in_room("open"), ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let committee = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    Net { _dir: dir, keys: made.keys_dir, manifest: made.manifest, committee }
}

/// The vault of `n`.
pub(crate) fn opened(n: &Net) -> InMemoryLiteSvmL1 {
    n.open()
}

impl Net {
    /// What `keygen` wrote.
    pub(crate) fn dir(&self) -> PathBuf {
        self.keys.parent().unwrap().into()
    }

    /// The vault, in the slot after its ledger's first, which is the genesis block's.
    fn open(&self) -> InMemoryLiteSvmL1 {
        let l = bootstrap_l1(&self.manifest, &program(), &self.keys).unwrap();
        l.warp_slots(self.manifest.slot_len).unwrap();
        l
    }
}
