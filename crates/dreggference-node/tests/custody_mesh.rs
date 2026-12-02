// SPDX-License-Identifier: Apache-2.0 OR MIT
use dreggference_node::custody_mesh::{OwnerSession, Placement};
use dreggference_wire::erasure::settled_commits_root;
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::{
    net::TcpListener,
    process::{Child, Command},
};
use tempfile::TempDir;

struct Servers(Vec<Child>);
impl Drop for Servers {
    fn drop(&mut self) {
        for child in &mut self.0 {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

#[test]
fn identical_public_inputs_produce_independent_os_entropy_shares() {
    let keys = [Keypair::new(), Keypair::new(), Keypair::new()];
    let user = Keypair::new();
    let sockets: [_; 3] = std::array::from_fn(|_| TcpListener::bind("127.0.0.1:0").unwrap());
    let p = Placement {
        program: [1; 32],
        job_id: 7,
        committee: keys.each_ref().map(|k| k.pubkey().to_bytes()),
        owner: user.pubkey().to_bytes(),
        endpoints: sockets.each_ref().map(|s| s.local_addr().unwrap()),
    };
    drop(sockets);
    let run = || {
        let dir = TempDir::new().unwrap();
        let manifest = dir.path().join("job.json");
        std::fs::write(&manifest, serde_json::to_vec(&p).unwrap()).unwrap();
        let mut children = Servers(Vec::new());
        for (i, k) in keys.iter().enumerate() {
            let key = dir.path().join(format!("operator-{i}.json"));
            solana_keypair::write_keypair_file(k, &key).unwrap();
            children.0.push(
                Command::new(env!("CARGO_BIN_EXE_dreggference-custody"))
                    .arg(&manifest)
                    .arg(key)
                    .spawn()
                    .unwrap(),
            );
        }
        let mut session = OwnerSession::connect(p.clone(), &user).unwrap();
        let heads = session.ingest(&[1; 256], &[3; 256]).unwrap();
        let receipt = session.revoke(settled_commits_root(&heads)).unwrap();
        assert_eq!(receipt.prev_commits, heads);
        assert_eq!(receipt.realm, 7);
        session.shutdown().unwrap();
        for child in &mut children.0 {
            assert!(child.wait().unwrap().success());
        }
        heads
    };
    let a = run();
    let b = run();
    for i in 0..3 {
        assert_ne!(a[i], b[i]);
    }
}
