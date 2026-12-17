//! Two loopback Dragon's Breath replicas carry only the encrypted role
//! envelope. Ticket custody is independent of both reader keys.
#[allow(dead_code)]
#[path = "../../examples/market_courier.rs"]
mod market;

use dragons_breath_condenser::{
    dead_drop::Board,
    dead_drop_net::{rollover_replicated_at, Replica, ReplicaTokens},
};
use dreggference_sdk::dreggfi_router::{draw_os_bytes, DreggFiClientWallet};
use dreggference_wire::receipt::sha256;
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use std::{
    env, fs,
    io::{Read, Write},
    net::{SocketAddr, TcpListener},
    process::{Child, Command, Stdio},
    sync::Arc,
    thread,
    time::{Duration, Instant},
};
use zeroize::Zeroizing;

const READY: &str = "DREGG_TEST_CALLTREE_REPLICA";
const EPOCH: u64 = 7;
const SLOT: usize = 4352;

// Replica::serve owns its listener indefinitely. A child per replica lets
// the test reap both listeners and all connections on success or unwind.
#[test]
#[ignore = "private child of the call-tree delivery test"]
fn serve() {
    let Some(dir) = env::var_os(READY) else {
        return;
    };
    let dir = std::path::PathBuf::from(dir);
    let mut admin = [0; 32];
    let mut sync = [0; 32];
    let mut input = std::io::stdin().lock();
    input.read_exact(&mut admin).unwrap();
    input.read_exact(&mut sync).unwrap();
    let replica = Replica::new(Board::new(EPOCH, 64, SLOT).unwrap(), None)
        .with_admin_tokens(admin, sync)
        .unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    market::write_private(
        &dir.join("recipient"),
        listener.local_addr().unwrap().to_string().as_bytes(),
    )
    .unwrap();
    fs::rename(dir.join("recipient"), dir.join("result")).unwrap();
    Arc::new(replica).serve(listener).unwrap();
}

struct Server(Child, SocketAddr);
impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn start(tokens: ReplicaTokens) -> Server {
    let ready = market::PrivateDir::new(&env::temp_dir()).unwrap();
    let child = Command::new(env::current_exe().unwrap())
        .args(["--ignored", "--exact", "courier::serve"])
        .env_clear()
        .env("DSIG_THREADS", "2")
        .env("RAYON_NUM_THREADS", "2")
        .env(READY, &ready.0)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()
        .unwrap();
    let mut server = Server(child, SocketAddr::from(([127, 0, 0, 1], 0)));
    let mut pipe = server.0.stdin.take().unwrap();
    pipe.write_all(&tokens.admin).unwrap();
    pipe.write_all(&tokens.sync).unwrap();
    drop(pipe);
    let deadline = Instant::now() + Duration::from_secs(15);
    loop {
        if let Ok(addr) = fs::read_to_string(ready.0.join("result")) {
            server.1 = addr.parse().unwrap();
            assert!(server.1.ip().is_loopback());
            return server;
        }
        assert!(server.0.try_wait().unwrap().is_none(), "replica stopped");
        assert!(Instant::now() < deadline, "replica startup timed out");
        thread::sleep(Duration::from_millis(10));
    }
}

pub(super) fn pickup(envelope: &[u8]) -> Vec<u8> {
    let tokens = [(); 2].map(|_| ReplicaTokens {
        admin: draw_os_bytes().unwrap(),
        sync: draw_os_bytes().unwrap(),
    });
    let servers = tokens.map(start);
    let peers = servers.each_ref().map(|s| s.1);
    let prf = Zeroizing::new(draw_os_bytes::<32>().unwrap());
    let expected = sha256(&[envelope]);
    let recipient = DreggFiClientWallet::from_webauthn_prf(*prf, None)
        .unwrap()
        .descriptor();
    let ticket = market::publish(peers, &recipient, envelope).unwrap();
    rollover_replicated_at(peers, &tokens, EPOCH).unwrap();
    rollover_replicated_at(peers, &tokens, EPOCH + 1).unwrap();
    let reader = FaceIdPrfCustody::from_prf_secret(*prf).unwrap();
    let bytes = market::receive(peers, &reader, expected, &ticket).unwrap();
    eprintln!(
        "Dragon's Breath recovered {} B from {} B slots after two rollovers",
        bytes.len(),
        SLOT
    );
    bytes.to_vec()
}
