// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only public demo status. A pinned local GGUF is necessary but
//! insufficient for readiness. The opt-in client's heartbeat must agree.
#[path = "ops/http.rs"]
#[allow(dead_code)]
mod http;
#[path = "../../../dreggference-node/src/bin/devnet/inference_status.rs"]
#[allow(dead_code)]
mod inference_status;

use dreggference_lease::eth::MODEL_SHA;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    cell::Cell,
    env,
    fs::{self, File, Metadata},
    io,
    net::{IpAddr, TcpListener, TcpStream},
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

#[derive(Clone, Copy, PartialEq)]
struct Identity(u64, u64, u64, i64, i64, i64, i64);

impl From<Metadata> for Identity {
    fn from(m: Metadata) -> Self {
        Self(
            m.dev(),
            m.ino(),
            m.len(),
            m.mtime(),
            m.mtime_nsec(),
            m.ctime(),
            m.ctime_nsec(),
        )
    }
}

struct Model {
    path: PathBuf,
    expected: String,
    cached: Cell<Option<(Identity, bool)>>,
}

impl Model {
    fn present(&self) -> io::Result<bool> {
        let meta = fs::metadata(&self.path)?;
        if !meta.is_file() {
            return Ok(false);
        }
        let key = Identity::from(meta);
        if let Some((_, verdict)) = self.cached.get().filter(|(seen, _)| *seen == key) {
            return Ok(verdict);
        }
        self.cached.set(None);
        let mut gguf = File::open(&self.path)?;
        if Identity::from(gguf.metadata()?) != key {
            return Ok(false);
        }
        let mut hash = Sha256::new();
        io::copy(&mut gguf, &mut hash)?;
        if Identity::from(gguf.metadata()?) != key
            || Identity::from(fs::metadata(&self.path)?) != key
        {
            return Ok(false);
        }
        let verdict = hex::encode(hash.finalize()) == self.expected;
        self.cached.set(Some((key, verdict)));
        Ok(verdict)
    }

    fn status(&self, session: &Path) -> Value {
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs();
        let mut result = json!({"ready":false,"phase":"unavailable","checked_unix_s":now});
        if self.present().unwrap_or(false) {
            result["gguf_sha256"] = json!(&self.expected);
            if let Some(Value::Object(fields)) = inference_status::snapshot(session) {
                result.as_object_mut().unwrap().extend(fields);
            }
        }
        result
    }

    fn serve(&self, socket: TcpStream, gateway: IpAddr, session: &Path) -> io::Result<()> {
        if socket.peer_addr()?.ip() != gateway {
            return Ok(());
        }
        http::serve(
            socket,
            Duration::from_secs(3),
            |method, path| {
                if method != "GET" {
                    return Err(405);
                }
                if path != "/status" {
                    return Err(404);
                }
                // This private listener is serial. Return to accept() as soon
                // as the snapshot has been sent, even on an HTTP/1.1 poll.
                Ok(false)
            },
            |_| http::Response::bytes(200, self.status(session).to_string().into_bytes()),
        )
    }
}

fn main() -> anyhow::Result<()> {
    let path = PathBuf::from(env::var("DREGG_BONSAI_2B_GGUF")?);
    let session = PathBuf::from(env::var("DEMO_PUBLIC_STATUS")?);
    anyhow::ensure!(
        path.is_absolute() && session.is_absolute(),
        "absolute GGUF and public session paths required"
    );
    let model = Model {
        path,
        expected: MODEL_SHA.into(),
        cached: Cell::new(None),
    };
    let bind: IpAddr = env::var("DEMO_BIND")?.parse()?;
    let gateway = env::var("DEMO_GATEWAY")?.parse()?;
    let server = TcpListener::bind((bind, 47922))?;
    for connection in server.incoming() {
        let _ = model.serve(connection?, gateway, &session);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};

    fn fixture(path: PathBuf) -> Model {
        Model {
            path,
            expected: hex::encode(Sha256::digest(b"gguf")),
            cached: Cell::new(None),
        }
    }

    #[test]
    fn ready_requires_pinned_file_and_current_report() {
        let dir = tempfile::tempdir().unwrap();
        let model = fixture(dir.path().join("model"));
        let session = dir.path().join("session.json");
        let mut report = json!({"model":"Ternary-Bonsai-2-2B","model_commitment":"24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e",
            "phase":"ready","ready":true,"verified_ticks":1,"max_ticks":2,"prompt":"private",
            "updated_unix_s":SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs()});
        fs::write(&session, report.to_string()).unwrap();
        assert_eq!(model.status(&session)["ready"], false);
        fs::write(&model.path, b"gguf").unwrap();
        let result = model.status(&session);
        assert_eq!(result["ready"], true);
        assert!(result.get("prompt").is_none());
        assert_eq!(result["gguf_sha256"], model.expected);
        let new = dir.path().join("new");
        fs::write(&new, b"oops").unwrap();
        fs::rename(new, &model.path).unwrap();
        assert_eq!(model.status(&session)["ready"], false);
        assert!(matches!(model.cached.get(), Some((_, false))));
        assert!(!model.present().unwrap());
        fs::write(&model.path, b"gguf").unwrap();
        report["updated_unix_s"] = json!(0);
        fs::write(&session, report.to_string()).unwrap();
        assert_eq!(model.status(&session)["phase"], "unavailable");
    }

    #[test]
    fn only_configured_peer_can_observe_status() {
        let dir = tempfile::tempdir().unwrap();
        let model = fixture(dir.path().join("model"));
        let server = TcpListener::bind("127.0.0.1:0").unwrap();
        for (gateway, allowed) in [("127.0.0.2", false), ("127.0.0.1", true)] {
            let mut client = TcpStream::connect(server.local_addr().unwrap()).unwrap();
            client
                .write_all(b"GET /status HTTP/1.1\r\nHost: localhost\r\n\r\n")
                .unwrap();
            model
                .serve(
                    server.accept().unwrap().0,
                    gateway.parse().unwrap(),
                    dir.path(),
                )
                .unwrap();
            let mut response = String::new();
            let _ = client.read_to_string(&mut response);
            if allowed {
                assert!(response.contains("Cache-Control: no-store"));
                assert!(response.contains("Connection: close"));
                assert!(response.contains(r#""ready":false"#));
            } else {
                assert!(response.is_empty());
            }
        }
    }
}
