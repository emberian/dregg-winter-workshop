// SPDX-License-Identifier: AGPL-3.0-or-later
//! Serves only the `/v1/lab/*` routes on loopback, for working on the web workbench without a
//! devnet daemon (which needs RPC and a funded relayer).
//!
//! ```text
//! cargo run -p dreggference-node --example protocol_lab_serve -- 127.0.0.1:47921
//! # then open the web app with ?api=http://127.0.0.1:47921#lab
//! ```

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::thread;

use dreggference_node::protocol_lab::{handle_lab_request, MAX_LAB_BODY_BYTES};
use serde_json::{json, Value};

fn respond(stream: &mut TcpStream, status: u16, body: &Value) {
    let payload = if body.is_null() { String::new() } else { body.to_string() };
    let head = format!(
        "HTTP/1.1 {status} {}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\
         Access-Control-Allow-Origin: *\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\n\
         Access-Control-Allow-Headers: Content-Type, Accept\r\nConnection: close\r\n\r\n",
        if status < 400 { "OK" } else { "Error" },
        payload.len()
    );
    let _ = stream.write_all(head.as_bytes());
    let _ = stream.write_all(payload.as_bytes());
}

fn serve(mut stream: TcpStream) {
    let mut reader = BufReader::new(match stream.try_clone() {
        Ok(s) => s,
        Err(_) => return,
    });
    let mut line = String::new();
    if reader.read_line(&mut line).is_err() {
        return;
    }
    let mut parts = line.split_whitespace();
    let (Some(method), Some(target)) = (parts.next().map(str::to_owned), parts.next().map(str::to_owned)) else {
        return;
    };
    let mut content_len = 0usize;
    loop {
        let mut header = String::new();
        if reader.read_line(&mut header).unwrap_or(0) == 0 || header.trim().is_empty() {
            break;
        }
        if let Some((k, v)) = header.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    if method == "OPTIONS" {
        return respond(&mut stream, 204, &Value::Null);
    }
    if content_len > MAX_LAB_BODY_BYTES {
        return respond(&mut stream, 413, &json!({"error": "body too large"}));
    }
    let mut body = vec![0u8; content_len];
    if reader.read_exact(&mut body).is_err() {
        return respond(&mut stream, 400, &json!({"error": "truncated body"}));
    }
    let path = target.split('?').next().unwrap_or("");
    let (status, resp) = handle_lab_request(&method, path, &body)
        .unwrap_or_else(|| (404, json!({"error": format!("only /v1/lab/* is served here, not {path}")})));
    respond(&mut stream, status, &resp);
}

fn main() {
    let addr = std::env::args().nth(1).unwrap_or_else(|| "127.0.0.1:47921".into());
    let listener = TcpListener::bind(&addr).unwrap_or_else(|e| panic!("bind {addr}: {e}"));
    eprintln!("protocol lab routes on http://{addr}/v1/lab/catalog");
    for stream in listener.incoming().flatten() {
        thread::spawn(move || serve(stream));
    }
}
