// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Serve one assigned custodian on its configured Noise endpoint.
use dreggference_node::custody_mesh::{read_placement, serve};
use solana_keypair::read_keypair_file;
use solana_signer::Signer;
use std::{net::TcpListener, path::PathBuf};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [placement, keyfile] = args.as_slice() else {
        return Err("usage: dreggference-custody PLACEMENT.json OPERATOR_KEYPAIR.json".into());
    };
    let p = read_placement(placement)?;
    let key = read_keypair_file(keyfile)?;
    let role = p
        .committee
        .iter()
        .position(|pk| pk == key.pubkey().as_array())
        .ok_or("key is absent from committee")?;
    let listener = TcpListener::bind(p.endpoints[role])?;
    serve(p, role, key, listener)?;
    Ok(())
}
