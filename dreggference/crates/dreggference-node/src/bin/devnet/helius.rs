// SPDX-License-Identifier: AGPL-3.0-or-later
use std::{fs, path::PathBuf};
use zeroize::Zeroizing;

/// The private URL only lives in memory. Config and HTTP status contain the public endpoint.
pub fn helius_endpoint() -> Result<String, String> {
    let home = std::env::var_os("HOME").ok_or("missing HOME")?;
    let key = Zeroizing::new(
        fs::read_to_string(PathBuf::from(home).join(".helius-key"))
            .map_err(|_| "unable to load Devnet RPC credential")?,
    );
    let token = key.trim();
    if token.is_empty()
        || !token
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"-_".contains(&b))
    {
        return Err("invalid Devnet RPC credential".into());
    }
    Ok(format!("https://devnet.helius-rpc.com/?api-key={token}"))
}
