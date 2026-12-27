// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native SDK entry point for the same authenticated, three-table exchange
//! used by the browser. Read the snapshot once and call `Records::ask` with
//! the locally resolved key. The pending query consumes the whole response.
//! An individual phase cannot be sent or decrypted through this API.

use super::active::Records;
use super::{sha256, Digest50, DirectoryRoot};

pub use super::active::{Asked as Query, Described, RecordServer as CompactServer};

/// The certificate binds both the descriptor bytes and the directory state.
/// Check both pins before any query, including for an empty snapshot.
pub fn read(
    bytes: &[u8],
    pin: &[u8; 32],
    trusted_root: &DirectoryRoot,
    trusted_dir_state_commit: &Digest50,
) -> Option<Records> {
    if bytes.len() > super::active::MAX_DESCRIPTOR || &sha256(bytes) != pin {
        return None;
    }
    Records::read_pinned(bytes, trusted_root, trusted_dir_state_commit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vpir::{EpochContext, VpirSnapshot};

    #[test]
    fn empty_directory_checks_the_account_pin_and_sends_all_queries() {
        let context = EpochContext { queue_head: [0; 50], toprf_key_commit: [1; 50], batch_seq: 0 };
        let mut snapshot = VpirSnapshot::living([2; 32], 0, context, vec![]).unwrap();
        // ObliviousDirectoryAccount's independently computed E3 depth-32 Merkle genesis vector.
        let digest = snapshot.dir_state_commit().unwrap();
        let hex: String = digest.iter().map(|x| format!("{x:02x}")).collect();
        assert_eq!(hex, "0631780421a99a188f728528f1ad500e5363377a92e135276f1fe4c1156f63afaefdb5741a566173629fb4abddfbd124c111");
        snapshot.context.toprf_key_commit = [0; 50];
        let state = snapshot.dir_state_commit().unwrap();
        let server = CompactServer::from_snapshot(&snapshot, None).unwrap();
        let bytes = &server.descriptor;
        let pin = sha256(bytes);
        assert!(read(bytes, &pin, &snapshot.root, &digest).is_none());
        assert!(read(bytes, &[0; 32], &snapshot.root, &state).is_none());
        let records = read(bytes, &pin, &snapshot.root, &state).unwrap();
        let (wire, query) = records.ask(&[7; 50], &[8; 32]).unwrap();
        let reply = server.answer(&wire).unwrap();
        assert_eq!(query.finish(&reply).unwrap(), None);
    }
}
