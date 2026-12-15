//! An epoch is the operator's retry identity. Keep the full state fence,
//! including both private directories, across exactly one rollover.
use super::*;

impl Replica {
    pub(super) fn seal_epoch(&self, expected: Option<u64>) -> Result<u64, DeadDropError> {
        let mut manager = lock_board(&self.manager)?;
        let epoch = manager.active().epoch();
        if let Some(want) = expected {
            if epoch != want {
                return Err(DeadDropError::EpochMismatch { have: epoch, want });
            }
        }
        for d in [&self.discovery, &self.handshake].into_iter().flatten() {
            lock_board(d)?.seal();
        }
        manager.seal();
        Ok(epoch)
    }

    pub(super) fn state_at(&self, epoch: Option<u64>) -> Result<Vec<u8>, DeadDropError> {
        let manager = lock_board(&self.manager)?;
        let active = manager.active().epoch();
        let requested = epoch.unwrap_or(active);
        let digest = if requested == active {
            self.state_digest_locked(&manager)?
        } else {
            lock_board(&self.last_fence)?
                .as_ref()
                .filter(|(at, _)| *at == requested)
                .map(|(_, d)| *d)
                .ok_or(DeadDropError::EpochMismatch {
                    have: active,
                    want: requested,
                })?
        };
        Ok([&requested.to_le_bytes()[..], &digest].concat())
    }

    pub(super) fn sync_entry_bytes(&self, kind: u8) -> Result<usize, DeadDropError> {
        if kind == SYNC_BOARD {
            return Ok(lock_board(&self.manager)?.active().slot_bytes());
        }
        let d = lock_board(self.directory(sync_directory(kind)?)?)?;
        d.active()
            .rows_per_bucket()
            .checked_mul(d.active().row_bytes())
            .ok_or(DeadDropError::BadParams("overflow in directory shape"))
    }
}

// Leave room for the entry count and per-entry framing. Permit a single
// larger object, so a large result can still be transferred independently.
pub(super) fn chunk_size(width: usize) -> usize {
    ((SYNC_CHUNK_BYTES - 4) / width.saturating_add(8)).max(1)
}

fn observe(replicas: [SocketAddr; 2]) -> Result<[EpochMeta; 2], DropError> {
    if replicas[0] == replicas[1] {
        return Err(DropError::ReplicaMismatch);
    }
    let (a, b) = both(|| epoch_meta(replicas[0]), || epoch_meta(replicas[1]));
    let pair = [a?, b?];
    if pair[0].n_slots != pair[1].n_slots || pair[0].slot_bytes != pair[1].slot_bytes {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(pair)
}

pub(super) fn next(
    replicas: [SocketAddr; 2],
    tokens: &[ReplicaTokens; 2],
) -> Result<RolloverMeta, DropError> {
    let state = observe(replicas)?;
    advance(replicas, tokens, state[0].epoch.min(state[1].epoch), state)
}

/// Roll exactly the specified epoch, including a retry after either or both
/// replies went missing. Only the open epoch and its immediate predecessor
/// are recognized. Save the requested epoch before sending the first call.
pub fn rollover_replicated_at(
    replicas: [SocketAddr; 2],
    tokens: &[ReplicaTokens; 2],
    epoch: u64,
) -> Result<RolloverMeta, DropError> {
    advance(replicas, tokens, epoch, observe(replicas)?)
}

fn advance(
    replicas: [SocketAddr; 2],
    tokens: &[ReplicaTokens; 2],
    epoch: u64,
    state: [EpochMeta; 2],
) -> Result<RolloverMeta, DropError> {
    let active = epoch
        .checked_add(1)
        .ok_or(DropError::Protocol("epoch overflow"))?;
    if state.iter().any(|m| m.epoch != epoch && m.epoch != active) {
        return Err(DropError::ReplicaMismatch);
    }
    // Never seal a leader's next epoch. The /seal argument also checks the
    // epoch under its board lock in case another operator advanced meanwhile.
    let seal = |r: usize| -> Result<(), DropError> {
        if state[r].epoch == epoch {
            let sealed =
                admin_request(replicas[r], "/seal", &tokens[r].admin, &epoch.to_le_bytes())?;
            if sealed != epoch.to_le_bytes() {
                return Err(DropError::ReplicaMismatch);
            }
        }
        Ok(())
    };
    let (left, right) = both(|| seal(0), || seal(1));
    left?;
    right?;
    if state.iter().all(|m| m.epoch == epoch) {
        reconcile_replicated_with_admin_token(replicas, tokens)?;
    }
    let check = |r: usize| {
        admin_request(
            replicas[r],
            "/sync-state",
            &tokens[r].admin,
            &epoch.to_le_bytes(),
        )
    };
    let (a, b) = both(|| check(0), || check(1));
    let (a, b) = (a?, b?);
    if a != b || a.len() != 40 || a[..8] != epoch.to_le_bytes() {
        return Err(DropError::ReplicaMismatch);
    }
    let fence = &a[8..];
    // A previously successful leg only returns its saved immutable result.
    let freeze = |i: usize| {
        rollover_request(
            replicas[i],
            &[ROLLOVER_AUTH_MAGIC.as_slice(), &tokens[i].admin, fence].concat(),
        )
    };
    let (a, b) = both(|| freeze(0), || freeze(1));
    // A transport error can happen after commit. Re-observe each replica
    // independently before retrying the exact same fence on that leg.
    let reconcile = |i: usize, r: Result<RolloverMeta, DropError>| match r {
        Err(DropError::Io(_)) => {
            let meta = epoch_meta(replicas[i])?;
            if meta.epoch != epoch && meta.epoch != active {
                return Err(DropError::ReplicaMismatch);
            }
            freeze(i)
        }
        other => other,
    };
    let (a, b) = (reconcile(0, a)?, reconcile(1, b)?);
    if a != b || a.frozen_epoch != epoch || a.active_epoch != active {
        return Err(DropError::ReplicaMismatch);
    }
    for meta in observe(replicas)? {
        if meta.epoch != active
            || !meta.frozen_epochs.iter().any(|f| {
                f.epoch == epoch
                    && f.digest == a.digest
                    && f.n_slots == a.n_slots
                    && f.slot_bytes == a.slot_bytes
            })
        {
            return Err(DropError::ReplicaMismatch);
        }
    }
    Ok(a)
}

// Validate the response without allocating another copy of every payload.
// The receiving peer performs the usual content and row checks on merge.
pub(super) fn valid_entries(raw: &[u8], expected: &[u32], width: usize) -> bool {
    if read_u32_le(raw, 0) != Some(expected.len() as u32) || expected.len() > chunk_size(width) {
        return false;
    }
    let mut bytes = &raw[4..];
    for &idx in expected {
        if read_u32_le(bytes, 0) != Some(idx) {
            return false;
        }
        let Some(size) = read_u32_le(bytes, 4).map(|s| s as usize) else {
            return false;
        };
        if size > width || size > bytes.len() - 8 {
            return false;
        }
        bytes = &bytes[8 + size..];
    }
    bytes.is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dead_drop::{discovery::DISCOVERY_ROW_BYTES, os_rng};
    use dregg_tab::StackTabPayer;

    const OPS: [ReplicaTokens; 2] = [
        ReplicaTokens {
            admin: [1; 32],
            sync: [2; 32],
        },
        ReplicaTokens {
            admin: [3; 32],
            sync: [4; 32],
        },
    ];

    fn spawn(server: Replica, ops: ReplicaTokens) -> (SocketAddr, Arc<Replica>) {
        let replica = Arc::new(server.with_admin_tokens(ops.admin, ops.sync).unwrap());
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let background = replica.clone();
        std::thread::spawn(move || background.serve(listener).unwrap());
        (addr, replica)
    }

    #[test]
    fn delivery_retries_either_fenced_leg_without_sealing_the_next_epoch() {
        for leader in [0, 1] {
            let pair = OPS.map(|ops| {
                spawn(
                    Replica::new(Board::new(9, 16, 128).unwrap(), None)
                        .with_discovery(8, 2)
                        .unwrap()
                        .with_handshake(8, 1)
                        .unwrap(),
                    ops,
                )
            });
            let peers = pair.each_ref().map(|entry| entry.0);
            let ticket = submit(peers, b"one immutable object").unwrap();
            for (_, r) in &pair {
                r.seal_direct().unwrap();
            }
            let fence = pair[leader].1.state_digest().unwrap();
            // The leader committed but the operator lost its reply. The
            // peer's rollover was never dispatched. New work is now live.
            pair[leader].1.rollover_fenced(Some(&fence)).unwrap();
            post(peers[leader], b"new work").unwrap();
            let m = rollover_replicated_with_admin_token(peers, &OPS).unwrap();
            assert_eq!((m.frozen_epoch, m.active_epoch, m.filled), (9, 10, 1));
            // Both replies could have gone missing too. The explicit pin
            // makes the next attempt unambiguous even at matching heads.
            assert_eq!(rollover_replicated_at(peers, &OPS, 9).unwrap(), m);
            assert!(rollover_replicated_at(peers, &OPS, 8).is_err());
            for addr in peers {
                post(addr, b"still open").unwrap();
            }
            let sealed = pickup_dpf_tcp(peers, &ticket.receipt, &mut os_rng()).unwrap();
            assert_eq!(
                unseal(&ticket.key, 9, &sealed).unwrap(),
                b"one immutable object"
            );
        }
    }

    #[test]
    fn delivery_resume_checks_the_entire_private_directory_fence() {
        let [(a, ra), (b, rb)] = OPS.map(|ops| {
            spawn(
                Replica::new(Board::new(25, 8, 128).unwrap(), None)
                    .with_discovery(8, 1)
                    .unwrap(),
                ops,
            )
        });
        ra.directory_deposit_direct(DropDirectory::Notes, 25, &[1], &[11; DISCOVERY_ROW_BYTES])
            .unwrap();
        ra.seal_direct().unwrap();
        rb.seal_direct().unwrap();
        let fence = ra.state_digest().unwrap();
        ra.rollover_fenced(Some(&fence)).unwrap();
        assert!(matches!(
            rollover_replicated_at([a, b], &OPS, 25),
            Err(DropError::ReplicaMismatch)
        ));
        assert_eq!(epoch_meta(b).unwrap().epoch, 25);
        post(a, b"leader still writable").unwrap();
    }

    #[test]
    fn delivery_sync_bounds_payload_batches_by_scope_width() {
        for width in [128, 4096, 4352, 262208, 524288, 2097152] {
            let n = chunk_size(width);
            assert!(n == 1 || 4 + n * (8 + width) <= SYNC_CHUNK_BYTES);
            assert!(4 + (n + 1) * (8 + width) > SYNC_CHUNK_BYTES);
        }
        let width = 262208;
        let r = Replica::new(Board::new(7, 16, width).unwrap(), None)
            .with_discovery(8, 2048)
            .unwrap();
        assert_eq!(chunk_size(width), 3);
        assert_eq!(r.sync_entry_bytes(SYNC_NOTES).unwrap(), 524288);
        for i in 0..3 {
            r.post_at_direct(7, i, &[i as u8; 20]).unwrap();
        }
        assert!(r.sync_fetch_direct(SYNC_BOARD, 7, &[0, 1, 2, 3]).is_err());
        assert!(r.sync_fetch_direct(SYNC_NOTES, 7, &[0, 1]).is_err());
        let indices = [0, 1, 2];
        let response = encode_entries(&r.sync_fetch_direct(SYNC_BOARD, 7, &indices).unwrap());
        assert_eq!(response.len(), 4 + 3 * (8 + width));
        assert!(valid_entries(&response, &indices, width));
        assert!(!valid_entries(&response, &[1, 0, 2], width));
        assert!(!valid_entries(&response, &indices, width - 1));
        assert!(!valid_entries(&response[1..], &indices, width));
        let (a, ra) = spawn(r, OPS[0]);
        let (b, rb) = spawn(
            Replica::new(Board::new(7, 16, width).unwrap(), None)
                .with_discovery(8, 2048)
                .unwrap(),
            OPS[1],
        );
        for i in 3..10 {
            let writer = if i % 2 == 0 { &ra } else { &rb };
            writer.post_at_direct(7, i, &[i as u8; 20]).unwrap();
        }
        for i in 0..4 {
            ra.directory_deposit_direct(
                DropDirectory::Notes,
                7,
                &[i],
                &[i as u8 + 1; DISCOVERY_ROW_BYTES],
            )
            .unwrap();
        }
        ra.seal_direct().unwrap();
        rb.seal_direct().unwrap();
        assert_eq!(
            reconcile_replicated_with_admin_token([a, b], &OPS).unwrap(),
            14
        );
        assert_eq!(ra.state_digest().unwrap(), rb.state_digest().unwrap());
    }

    #[test]
    fn delivery_every_pir_route_accepts_per_replica_ticks() {
        let [(a, mut pa), (b, mut pb)] = OPS.map(|ops| {
            let tab = ops.admin;
            let (payer, root) = StackTabPayer::new(tab, [2; 32], [3; 32], 8, [4; 32]).unwrap();
            let verifier = TabTickVerifier::new(tab, [2; 32], [3; 32], root, 8, 1, 1).unwrap();
            let mut board = Board::new(15, 8, 128).unwrap();
            board.post(b"first").unwrap();
            board.post(b"second").unwrap();
            let r = Replica::new(board, None).with_tab_tick_admission(verifier);
            r.rollover_direct().unwrap();
            (spawn(r, ops).0, payer)
        });
        let peers = [a, b];
        let first = Receipt {
            epoch: 15,
            slot: 0,
            address: content_address(15, b"first"),
        };
        let second = Receipt {
            epoch: 15,
            slot: 1,
            address: content_address(15, b"second"),
        };
        let mut rng = os_rng();
        macro_rules! unpaid {
            ($r:expr) => {
                assert!(matches!($r, Err(DropError::Http { status: 402, .. })))
            };
        }
        unpaid!(pickup_xor_tcp(peers, &first, &mut rng));
        unpaid!(pickup_dpf_tcp(peers, &first, &mut rng));
        unpaid!(pickup_dpf_batch_tcp(peers, &[first, second], &mut rng));
        unpaid!(pickup_rlwe_tcp(a, &first, &mut rng));
        let x = pa.issue_tick(1).unwrap().to_wire_bytes();
        let y = pb.issue_tick(1).unwrap().to_wire_bytes();
        assert_eq!(
            pickup_xor_tcp_with_credentials(peers, [&x, &y], &first, &mut rng).unwrap(),
            b"first"
        );
        let x = pa.issue_tick(2).unwrap().to_wire_bytes();
        let y = pb.issue_tick(2).unwrap().to_wire_bytes();
        assert_eq!(
            pickup_dpf_tcp_with_credentials(peers, [&x, &y], &second, &mut rng).unwrap(),
            b"second"
        );
        let x = pa.issue_tick(3).unwrap().to_wire_bytes();
        let y = pb.issue_tick(3).unwrap().to_wire_bytes();
        assert_eq!(
            pickup_dpf_batch_tcp_with_credentials(peers, [&x, &y], &[first, second], &mut rng)
                .unwrap(),
            vec![b"first".to_vec(), b"second".to_vec()]
        );
        let x = pa.issue_tick(4).unwrap().to_wire_bytes();
        assert_eq!(
            pickup_rlwe_tcp_with_credential(a, &x, &first, &mut rng).unwrap(),
            b"first"
        );
        unpaid!(pickup_rlwe_tcp_with_credential(a, &x, &first, &mut rng));
    }
}
