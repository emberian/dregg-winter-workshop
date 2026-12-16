use super::*;
use adapter::history::{Transport, Walk};

pub(crate) struct Archive {
    pub height: u64,
    pub headers: Vec<Vec<u8>>,
}

impl Archive {
    pub fn plan(
        &self,
        vm: &LiteSVM,
        relay: &Relay,
        adapter: Address,
        spine: [u8; 32],
        tip: Checkpoint,
        proof: &[u8],
        transport: Transport,
    ) -> Walk {
        let target = self.height.checked_sub(self.headers.len() as u64).unwrap();
        let plan = |budget, corrupt| {
            Walk::plan(
                relay,
                adapter,
                spine,
                tip,
                self.height,
                target,
                budget,
                transport,
                proof,
                |n| vm.minimum_balance_for_rent_exemption(n),
                |n| {
                    let mut bytes = self.headers[(self.height - n) as usize].clone();
                    if corrupt && n == target + 1 {
                        *bytes.last_mut().unwrap() ^= 1;
                    }
                    Ok(bytes)
                },
            )
        };
        assert!(matches!(
            plan(self.headers.len() as u8 - 1, false),
            Err("ancestry budget")
        ));
        assert!(matches!(plan(64, true), Err("header mismatch")));
        assert!(matches!(
            Walk::plan(
                relay,
                adapter,
                spine,
                tip,
                self.height,
                target,
                64,
                transport,
                proof,
                |_| 0,
                |_| Err("missing")
            ),
            Err("missing")
        ));
        plan(64, false).unwrap()
    }
}

pub(super) fn descend(
    vm: &mut LiteSVM,
    relay: &Relay,
    adapter: Address,
    keys: [&Keypair; 2],
    plan: &Walk,
    escrow: Address,
    archive: &Archive,
    proof: &[u8],
    transport: Transport,
) -> Price {
    let mut total = Price {
        packets: 0,
        bytes: 0,
        cu: 0,
        fee: 0,
        peak_cu: 0,
        peak_bytes: 0,
    };
    let mut peak = 0;
    let start = vm.get_account(&escrow);
    let cursor = relay.result;
    let mut pages = plan.remaining(cursor, None).unwrap().to_vec();
    let target = archive.height - archive.headers.len() as u64;
    while let Some((packet, expected)) = pages.first() {
        let mut broken = packet.clone();
        *broken.last_mut().unwrap().data.last_mut().unwrap() ^= 1;
        send_packet(vm, &broken, &keys, false, 0);
        let cost = send_packet(vm, packet, &keys, true, 0);
        peak = peak.max(cost.cu);
        total += cost;
        let observed = vm.get_account(&cursor).unwrap();
        assert_eq!(observed.data, expected.encode());
        assert_eq!(
            observed.lamports,
            vm.minimum_balance_for_rent_exemption(observed.data.len())
        );
        assert_eq!(observed.owner, adapter);
        if total.packets == 1 {
            // The relay may abort even after losing access to the archive.
            let mut stopped = vm.clone();
            send_packet(&mut stopped, &[relay.close(adapter)], &keys, true, 0);
            assert_eq!(stopped.get_balance(&cursor).unwrap_or(0), 0);
            assert_eq!(stopped.get_account(&escrow), start);
            // A cursor cannot be substituted for the independently retained
            // checkpoint to restart the link budget.
            let other = Keypair::new();
            let mut substituted = packet.clone();
            for ix in &mut substituted {
                ix.accounts[1].pubkey = other.pubkey();
            }
            substituted.last_mut().unwrap().accounts[0].pubkey = cursor;
            send_packet(vm, &substituted, &[keys[0], &other], false, 0);
        }
        // Replay with fresh blockhash. Neither the cursor nor the reservation may change.
        send_packet(vm, packet, &keys, false, 0);
        assert_eq!(vm.get_account(&escrow), start);
        assert!(plan
            .remaining(cursor, Some((Address::new_unique(), &observed.data)))
            .is_err());
        let mut damaged = observed.data.clone();
        damaged[40] ^= 1;
        assert!(plan.remaining(cursor, Some((adapter, &damaged))).is_err());
        let remaining = plan
            .remaining(cursor, Some((adapter, &observed.data)))
            .unwrap();
        assert_eq!(remaining.len() + 1, pages.len());
        // Simulate losing both the page reply and every header already
        // consumed. Only future heights are served after restart.
        let fetch = |n| {
            assert!(n <= expected.height && n > target);
            Ok(archive.headers[(archive.height - n) as usize].clone())
        };
        let resume = |bytes: &[u8], mode| {
            Walk::resume(
                relay,
                adapter,
                expected,
                (cursor, adapter, bytes),
                target,
                (expected.height - target) as u8,
                mode,
                proof,
                fetch,
            )
        };
        assert!(resume(&damaged, transport).is_err());
        let cold = resume(&observed.data, transport).unwrap();
        assert_eq!(cold.pin(), plan.pin());
        assert!(cold.remaining(cursor, None).is_err());
        let steps = cold
            .remaining(cursor, Some((adapter, &observed.data)))
            .unwrap();
        assert_eq!(steps, remaining);
        if total.packets == 1 {
            let alternate = if transport == Transport::Raw {
                Transport::Delta
            } else {
                Transport::Raw
            };
            let switched = resume(&observed.data, alternate).unwrap();
            assert_eq!(switched.pin(), cold.pin());
            let mut fork = vm.clone();
            for (ixs, state) in switched
                .remaining(cursor, Some((adapter, &observed.data)))
                .unwrap()
            {
                send_packet(&mut fork, ixs, &keys, true, 0);
                assert_eq!(fork.get_account(&cursor).unwrap().data, state.encode());
            }
        }
        pages = steps.to_vec();
    }
    eprintln!(
        "archive peak_cu={peak} cursor_rent={} {total:?}",
        vm.get_balance(&cursor).unwrap()
    );
    total
}
