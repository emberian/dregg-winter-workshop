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
) -> Price {
    let mut total = Price {
        packets: 0,
        bytes: 0,
        cu: 0,
        fee: 0,
    };
    let mut peak = 0;
    let start = vm.get_account(&escrow);
    let cursor = relay.result;
    let mut pages = plan.remaining(cursor, None).unwrap();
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
        pages = remaining;
    }
    eprintln!(
        "archive peak_cu={peak} cursor_rent={} {total:?}",
        vm.get_balance(&cursor).unwrap()
    );
    total
}
