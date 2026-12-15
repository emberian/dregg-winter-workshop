//! Run via scripts/check-payouts. The portal module is the current source.
//! Only its dependencies come from warm libraries.
pub use original::*;
pub mod anchor_powercall;

use anchor_powercall::{AnchorPortalHost, AsyncPowercallRequest, PowercallStatus};
fn main() {
    let mut count = 0;
    let mut commits = 0;
    for row in std::io::stdin().lines() {
        let row = row.unwrap();
        let cols: Vec<_> = row.split(',').collect();
        assert_eq!(cols.len(), 9, "{row}");
        let n = |i:usize| cols[i].parse::<u128>().unwrap();
        let flag = |i:usize| cols[i].parse::<bool>().unwrap();
        let caller = [1; 32];
        let target = [2; 32];
        let callback = if flag(0) { target } else { [3; 32] };
        let mut host = AnchorPortalHost::new([4; 32], 10, 6, false).unwrap();
        for owner in [target, [3; 32]] {
            host.credit_caller_balance(owner, 1, n(1)).unwrap();
        }
        host.credit_caller_balance(caller, 1, n(2)).unwrap();
        let id = host.powercall_send_async(AsyncPowercallRequest {
            caller, target_cell_or_class:target, callback_target:callback, method_tag:[5;32],
            payload:vec![], attached_asset:1, attached_amount:n(2), return_asset:1,
            min_return_floor:0, expiry_era:25, bus_salt:[1,2,3,4],
        }).unwrap().soon_id;
        let result = host.fulfill_powercall(id,n(3),[7;48],|_,_,_,_|flag(4));
        assert_eq!(result.is_ok(),flag(5),"{row}");
        assert_eq!(host.caller_balance(&target,1),n(6),"{row}");
        assert_eq!(host.caller_balance(&[3;32],1),n(7),"{row}");
        let pending = host.async_powercall(id).unwrap().status == PowercallStatus::Pending;
        assert_eq!(pending,!flag(5),"{row}");
        if !pending {
            commits+=1;
            assert!(host.fulfill_powercall(id,n(3),[7;48],|_,_,_,_|true).is_err());
        }
        // Independent observable for escrow. The old caller can obtain
        // exactly the uncommitted amount when the clock reaches expiry.
        let refunds = host.advance_era(25).unwrap();
        assert_eq!(refunds.len(),usize::from(pending),"{row}");
        assert_eq!(host.caller_balance(&caller,1),n(8),"{row}");
        assert!(host.advance_era(26).unwrap().is_empty());
        count+=1;
    }
    assert_eq!(count,864);
    println!("{count} Lean/Rust agreements, {commits} accepted, {} refused",count-commits);
}
