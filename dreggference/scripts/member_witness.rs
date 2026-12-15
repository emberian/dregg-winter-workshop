// Deterministic local test data only. No user witness is ever read.
use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf};
use dreggference_wire::pool5_joinsplit_evm::*;
use std::io::{self, Write};

fn main() {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for scenario in 0..3 {
        let owner = |i: u8| pool5_owner_root(&pool5_pk_prf(&[i; 32]), &[i + 1; 32]);
        let asset = if scenario == 0 {
            [0; 32]
        } else {
            address_word(&[0xA0; 20])
        };
        let a = EvmNote::standard(asset, 700_000_000_000_000_000_000, owner(1), [0x11; 24]);
        let b = EvmNote::standard(
            asset,
            if scenario == 2 {
                0
            } else {
                500_000_000_000_000_000_000
            },
            owner(7),
            [0x22; 24],
        );
        let mut leaves = vec![[0x99; 32]; 259];
        leaves[17] = a.commitment();
        if scenario != 2 {
            leaves[258] = b.commitment();
        }
        let (root, paths) = evm_tree_paths(16, &leaves);
        let input = |i: u8, n: EvmNote, idx: usize| Pool5JoinSplitEvmInput {
            is_dummy: n.amount == 0,
            sk_spend: [i; 32],
            guardian_policy_root: [i + 1; 32],
            note: n,
            leaf_idx: idx as u64,
            path: paths[idx].clone(),
        };
        let value = a.amount + b.amount;
        let public = if scenario == 0 {
            0
        } else if scenario == 1 {
            value / 3
        } else {
            value
        };
        let outputs = [
            value - public - (value - public) / 2,
            (value - public) / 2,
            0,
        ];
        let plan = Pool5JoinSplitEvmWitness {
            depth: 16,
            pool_scope: evm_pool_scope(1, &[0x77; 20], &[1; 32]),
            pool_root: root,
            tx_asset: asset,
            inputs: [input(1, a, 17), input(7, b, 258)],
            outputs: std::array::from_fn(|i| {
                EvmNote::standard(asset, outputs[i], owner(11 + i as u8), [20 + i as u8; 24])
            }),
            pub_out: public,
            recipient: if public == 0 { [0; 20] } else { [0xdd; 20] },
            memo_hash: [0xee; 32],
        };
        let (stmt, _, w) = plan.build_quarter_trace().unwrap();
        assert_eq!(stmt.public_words(), w[..44]);
        for &x in w.iter() {
            out.write_all(&x.to_le_bytes()).unwrap();
        }
    }
}
