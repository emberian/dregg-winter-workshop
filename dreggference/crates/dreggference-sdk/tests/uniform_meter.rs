// SPDX-License-Identifier: AGPL-3.0-or-later
//! Literal enumeration independent of the factored SBF formulas.
//! Both kernels operate on caller-supplied challenges, with no custody.
use dreggference_sdk::pool_tab::build_zk_tx_v1;
use dsig_solana_wire::field::{fill_eq_table_f, Ext5 as F, SlabExt};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[derive(Default, Debug)]
struct Price {
    packets: usize,
    bytes: usize,
    max_bytes: usize,
    cu: u64,
    peak: u64,
}
fn send(vm: &mut LiteSVM, payer: &Keypair, ixs: &[Instruction], cost: &mut Price) -> u64 {
    vm.expire_blockhash();
    let tx = build_zk_tx_v1(
        ixs,
        &payer.pubkey(),
        &[payer],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let bytes = tx.message.serialize().len() + tx.signatures.len() * 64;
    assert!(bytes <= 4096);
    let meta = vm
        .send_transaction(tx)
        .unwrap_or_else(|e| panic!("packet {} {:?} {:?}", cost.packets, e.err, e.meta.logs));
    let cu = meta.compute_units_consumed;
    cost.packets += 1;
    cost.bytes += bytes;
    cost.max_bytes = cost.max_bytes.max(bytes);
    cost.cu += cu;
    cost.peak = cost.peak.max(cu);
    cu
}
fn reject(vm: &mut LiteSVM, payer: &Keypair, ix: Instruction) {
    vm.expire_blockhash();
    let tx = build_zk_tx_v1(
        &[ix],
        &payer.pubkey(),
        &[payer],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let e = vm.send_transaction(tx).expect_err("unexpected success");
    assert!(
        e.meta.compute_units_consumed < 1_400_000,
        "budget exhaustion"
    );
}

fn address(aligned: bool, p: usize, state: usize, j: usize) -> Option<usize> {
    let base = 128 * if p < 43 { p } else { p - 32 };
    if state > 0 {
        return Some(base + 32 * (state - 1) + j);
    }
    if j >= 17 {
        return None;
    }
    Some(
        base + if aligned {
            if j == 16 {
                27
            } else {
                32 * (j / 4) + 28 + j % 4
            }
        } else {
            32 * (j / 7) + 25 + j % 7
        },
    )
}

fn table(r: &[F]) -> Vec<F> {
    let mut t = vec![F::ZERO; 1 << r.len()];
    fill_eq_table_f(r, &mut t);
    t
}

fn dense(aligned: bool, v: &[F; 54]) -> F {
    let words = table(&v[6..19]);
    let bits = table(&v[..6]);
    let mut acc = F::ZERO;
    for direction in 0..2 {
        let i = 20 + 17 * direction;
        let w = table(&v[i + 6..i + 17]);
        let bit = bits
            .iter()
            .zip(table(&v[i..i + 6]))
            .fold(F::ZERO, |x, (&a, b)| x ^ a * b);
        for seg in 0..4 {
            let mut value = F::ZERO;
            for p in 0..64 {
                for j in 0..25 {
                    if let Some(k) = address(aligned, p, seg + direction, j) {
                        value ^= w[32 * p + j] * words[k];
                    }
                }
            }
            acc = acc * v[19] ^ bit * value;
        }
    }
    acc
}

#[test]
fn distinct_rate_and_state_addresses() {
    for layout in [false, true] {
        let mut seen = [false; 8192];
        for p in 0..64 {
            for s in 0..5 {
                for j in 0..25 {
                    let k = address(layout, p, s, j);
                    if p >= 43 {
                        assert_eq!(k, address(layout, p - 32, s, j))
                    } else if let Some(i) = k {
                        assert!(!seen[i]);
                        seen[i] = true;
                    }
                }
            }
        }
        assert_eq!(seen.into_iter().filter(|x| *x).count(), 43 * 117);
    }
}

#[test]
#[ignore = "isolated GF320 address meter, see scripts/check-solana-uniform"]
fn signed_uniform_gather() {
    let pid = Address::new_unique();
    let payer = Keypair::new();
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(pid, std::env::var("UNIFORM_METER_SO").unwrap())
        .unwrap();
    vm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let mut state = 0x739c1498f5b7a40bu64;
    let mut draw = || {
        F(core::array::from_fn(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        }))
    };
    for layout in [false, true] {
        let mut cost = Price::default();
        let random = core::array::from_fn::<_, 54, _>(|_| draw());
        for (port, lane) in [(0, 0), (42, 15), (43, 16), (63, 17), (32, 24), (11, 9)] {
            let mut v = random;
            if port != 0 {
                let set = |r: &mut [F], n: usize| {
                    for (i, a) in r.iter_mut().enumerate() {
                        *a = if n >> i & 1 != 0 { F::ONE } else { F::ZERO }
                    }
                };
                set(&mut v[26..31], lane);
                set(&mut v[31..37], port);
                set(&mut v[6..19], address(layout, port, 0, lane).unwrap_or(27));
            }
            let expected = dense(layout, &v);
            let mut data = vec![0; 55 * 40 + 1];
            data[0] = layout as u8;
            for (i, a) in v.into_iter().chain([expected]).enumerate() {
                a.write_le(&mut data, 1 + i * 40);
            }
            let mut ix = Instruction {
                program_id: pid,
                accounts: vec![],
                data,
            };
            send(&mut vm, &payer, std::slice::from_ref(&ix), &mut cost);
            *ix.data.last_mut().unwrap() ^= 1;
            reject(&mut vm, &payer, ix);
        }
        eprintln!("uniform GF320 aligned={layout} {cost:?}");
    }
}
