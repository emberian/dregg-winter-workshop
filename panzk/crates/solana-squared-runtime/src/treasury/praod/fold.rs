// SPDX-License-Identifier: AGPL-3.0-or-later
//! Factor equal-price lots, then prove the resulting **natural-number** payment.
//! SLBC search and replay give a candidate and a witness order. Only the
//! finder-named Ratchets derivation in the contract book authorizes a prize.
use super::*;
use panzk_zkvm::solana_squared::{bounty_hunter, word_ratchet};
use panzk_zkvm::named_goal::name_theorem;
use panzk_zkvm::proof_compiler::ProofCompiler;
use panzk_zkvm::ratchet_floor::RatchetInterface;
use panzk_zkvm::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};

/// Compile the payment increment, keeping each pass's share in a distinct
/// slot. The expansion of each gate is the one word_ratchet::read checks.
/// Public slots are the shares, the shared price, and the final sum.
/// Product high halves and intermediate pins are private.
fn priced_lots(n: u32) -> Result<[Vec<u8>; 2], String> {
    use bounty_hunter::{Circuit, Def, Kind, Order};
    if !matches!(n, 2 | 4 | 8) { return Err("expected 2, 4 or 8 lots".into()); }
    let push = |out: &mut Vec<u8>, x: u32| out.extend(x.to_le_bytes());
    let mut code = b"SLBC".to_vec();
    for x in [1, 4 * n, n + 2, n - 1, n, 0, 0].into_iter().chain(0..=n).chain([4 * n - 1]) {
        push(&mut code, x);
    }
    let form = |out: &mut Vec<u8>, terms: &[(u32, u8)]| {
        out.extend(0u64.to_le_bytes());
        push(out, terms.len() as u32);
        for &(word, doubled) in terms {
            push(out, word);
            out.extend([doubled, doubled]); // Id, or Sll(1)
        }
    };
    let low = |i: u32| n + 1 + 2 * i;
    let mut defs: Vec<_> = (0..n).map(|row| Def::Mul { row }).collect();
    let mut a = low(0);
    for i in 1..n {
        let (b, s) = (low(i), 3 * n + i);
        form(&mut code, &[(b, 1), (s, 1)]);
        form(&mut code, &[(a, 1), (s, 1)]);
        form(&mut code, &[(a, 1), (b, 1), (a, 0), (b, 0), (s, 1), (s, 0)]);
        defs.push(Def::Word { kind: Kind::Sum, x: s, row: i - 1 });
        a = s;
    }
    for i in 0..n {
        for w in [i, n, low(i), low(i) + 1] {
            form(&mut code, &[(w, 0)]);
        }
    }
    let order = Order { inputs: (0..=n).map(|i| (i, i)).collect(), defs };
    let circuit = Circuit::decode(&code).map_err(why)?;
    Ok([code, order.encode(&circuit)])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaymentFold {
    unit: u64,
    share: u64,
    rows: u64,
    combined: u64,
    /// The rows of the circuit that it folds to.
    once: u64,
}

impl PaymentFold {
    /// Recognize exactly the two gates used by pay_within. Bound the
    /// number of doublings and the size of each payment before search.
    pub fn search(c: &CircuitDesc, finder: &Root) -> Result<Option<Self>, String> {
        use word_ratchet::Gate::{Add, Mul};
        let [Gate::Mul(Wire::Lit(unit), Wire::Lit(share), Wire::Wit(0)), Gate::Add(Wire::Inp, Wire::Wit(0), Wire::Out)] = c.gates[..] else {
            return Ok(None);
        };
        if !matches!(c.rows, 2 | 4 | 8) || !unit.checked_mul(share).and_then(|n| n.checked_mul(c.rows)).is_some_and(|n| (1..LIMIT).contains(&n)) {
            return Ok(None);
        }
        // Unroll the actual payment, leaving one quantity slot per pass.
        // The price slot is shared. Specialize these slots only after
        // replay, so the optimization must work for independent lots.
        let n = c.rows as usize;
        let [code, order] = priced_lots(n as u32)?;
        let weights = bounty_hunter::Weights::default();
        let Some(up) = bounty_hunter::supercompile_slbc_slrn(&code, &order, &weights).map_err(|e| format!("{e:?}"))? else { return Ok(None) };
        let bytes = address_of(finder);
        let new = (&up.slbc[..], &up.slrn[..]);
        word_ratchet::improvement((&code, &order), new, &up.certificate(&code, &order, &bytes), &bytes, &weights, n + 1)?;
        let program = word_ratchet::read(&bounty_hunter::Circuit::decode(&up.slbc).map_err(why)?, &bounty_hunter::Order::decode(&up.slrn).map_err(why)?)?;
        // Extract only a single product of the price and a computed
        // quantity. Interpret the returned additions in witness order
        // with checked arithmetic, not modulo 2^64.
        let [quantities @ .., price, output] = program.public.as_slice() else { return Ok(None) };
        if quantities.len() != n { return Ok(None) }
        let mut values: std::collections::BTreeMap<_, _> = quantities.iter().map(|i| (*i, share)).collect();
        let Some((Mul { a, b, lo, .. }, sums)) = program.gates.split_last() else { return Ok(None) };
        for gate in sums {
            let Add { a, b, s } = gate else { return Ok(None) };
            let (Some(x), Some(y)) = (values.get(a), values.get(b)) else { return Ok(None) };
            values.insert(*s, x.checked_add(*y).ok_or("combined share overflow")?);
        }
        if lo != output { return Ok(None) }
        let quantity = if a == price { b } else if b == price { a } else { return Ok(None) };
        let Some(&combined) = values.get(quantity) else { return Ok(None) };
        if share.checked_mul(c.rows) != Some(combined) { return Ok(None) }
        let fold = Self { unit, share, rows: c.rows, combined, once: 1 };
        let next = fold.next();
        if !Measure::of(&next).ratchets(&Measure::of(c)) { return Ok(None) }
        // The constructive witnesses are the constant product on each
        // row. Check the actual payment solver as well as the theorem.
        for by in [c, &next] {
            by.solve(0, unit * combined).and_then(|w| by.wires_of(&w)).map_err(|e| format!("{e:?}"))?;
        }
        Ok(Some(fold))
    }

    /// The fold of the payment `c` to the circuit `next` that somebody brings: `rows` passes of `unit × share` to fewer passes of `unit × combined`, each a
    /// power of two. Nothing here says that the two pay the same: a fold whose passes add up to another sum is one too, and the kernel refuses its derivation
    /// ([`Self::finding`]). `None` where either circuit is of another form.
    pub fn toward(c: &CircuitDesc, next: &CircuitDesc) -> Option<Self> {
        let pay = |c: &CircuitDesc| match c.gates[..] {
            [Gate::Mul(Wire::Lit(unit), Wire::Lit(share), Wire::Wit(0)), Gate::Add(Wire::Inp, Wire::Wit(0), Wire::Out)] if matches!(c.rows, 1 | 2 | 4 | 8) => Some((unit, share, c.rows)),
            _ => None,
        };
        let ((unit, share, rows), (by, combined, once)) = (pay(c)?, pay(next)?);
        (by == unit && once < rows && share > 0 && combined > 0).then_some(Self { unit, share, rows, combined, once })
    }

    /// What a payment is by the circuit in force, and by the one it folds to.
    pub fn pays(&self) -> [u128; 2] {
        [(self.unit, self.share, self.rows), (self.unit, self.combined, self.once)].map(|(u, s, r)| u128::from(u) * u128::from(s) * u128::from(r))
    }

    pub fn next(self) -> CircuitDesc {
        let w = Wire::Wit(0);
        CircuitDesc { rows: self.once, gates: vec![Gate::Mul(Wire::Lit(self.unit), Wire::Lit(self.combined), w), Gate::Add(Wire::Inp, w, Wire::Out)] }
    }

    pub fn finding(self, dir: &Path, finder: &Root) -> Result<Finding, String> {
        // Use the same pinned face and proof compiler as Finding::read.
        // The specialization is private input to the ordinary contract book.
        let text = |n: &str| std::fs::read_to_string(dir.join(n)).map_err(|e| format!("{n}: {e}"));
        let names = text("zklean_ratchet.zlnames")?;
        let face = RatchetInterface::new(&text("zklean_ratchet.zlface")?, &names).map_err(why)?;
        let mut file = LeanExportFile::parse(&text(contract::EXPORT)?).map_err(why)?;
        let env = HolographicExportEnv::from_zlface_and_export(face.env(), &names, &file).map_err(why)?;
        let thm = self.specialize(&mut file)?;
        let named = name_theorem(&mut file, &thm, &address_of(finder))?;
        let wit = ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, &named, &[], None, true).map_err(why)?.witness;
        let (wit, _) = ProofCompiler::new().compile(face.env(), &wit).map_err(why)?;
        Ok(Finding::of(face.env().clone(), wit))
    }

    /// Construct a closed application of the very lemma exported by
    /// ZkLeanVaultFloorEmit. No new constants in the pinned environment.
    fn specialize(self, f: &mut LeanExportFile) -> Result<String, String> {
        let mut k = |name: &str| f.constant(name, &[]).map_err(why);
        let nil = k("PanZk.ZkLean.VaultFloor.Bits.nil")?;
        let digits = [k("PanZk.ZkLean.VaultFloor.Bits.b0")?, k("PanZk.ZkLean.VaultFloor.Bits.b1")?];
        let num = k("PanZk.ZkLean.VaultFloor.num")?;
        let one = k("PanZk.ZkLean.VaultFloor.Proofs.mul_one")?;
        let twice = k("PanZk.ZkLean.VaultFloor.Proofs.mul_b0")?;
        let fold = k("PanZk.ZkLean.ParetoRatchetFloor.Proofs.fold_ratchets")?;
        let mk = k("PanZk.ZkLean.ParetoRatchetFloor.Step.mk")?;
        let ratchets = k("PanZk.ZkLean.ParetoRatchetFloor.Ratchets")?;
        let nat = k("Nat")?;
        let zero = k("Nat.zero")?;
        let mut vk = |n: &str| k(&format!("PanZk.ZkLean.VkRefinement.{n}"));
        let (lit, wit, inp, out) = (vk("Wire.lit")?, vk("Wire.wit")?, vk("Wire.inp")?, vk("Wire.out")?);
        let (mul, add, cons, empty, desc) = (vk("Gate.mul")?, vk("Gate.add")?, vk("Gates.cons")?, vk("Gates.nil")?, vk("CircuitDesc.mk")?);
        let rfl = f.constant("rfl", &[1]).map_err(why)?;
        let bits = |f: &mut LeanExportFile, n: u64| {
            (0..64 - n.leading_zeros()).rev().fold(nil, |t, i| f.apply(digits[((n >> i) & 1) as usize], &[t]))
        };
        let [u, s, rows, total, once, j] = [self.unit, self.share, self.rows, self.combined, self.once, self.rows - self.once - 1].map(|n| {
            let b = bits(f, n);
            f.apply(num, &[b])
        });
        let price = f.apply(lit, &[u]);
        let w = f.apply(wit, &[zero]);
        let sum = f.apply(add, &[inp, w, out]);
        let tail = f.apply(cons, &[sum, empty]);
        let [old, new] = [(s, rows), (total, once)].map(|(amount, count)| {
            let amount = f.apply(lit, &[amount]);
            let product = f.apply(mul, &[price, amount, w]);
            let gates = f.apply(cons, &[product, tail]);
            f.apply(desc, &[count, gates])
        });
        let step = f.apply(mk, &[old, new]);
        let ty = f.apply(ratchets, &[step]);
        let hk = f.apply(rfl, &[nat, rows]);
        // `mul x n = x·n` for `n` a power of two, by doubling from `mul x 1 = x`.
        let times = |f: &mut LeanExportFile, x: u64, n: u64| {
            let a = bits(f, x);
            let mut h = f.apply(one, &[a]);
            for i in 0..n.trailing_zeros() {
                let b = bits(f, 1 << i);
                let c = bits(f, x << i);
                h = f.apply(twice, &[a, b, c, h]);
            }
            h
        };
        let hs = times(f, self.share, self.rows);
        let ht = times(f, self.combined, self.once);
        // What the rows in force pay. Where the fold pays another sum, `ht` is of that sum and the application is no term of the kernel's.
        let paid = bits(f, self.share * self.rows);
        let paid = f.apply(num, &[paid]);
        let proof = f.apply(fold, &[u, s, rows, total, once, j, paid, hk, hs, ht]);
        let name = "PanZk.ZkLean.ParetoRatchetFloor.Export.payment_fold";
        f.add_theorem(name, ty, proof).map_err(why)?;
        Ok(name.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::sem_vm::SemTileCounts;

    #[test]
    fn praod_payment_orders_and_finder_binding() {
        let dir = crate::book::statements_dir();
        let pins = ProvenContractEnv::load_strict(&dir).unwrap();
        let owner = [1; 4];
        let finder = [2; 4];
        for rows in [2, 4, 8] {
            let policy = Policy { owner: hex::encode(address_of(&owner)), unit: 123_457, share: 7, rows, flexible: false, reward: 101, number: 47 };
            let mut c = policy.open(&pins).unwrap();
            let amount = policy.cap().unwrap();
            c.held.principal = amount * 2;
            c.held.bounty = 1;
            let fold = PaymentFold::search(&c.held.circuit, &finder).unwrap().expect("a complete factorization");
            let next = fold.next();
            assert!(PaymentFold::search(&next, &finder).unwrap().is_none());
            assert!(check_move(&c, finder, &Move::Improve { next: c.held.circuit.clone() }).is_err());
            let finding = fold.finding(&dir, &finder).unwrap();
            let run = |before: &contract::Contract, action: Move, other, nonce| {
                let with = With { other, first: false };
                let (_, place) = contract::place(&c.terms, before, &action, c.vk(), [address(&c), [3; 4]], [nonce, 17], with).unwrap();
                let leg = Leg { terms: &c.terms, before, action: &action, finding: Some(&finding), place: &place, vk: c.vk(), with: Some(with) };
                let (after, gain, exec) = leg.run()?;
                let counts = SemTileCounts::of(&exec);
                assert!(counts.fits(&contract::room(leg.shape()).0), "payment with {rows} passes: {counts:?}");
                Ok::<_, panzk_zkvm::solana_squared::step::StepError>((after, gain))
            };
            let upgrade = Move::Improve { next };
            assert!(run(&c.held, upgrade.clone(), [4; 4], 1).is_err());
            let (better, gain) = run(&c.held, upgrade, finder, 1).unwrap();
            assert_eq!((gain, better.bounty, better.principal), (-1, 0, 2 * amount));
            let (paid, _) = run(&better, Move::Pay { lamports: amount, first: false }, owner, 2).unwrap();
            let (last, _) = run(&paid, Move::Pay { lamports: amount, first: true }, owner, 3).unwrap();
            assert_eq!((last.released, last.principal), (amount * 2, 0));
            println!("custom payment: {} -> {} constraint rows, both witnesses, capped prize 1", rows * 3, Measure::of(&better.circuit).cost);
        }
    }

    /// A fold that somebody brings, to half the rows: taken where its passes add up to the payment, and where they do not (the rows dropped, the share kept, so
    /// that it pays half), the kernel takes no derivation of it.
    #[test]
    fn praod_a_brought_fold_is_proved_and_a_fold_that_pays_less_is_not() {
        let dir = crate::book::statements_dir();
        let pins = ProvenContractEnv::load_strict(&dir).unwrap();
        let (owner, finder) = ([1; 4], [2; 4]);
        for rows in [2, 4, 8] {
            let policy = Policy { owner: hex::encode(address_of(&owner)), unit: 1_000_000, share: 5, rows, flexible: false, reward: 100, number: 0 };
            let mut c = policy.open(&pins).unwrap();
            let amount = policy.cap().unwrap();
            (c.held.principal, c.held.bounty) = (amount, 3 * rows as u64 * 100);
            let pays = |share, rows| Policy { share, rows, ..policy.clone() }.first().unwrap();
            let half = pays(5 * 2, rows / 2);
            let fold = PaymentFold::toward(&c.held.circuit, &half).expect("a fold to half the rows");
            assert_eq!(fold.next(), half);
            let finding = fold.finding(&dir, &finder).unwrap();
            let action = Move::Improve { next: half.clone() };
            let with = With { other: finder, first: false };
            let (_, place) = contract::place(&c.terms, &c.held, &action, c.vk(), [address(&c), [3; 4]], [1, 17], with).unwrap();
            let leg = Leg { terms: &c.terms, before: &c.held, action: &action, finding: Some(&finding), place: &place, vk: c.vk(), with: Some(with) };
            let (better, gain, _) = leg.run().unwrap();
            assert_eq!((better.circuit, gain), (half, -(3 * (rows as i64 / 2) * 100)));

            let fewer = pays(5, rows / 2);
            assert!(Measure::of(&fewer).ratchets(&Measure::of(&c.held.circuit)), "it is cheaper, and only the proof can tell it from a fold");
            let wrong = PaymentFold::toward(&c.held.circuit, &fewer).expect("of the form of a fold");
            let e = wrong.finding(&dir, &finder).expect_err("a fold that pays half is no improvement");
            assert!(format!("{e}").contains("not definitionally equal"), "the kernel's type check refuses it, and not something before it: {e}");
        }
    }
}
