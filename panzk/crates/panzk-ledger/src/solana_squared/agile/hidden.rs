// SPDX-License-Identifier: AGPL-3.0-or-later
//! One hidden wallet leg. The only authorization key this circuit uses is the
//! existing public steward. The new opening stays with the wallet. See
//! `AgileVerifier.PendingMigration.one_move_sound` for the relation being proved.

use super::*;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dsig_solana_wire::prover::{SlbcBuilder, SlbcLin as Lin};
use dsig_solana_wire::wprg::LeanShiftOp::{Id, Sll, Srl};

const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const TAG: &[u8; 8] = b"SSQHIDE1";
const EXIT: &[u8; 8] = b"SSQEXIT1";
const BLIND: &[u8; 8] = b"SSQBLND1";
const ARX: &[u8] = include_bytes!("../../../../panzk-zkvm/descriptors/blake3_compress.arxp");

/// An opening of a committed wallet. Keep the nonce with the balances. Only
/// the first transition from a conventional root uses `None`.
#[derive(Clone)]
pub struct PrivateWallet {
    pub wallet: Wallet,
    pub nonce: Option<Cell>,
}

/// Prepared before the ledger computes its leg digest. No private inputs are
/// in the draft. Proving does not change the digest.
pub struct PrivateStep {
    before: Held,
    old: PrivateWallet,
    next: PrivateWallet,
    draft: Move,
    exit: bool,
}

fn marker() -> Cell {
    Cell::from(u64::from_le_bytes(*TAG))
}

pub(super) fn marked(proof: &[Vec<Cell>]) -> bool {
    proof.len() > 1 && proof[0].first().is_some_and(|m| *m == marker() || *m == exit_marker())
}

fn exit_marker() -> Cell {
    Cell::from(u64::from_le_bytes(*EXIT))
}

fn seal(r: Cell, nonce: Option<Cell>) -> Cell {
    let Some(n) = nonce else { return r };
    let mut hash = blake3::Hasher::new();
    hash.update(BLIND).update(&n.to_be_bytes()).update(&r.to_be_bytes());
    Cell::from_be_bytes(hash.finalize().as_bytes())
}

fn raw(w: &Wallet, by: &Impl) -> Result<Cell, String> {
    root(&Production, &by.com, &w.laid(by).ok_or("wallet layout")?).map_err(over)
}

pub(super) fn supported(h: &Held) -> bool {
    h.stewards.len() == 1 && (h.layout() == &chain() || h.layout() == &tree())
}

/// Only a pinned companion may clear the pending layout. An unknown later
/// verifier cannot take away the old verifier's blinded withdrawal path.
pub(super) fn migrates(h: &Held) -> bool {
    h.written.as_deref() == Some(&chain()) && h.by == tree()
}

fn target(h: &Held) -> &Impl {
    if migrates(h) { &h.by } else { h.layout() }
}

fn payments(routed: bool, balances: [u64; 2], inbox: [u64; 2]) -> Result<[u64; 2], String> {
    let (slbc, slrn) = escrow::bytes(routed);
    let [a, b] = balances;
    let [x, y] = inbox;
    let slab = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(|e| format!("exit SLBC: {e:?}"))?;
    let w = slab.run(slrn, &[a, b, x, y]).map_err(|e| format!("exit SLRN: {e:?}"))?;
    // Running the two sum rows alone would accept a wrapped payout.
    slab.check_witness(&[a, b, x, y, w[4], w[5]], &w).map_err(|_| "exit payment exceeds one word")?;
    Ok([w[4], w[5]])
}

#[test]
fn escrow_exit_schedule() {
    use super::super::bounty_hunter::{Weights, run_ok};
    use super::super::slbc_upgrade::read;
    let load = |routed| {
        let (slbc, slrn) = escrow::bytes(routed);
        let c = escrow::circuit(routed).unwrap();
        let o = super::super::bounty_hunter::Order::decode(slrn).unwrap();
        assert_eq!(c.encode(), slbc);
        assert_eq!(o.encode(&c), slrn);
        (c, o)
    };
    let (c, order) = load(false);
    assert_eq!(read(&c, &order, 4).unwrap().write(), (c.clone(), order.clone()));
    assert!(run_ok(&c, &order));
    assert_eq!(order.inputs, [(0, 0), (1, 1), (2, 2), (3, 3)]);
    assert_eq!(c.cost().weigh(&Weights::default()), 44);
    let mut incomplete = order;
    incomplete.defs.pop();
    assert!(!run_ok(&c, &incomplete));
    let (c, order) = load(true);
    assert!(run_ok(&c, &order));
    assert_eq!(c.cost().weigh(&Weights::default()), 48);
    for routed in [false, true] {
        assert_eq!(payments(routed, [1991, 77], [7, 2]).unwrap(), [1998, 79]);
        assert_eq!(payments(routed, [u64::MAX, 0], [0, u64::MAX]).unwrap(), [u64::MAX; 2]);
        for i in 0..2 {
            let mut over = [0; 2];
            over[i] = u64::MAX;
            assert!(payments(routed, over, [1; 2]).is_err());
        }
    }
}

impl PrivateWallet {
    /// Drain both assets and the complete inbox in one blinded step.
    /// A pending chain-to-tree migration is settled by that same proof.
    pub fn sweep_exit(&self, held: &Held) -> Result<PrivateStep, String> {
        let inbox = <[u64; 2]>::try_from(held.inbox.as_slice()).map_err(|_| "expected two inboxes")?;
        let out = payments(target(held) == &chain(), self.wallet.balances, inbox)?;
        let mut step = self.prepare(held, inbox, out, inbox)?;
        step.exit = true;
        let Move::Step { proof, .. } = &mut step.draft else { unreachable!() };
        proof[0][0] = exit_marker();
        Ok(step)
    }

    pub fn prepare(&self, held: &Held, inn: [u64; 2], out: [u64; 2], swept: [u64; 2]) -> Result<PrivateStep, String> {
        if !supported(held) || held.stewards != [self.wallet.key] || seal(raw(&self.wallet, held.layout())?, self.nonce) != held.root {
            return Err("wrong wallet, opening or pending migration".into());
        }
        let (wallet, mut draft) = self.wallet.step(target(held), inn, out, None, None).ok_or("wallet balance")?;
        let nonce = Some(Cell::from_be_bytes(&crate::fresh_zk_seed(b"agile/root/v1", [0; 32]).map_err(|e| e.to_string())?));
        let next = PrivateWallet { wallet, nonce };
        let Move::Step { to, proof, stewards, .. } = &mut draft else { unreachable!() };
        *to = Lands::Root(seal(raw(&wallet, target(held))?, nonce));
        *stewards = held.stewards.clone();
        *proof = vec![vec![marker()], vec![]];
        Ok(PrivateStep { before: held.clone(), old: self.clone(), next, draft: draft.sweeping(swept.to_vec()), exit: false })
    }
}

impl PrivateStep {
    pub fn draft(&self) -> &Move {
        &self.draft
    }

    /// The outer signature is over the ledger leg, as for any committed
    /// step. The inner signature is over the program's randomized digest.
    pub fn prove(self, ctx: Cell, sk: &SigningKey) -> Result<(PrivateWallet, Move), String> {
        let Self { before, old, next, mut draft, exit } = self;
        if Cell::from_be_bytes(&sk.verifying_key().to_bytes()) != old.wallet.key {
            return Err("wrong signer".into());
        }
        let Move::Step { inn, out, to: Lands::Root(post), proof, .. } = &mut draft else { unreachable!() };
        let fresh = next.nonce.ok_or("missing nonce")?;
        let masked_ctx = Production.h(&fresh.into(), &ctx.into());
        let roots = [raw(&old.wallet, target(&before))?, raw(&next.wallet, target(&before))?];
        let d = dig(&masked_ctx, roots, 3, inn, out);
        let sig = sign_words(sk, &d);
        let message = old.wallet.message(&next.wallet, sig);
        if migrates(&before) {
            let pair = [raw(&old.wallet, before.layout())?, roots[0]];
            taken(to_tree().accepts(&Production, pair, dig(&Cell::ZERO, pair, 0, &[], &[]), &[message[..3].to_vec()]), "migration")?;
        }
        let st = Statement { roots, ctx: masked_ctx, inn, out, seed: d };
        taken(target(&before).accepts(&Production, &st, &[message]), "wallet")?;
        let private = Witness { balances: [old.wallet.balances, next.wallet.balances], prior: old.nonce.unwrap_or_default(), fresh };
        let (c, io, w) = relation(&before, *post, inn, out, ctx, d, old.nonce.is_some(), exit, private)?;
        let seed = crate::fresh_zk_seed(b"agile/hidden/v1", [0; 32]).map_err(|e| e.to_string())?;
        let bytes = prove_slab_circuit(&c, &io, &w, if exit { EXIT } else { TAG }, PROFILE, Destination::Offchain, &mut XofRng::from_seed(seed))
            .map_err(|e| format!("wallet prover: {e:?}"))?.to_wire_bytes();
        *proof = pack(&bytes, old.nonce.is_some(), d, sig)?;
        if exit {
            proof[0][0] = exit_marker();
        }
        Ok((next, draft))
    }
}

// Use the existing bounded message codec. Unique chunking and zero tail.
const MAX_PROOF_BYTES: usize = (MOST_WORDS - 1) * MOST_WORDS * 32;
fn pack(bytes: &[u8], blinded: bool, d: Cell, [r, s]: [Cell; 2]) -> Result<Vec<Vec<Cell>>, String> {
    if bytes.is_empty() || bytes.len() > MAX_PROOF_BYTES {
        return Err("wallet proof length".into());
    }
    let mut result = vec![vec![marker(), Cell::from(blinded as u64), Cell::from(bytes.len() as u64), d, r, s]];
    for chunk in bytes.chunks(MOST_WORDS * 32) {
        result.push(chunk.chunks(32).map(|b| {
            let mut word = [0; 32];
            word[..b.len()].copy_from_slice(b);
            Cell::from_be_bytes(&word)
        }).collect());
    }
    Ok(result)
}

// Held::takes also accepts in-memory moves which have not been through
// the ledger codec. Check dimensions before copying any payload.
fn unpack(rows: &[Vec<Cell>], n: usize) -> Result<Vec<u8>, String> {
    if !(1..=MAX_PROOF_BYTES).contains(&n) || rows.len() != n.div_ceil(MOST_WORDS * 32) {
        return Err("wallet proof size".into());
    }
    for (i, row) in rows.iter().enumerate() {
        if row.len() != (n.div_ceil(32) - i * MOST_WORDS).min(MOST_WORDS) {
            return Err("wallet proof width".into());
        }
    }
    let mut bytes: Vec<_> = rows.iter().flatten().flat_map(Cell::to_be_bytes).collect();
    if bytes[n..].iter().any(|&b| b != 0) { return Err("wallet proof padding".into()); }
    bytes.truncate(n);
    Ok(bytes)
}

#[test]
fn canonical_private_frames() {
    for n in [1, 32, 33, 32 * MOST_WORDS, 32 * MOST_WORDS + 1, MAX_PROOF_BYTES] {
        let bytes = vec![7; n];
        let proof = pack(&bytes, true, Cell::ONE, [Cell::ZERO; 2]).unwrap();
        assert_eq!(unpack(&proof[1..], n).unwrap(), bytes);
    }
    assert!(unpack(&[], 0).is_err());
    assert!(unpack(&[], MAX_PROOF_BYTES + 1).is_err());
    assert!(unpack(&[vec![]], 1).is_err());
    assert!(unpack(&[vec![Cell::ZERO; MOST_WORDS + 1]], 32 * MOST_WORDS).is_err());
    assert!(unpack(&[vec![Cell::ZERO], vec![]], 32).is_err());
    assert!(unpack(&[vec![Cell::ONE]], 31).is_err());
}

pub(super) fn verify(h: &Held, m: &Move, post: Cell, ctx: Cell) -> Result<(), String> {
    let Move::Step { inn, out, swept, to: Lands::Root(r), stewards, proof, .. } = m else { return Err("wallet move".into()) };
    if !supported(h) || *r != post || stewards != &h.stewards || !marked(proof) {
        return Err("hidden wallet layout".into());
    }
    let [_, mode, len, d, a, b] = proof[0].as_slice() else { return Err("wallet header".into()) };
    let n = usize::try_from(len.as_u64().ok_or("wallet length")?).map_err(|_| "wallet length")?;
    let blinded = *mode == Cell::ONE;
    let bytes = unpack(&proof[1..], n)?;
    if (!blinded && *mode != Cell::ZERO) || Production.sig(&h.stewards[0].into(), &(*d).into(), &(*a).into(), &(*b).into()) != Cell::ONE {
        return Err("wallet framing or guard".into());
    }
    let exit = proof[0][0] == exit_marker();
    if exit && (swept != &h.inbox || swept.len() != 2 || !inn.iter().take(2).map(|x| x.as_u64()).eq(swept.iter().copied().map(Some))) {
        return Err("exit must sweep the complete inbox".into());
    }
    let (c, io, _) = relation(h, post, inn, out, ctx, *d, blinded, exit, Witness::default())?;
    let pi = SlabCircuitProof::from_wire_bytes(&bytes).map_err(|_| "wallet proof encoding")?;
    verify_slab_circuit(&c, &io, if exit { EXIT } else { TAG }, PROFILE, Destination::Offchain, &pi).map_err(|e| format!("hidden wallet: {e:?}"))
}

#[derive(Default)]
struct Witness {
    balances: [[u64; 2]; 2],
    prior: Cell,
    fresh: Cell,
}

type Block = [u32; 4];

#[derive(Default)]
struct Circuit {
    base: SlbcBuilder,
    w: Vec<u64>,
    io: Vec<u64>,
    calls: Vec<Vec<u32>>,
}

fn lit(x: u64) -> Lin {
    Lin::new(x, &[])
}

impl Circuit {
    fn alloc(&mut self, x: u64) -> u32 {
        let i = self.base.num_words;
        self.base.num_words += 1;
        self.w.push(x);
        i
    }

    fn expose(&mut self, i: u32, x: u64) {
        self.base.pub_words.push(i);
        self.io.push(x);
    }

    fn public(&mut self, x: u64) -> u32 {
        let i = self.alloc(x);
        self.expose(i, x);
        i
    }

    // BLAKE3 consumes the big-endian cell bytes as four little-endian words.
    fn cell(&mut self, v: Cell, public: bool) -> Block {
        std::array::from_fn(|i| {
            let x = v.0[3 - i].swap_bytes();
            if public { self.public(x) } else { self.alloc(x) }
        })
    }

    fn output(&mut self, block: Block, v: Cell) {
        for (i, j) in block.into_iter().enumerate() {
            self.expose(j, v.0[3 - i].swap_bytes());
        }
    }

    fn amount(&mut self, value: u64, zero: u32) -> (u32, Block) {
        let x = self.alloc(value);
        let y = self.alloc(value.swap_bytes());
        for i in 0..8 {
            let diff = Lin::new(0, &[(x, Srl(i * 8)), (y, Srl(56 - i * 8))]);
            self.base.and_rows.push([diff, lit(255), lit(0)]);
        }
        (x, [zero, zero, zero, y])
    }

    // Bit i of carry is the carry OUT of bit i. Its defining equation
    // depends only on lower carries, so it determines all 64 bits.
    fn sum(&mut self, x: u32, y: u32) -> (Lin, u32) {
        let (a, b) = (self.w[x as usize], self.w[y as usize]);
        let ab = self.alloc(a & b);
        let carry = self.alloc((a & b) | ((a | b) & !a.wrapping_add(b)));
        self.base.and_rows.push([Lin::word(x), Lin::word(y), Lin::word(ab)]);
        self.base.and_rows.push([Lin::new(0, &[(x, Id), (y, Id)]), Lin::new(0, &[(carry, Sll(1))]), Lin::new(0, &[(ab, Id), (carry, Id)])]);
        (Lin::new(0, &[(x, Id), (y, Id), (carry, Sll(1))]), carry)
    }

    /// Relocate the holder's SLBC. On the chain layout the extra internal
    /// copy is constrained by both the sum and the equality row.
    fn exit_rows(&mut self, wires: [u32; 6], routed: bool) -> Result<(), String> {
        use dsig_slab::word_ops::ShiftOp;
        let mut wires = wires.to_vec();
        if routed {
            wires.push(self.alloc(self.w[wires[4] as usize]));
        }
        for row in escrow::circuit(routed)?.rows {
            self.base.and_rows.push(row.0.map(|form| {
                let terms = form.terms.into_iter().map(|(i, op)| {
                    let shift = match op {
                        ShiftOp::Id => Id,
                        ShiftOp::Sll(1) => Sll(1),
                        ShiftOp::Srl(63) => Srl(63),
                        _ => unreachable!("fixed exit rows"),
                    };
                    (wires[i as usize], shift)
                }).collect::<Vec<_>>();
                Lin::new(form.k, &terms)
            }));
        }
        Ok(())
    }

    fn balance(&mut self, x: u32, y: u32, inn: u64, out: u64) {
        let (i, o) = (self.public(inn), self.public(out));
        let (left, a) = self.sum(x, i);
        let (right, b) = self.sum(y, o);
        self.base.and_rows.push([left, lit(u64::MAX), right]);
        self.base.and_rows.push([Lin::new(0, &[(a, Id), (b, Id)]), lit(1 << 63), lit(0)]);
    }

    fn compress(&mut self, cv: Block, msg: [u32; 8], len: u64, flags: u64) -> Block {
        let params = [self.public(0), self.public(len | (flags << 32))];
        let out: [u32; 8] = std::array::from_fn(|_| self.alloc(0));
        self.calls.push([&cv[..], &msg, &params, &out].concat());
        out[..4].try_into().unwrap()
    }

    fn hash(&mut self, tag: &[u8; 8], a: Block, b: Block) -> Block {
        let iv = [0xbb67ae856a09e667, 0xa54ff53a3c6ef372, 0x9b05688c510e527f, 0x5be0cd191f83d9ab].map(|v| self.public(v));
        let first = [self.public(u64::from_le_bytes(*tag)), a[0], a[1], a[2], a[3], b[0], b[1], b[2]];
        let cv = self.compress(iv, first, 64, 1);
        let mut tail = [self.public(0); 8];
        tail[0] = b[3];
        self.compress(cv, tail, 8, 2 | 8)
    }

    fn h(&mut self, a: Block, b: Block) -> Block {
        self.hash(b"SSQAGILE", a, b)
    }

    fn layout(&mut self, is_chain: bool, [a, b]: [Block; 2], key: Block, zero: u32) -> Block {
        if is_chain {
            let k = self.h(key, [zero; 4]);
            let bk = self.h(b, k);
            self.h(a, bk)
        } else {
            let ab = self.h(a, b);
            self.h(ab, key)
        }
    }

    fn finish(mut self) -> Result<(LoadedSlabCircuit, Vec<u64>, Vec<u64>), String> {
        // SLCL v1. One packed ARX block, one instance per compression,
        // with the port indices chosen here by the verifier.
        let mut bytes = b"SLCL".to_vec();
        let put = |b: &mut Vec<u8>, x: u32| b.extend(x.to_le_bytes());
        put(&mut bytes, 1);
        let body = self.base.encode();
        write_blob(&mut bytes, &body);
        put(&mut bytes, 1);
        write_blob(&mut bytes, b"arx2");
        write_blob(&mut bytes, ARX);
        for n in [14, 8, self.calls.len() as u32] { put(&mut bytes, n); }
        for ports in self.calls {
            put(&mut bytes, 1);
            for p in ports {
                put(&mut bytes, p);
                put(&mut bytes, 0);
            }
        }
        let c = LoadedSlabCircuit::from_slcl_bytes(&bytes).map_err(|e| format!("wallet circuit: {e:?}"))?;
        c.fill_arx(&mut self.w);
        Ok((c, self.io, self.w))
    }
}

// The witness fills words but never decides which rows get checked.
fn relation(
    held: &Held, post: Cell, inn: &[Cell], out: &[Cell], ctx: Cell, digest: Cell, blinded: bool, exit: bool, private: Witness,
) -> Result<(LoadedSlabCircuit, Vec<u64>, Vec<u64>), String> {
    if inn.len() != 3 || out.len() != 3 || inn[2] != Cell::ZERO || out[2] != Cell::ZERO {
        return Err("wallet ports".into());
    }
    let mut c = Circuit::default();
    let z = c.public(0);
    let key = c.cell(held.stewards[0], true);
    let old = private.balances[0].map(|v| c.amount(v, z));
    let next = if exit {
        let mut wire = [old[0].0, old[1].0, 0, 0, 0, 0];
        for j in 0..2 {
            wire[2+j] = c.public(inn[j].as_u64().ok_or("inflow")?);
            wire[4+j] = c.public(out[j].as_u64().ok_or("outflow")?);
        }
        c.exit_rows(wire, target(held) == &chain())?;
        // No prover-chosen next balances. The steward remains in the new root.
        [(z, [z; 4]); 2]
    } else {
        let next = private.balances[1].map(|v| c.amount(v, z));
        for j in 0..2 {
            c.balance(old[j].0, next[j].0, inn[j].as_u64().ok_or("inflow")?, out[j].as_u64().ok_or("outflow")?);
        }
        next
    };
    let pre = c.layout(held.layout() == &chain(), old.map(|x| x.1), key, z);
    let wrapped = if blinded {
        let salt = c.cell(private.prior, false);
        c.hash(BLIND, salt, pre)
    } else { pre };
    c.output(wrapped, held.root);
    let mid = if migrates(held) { c.layout(false, old.map(|x| x.1), key, z) } else { pre };
    let new = c.layout(target(held) == &chain(), next.map(|x| x.1), key, z);
    let fresh = c.cell(private.fresh, false);
    let wrapped = c.hash(BLIND, fresh, new);
    c.output(wrapped, post);
    let h = |a: Cell, b: Cell| Production.h(&a.into(), &b.into());
    let flows = (0..3).rev().fold(Cell::ZERO, |r, j| h(inn[j], h(out[j], r)));
    let f = c.cell(flows, true);
    let context = c.cell(ctx, true);
    let masked = c.h(fresh, context);
    let post_flow = c.h(new, f);
    let transition = c.h(mid, post_flow);
    let d = c.h(masked, transition);
    c.output(d, digest);
    c.finish()
}
