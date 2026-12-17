//! Experimental prefunded market for monotone conditional payments.
//! One public program, 64 independent slots. [authority] binds a roster of
//! signing keys, ledger identity, clocks and settlement choices to that program.
//! Requires fresh admission randomness, authenticated private links, a
//! consistent public board and the underlying collaborative prover's trust
//! assumptions. Owner totals can disclose policy information.
use crate::active::Checked;
use crate::circuit::{Bits, Circuit, Clear, Shares, share_word};
use crate::committee::{Channels, Physical, Role};
use crate::proof::{self, Lin, QuadRow, Relation, SealSpec, Tape, Wire};
use crate::{Digest, Error, seal};
use dsig_field::{Fp, keccak::hash_leaf, rng::XofRng};
use std::array;

pub mod advance;
pub mod authority;
#[cfg(test)]
mod circuit;
mod wire;

const OWNERS: usize = 3;
const ASSETS: usize = 2;
const SLOTS: usize = 64;
const MAX_LEGS: usize = 6;
// Two selector planes, two one-time pads, two cash-out salt words and
// two independent admission salt words. Each selector plane has 64 bits.
const WORDS: usize = 8;
const WIDTH: usize = WORDS * OWNERS;
const TOTAL_BITS: usize = 9; // at most 384
const MASK: u64 = (1 << TOTAL_BITS) - 1;

pub type Balance = [u64; ASSETS];
pub type Accounts = [Balance; OWNERS];

/// For each slot the payer selects one of two clauses with one committed
/// bit. None refuses. Some(bits) requires all indicated legs in that slot.
/// Some(0) authorizes unconditionally. Earlier legs of this payer are
/// always prerequisites. The same selector can govern multiple legs.
#[derive(Clone, Copy, Debug)]
pub struct Leg {
    pub payer: u8,
    pub payee: u8,
    pub asset: u8,
    pub selector: u8,
    pub clauses: [Option<u8>; 2],
}

#[derive(Clone)]
pub struct Program {
    id: Digest,
    legs: Vec<Leg>,
    reserved: Accounts,
}

// Both lowerings use precisely the same synchronous unrolling.
trait Algebra {
    type V: Clone;
    fn constant(&self, value: bool) -> Self::V;
    fn and(&mut self, x: Self::V, y: Self::V) -> Self::V;
    fn choose(&mut self, flag: Self::V, lo: Self::V, hi: Self::V) -> Self::V;
}
struct Packed<'a, C>(&'a mut C);
impl<C: Circuit> Algebra for Packed<'_, C> {
    type V = C::W;
    fn constant(&self, b: bool) -> Self::V {
        C::W::public(if b { u64::MAX } else { 0 })
    }
    fn and(&mut self, x: Self::V, y: Self::V) -> Self::V {
        self.0.and(x, y)
    }
    fn choose(&mut self, f: Self::V, lo: Self::V, hi: Self::V) -> Self::V {
        lo.xor(self.0.and(f, lo.xor(hi)))
    }
}
impl Algebra for Tape {
    type V = Lin;
    fn constant(&self, b: bool) -> Lin {
        Lin::u64(b as u64)
    }
    fn and(&mut self, x: Lin, y: Lin) -> Lin {
        self.mul_w(x, y)
    }
    fn choose(&mut self, f: Lin, lo: Lin, hi: Lin) -> Lin {
        lo.add(&self.mul_w(f, hi.sub(&lo)))
    }
}

impl Program {
    /// Use a unique epoch for every book. Slot order, leg order, clauses,
    /// asset IDs and both endpoints enter the admission domain.
    pub fn compile(epoch: [u8; 32], legs: &[Leg]) -> Result<Self, Error> {
        if legs.is_empty() || legs.len() > MAX_LEGS {
            return Err(Error::Shape);
        }
        let mut code = b"prefix-market/v1".to_vec();
        code.extend(epoch);
        let mut reserved = [[0; ASSETS]; OWNERS];
        for &Leg {
            payer,
            payee,
            asset,
            selector,
            clauses,
        } in legs
        {
            if payer as usize >= OWNERS
                || payee as usize >= OWNERS
                || payer == payee
                || asset as usize >= ASSETS
                || selector > 1
                || clauses.iter().flatten().any(|&m| m >> legs.len() != 0)
            {
                return Err(Error::Shape);
            }
            code.extend([payer, payee, asset, selector]);
            code.extend(clauses.map(|x| x.unwrap_or(255)));
            reserved[payer as usize][asset as usize] += SLOTS as u64;
        }
        Ok(Self {
            id: hash_leaf(&code),
            legs: legs.to_vec(),
            reserved,
        })
    }

    pub fn reservations(&self) -> Accounts {
        self.reserved
    }

    pub fn legs(&self) -> &[Leg] {
        &self.legs
    }

    pub fn id(&self) -> Digest {
        self.id
    }

    fn header(&self, owner: usize, payout: bool) -> [u64; 4] {
        let mut data = self.id.to_vec();
        data.extend([owner as u8, payout as u8]);
        let h = hash_leaf(&data);
        array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().unwrap()))
    }

    fn plan<G: Algebra>(&self, alg: &mut G, word: impl Fn(usize) -> G::V) -> Vec<G::V> {
        let mut live = vec![alg.constant(true); self.legs.len()];
        // A strict descent removes at least one leg. Use fixed round count
        // even on an early fixed point. Never read a partially updated round.
        for _ in 0..self.legs.len() {
            live = self
                .legs
                .iter()
                .enumerate()
                .map(|(i, leg)| {
                    let [lo, hi] = leg.clauses.map(|guard| match guard {
                        None => alg.constant(false),
                        Some(bits) => live
                            .iter()
                            .enumerate()
                            .filter(|(j, _)| bits & (1 << j) != 0)
                            .fold(alg.constant(true), |v, (_, b)| alg.and(v, b.clone())),
                    });
                    let flag = word(leg.payer as usize * WORDS + leg.selector as usize);
                    let mut keep = alg.choose(flag, lo, hi);
                    for (j, prev) in self.legs[..i].iter().enumerate() {
                        if prev.payer == leg.payer {
                            keep = alg.and(keep, live[j].clone());
                        }
                    }
                    alg.and(live[i].clone(), keep)
                })
                .collect();
        }
        live
    }

    // Each locked unit is refunded or goes to the named payee.
    fn totals<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Vec<C::W> {
        let plan = self.plan(&mut Packed(c), |i| x[i]);
        let mut out = vec![C::W::public(0); OWNERS * ASSETS];
        for (mut w, leg) in plan.into_iter().zip(&self.legs) {
            for shift in [1, 2, 4, 8, 16, 32] {
                let mask = u64::MAX / ((1u64 << shift) + 1);
                w = c.add(w.mask(mask), w.shr(shift).mask(mask));
            }
            let from = leg.payer as usize * ASSETS + leg.asset as usize;
            let to = leg.payee as usize * ASSETS + leg.asset as usize;
            let refund = c.sub(C::W::public(SLOTS as u64), w);
            out[from] = c.add(out[from], refund);
            out[to] = c.add(out[to], w);
        }
        out
    }

    /// Called by one wallet. Keep the wallet local. Send packet i only
    /// to party i. Pin the digest in the agreed book before evaluation.
    pub fn submit(
        &self,
        owner: usize,
        selectors: [u64; 2],
    ) -> Result<(Wallet, Digest, [Packet; 3]), Error> {
        if owner >= OWNERS {
            return Err(Error::Shape);
        }
        let mut rng = XofRng::from_os().map_err(|_| Error::Entropy)?;
        let mut body: [u64; WORDS] = array::from_fn(|_| rng.next_u64());
        body[..2].copy_from_slice(&selectors);
        let digest = hash(self.header(owner, false), &body);
        let wallet = Wallet {
            owner,
            program: self.id,
            digest,
            pads: [body[2], body[3]],
            salt: [body[4], body[5]],
        };
        let split = body.map(|x| share_word(x, &mut rng));
        let packets = array::from_fn(|i| Packet {
            parts: split.map(|s| [s.0[i], s.0[(i + 1) % 3]]),
        });
        Ok((wallet, digest, packets))
    }
}

fn hash(header: [u64; 4], body: &[u64]) -> Digest {
    let mut words = header.to_vec();
    words.extend(body);
    seal::hash_u64s(&words)
}

/// One holder's two replicas of a single wallet's data.
pub struct Packet {
    pub parts: [[u64; 2]; WORDS],
}
pub struct Wallet {
    owner: usize,
    program: Digest,
    digest: Digest,
    pads: Balance,
    salt: [u64; 2],
}
pub struct Claim {
    owner: usize,
    amount: Balance,
    salt: [u64; 2],
}
impl Claim {
    pub fn amount(&self) -> Balance {
        self.amount
    }
}

/// Public record for independently checking the proof. Verification always
/// takes the expected program and roster from the verifier, never from here.
#[derive(Clone, PartialEq, Eq)]
pub struct Receipt {
    pub masked: Accounts,
    pub claims: [Digest; OWNERS],
    pub proof: Vec<u8>,
}
struct Settlement<'a> {
    program: &'a Program,
    inputs: [Digest; OWNERS],
    masked: Accounts,
    claims: [Digest; OWNERS],
}

fn bit(i: usize) -> Lin {
    Lin::wire(Wire(i as u32))
}
fn constrain(t: &mut Tape, delta: Lin) {
    t.rows.push(QuadRow {
        a: delta,
        b: Lin::u64(1),
        c: Lin::zero(),
    });
}
fn base<C: Circuit>(p: &Program, c: &mut C, x: &[C::W]) -> Vec<C::W> {
    let totals = p.totals(c, x);
    x.iter()
        .flat_map(|v| (0..64).map(|b| v.shr(b).mask(1)))
        .chain(
            totals
                .iter()
                .flat_map(|v| (0..TOTAL_BITS as u32).map(|b| v.shr(b).mask(1))),
        )
        .collect()
}
impl Relation for Settlement<'_> {
    fn width(&self) -> usize {
        WIDTH
    }
    fn statement(&self) -> Digest {
        let mut msg = b"prefix-settlement/v1".to_vec();
        msg.extend(self.program.id);
        for i in 0..OWNERS {
            msg.extend(self.inputs[i]);
            for x in self.masked[i] {
                msg.extend(x.to_le_bytes());
            }
            msg.extend(self.claims[i]);
        }
        hash_leaf(&msg)
    }
    fn fill_clear(&self, x: &[u64]) -> Result<Vec<Fp>, Error> {
        if x.len() != WIDTH {
            return Err(Error::Shape);
        }
        Ok(base(self.program, &mut Clear, x)
            .into_iter()
            .map(Fp::new)
            .collect())
    }
    fn fill_mpc(&self, c: &mut impl Physical, x: &[Shares<u64>]) -> Result<Vec<Shares<Fp>>, Error> {
        if x.len() != WIDTH {
            return Err(Error::Shape);
        }
        let bits = base(self.program, c, x);
        seal::to_fp_vec(c, &bits)
    }
    fn build_tape(&self, t: &mut Tape) {
        let n = WIDTH * 64 + TOTAL_BITS * OWNERS * ASSETS;
        t.num_wires = n;
        t.base_ids = (0..n as u32).collect();
        t.wire_depth = vec![0; n];
        for i in 0..n {
            t.rows.push(QuadRow {
                a: bit(i),
                b: bit(i).sub(&Lin::u64(1)),
                c: Lin::zero(),
            });
        }
        let mut due = vec![Lin::zero(); OWNERS * ASSETS];
        for lane in 0..SLOTS {
            let plan = self.program.plan(t, |i| bit(i * 64 + lane));
            for (paid, leg) in plan.iter().zip(&self.program.legs) {
                let from = leg.payer as usize * ASSETS + leg.asset as usize;
                let to = leg.payee as usize * ASSETS + leg.asset as usize;
                due[from].add_assign(&Lin::u64(1).sub(paid));
                due[to].add_assign(paid);
            }
        }
        for i in 0..OWNERS {
            let start = i * WORDS * 64;
            let mut output = Vec::new();
            for asset in 0..ASSETS {
                let idx = i * ASSETS + asset;
                let mut value = Lin::zero();
                for j in 0..TOTAL_BITS {
                    let b = bit(WIDTH * 64 + idx * TOTAL_BITS + j);
                    value.add_assign(&b.scale(Fp::new(1 << j)));
                    let pad = bit(start + (2 + asset) * 64 + j);
                    let decoded = if (self.masked[i][asset] >> j) & 1 == 0 {
                        pad
                    } else {
                        Lin::u64(1).sub(&pad)
                    };
                    constrain(t, b.sub(&decoded));
                    output.push(b);
                }
                constrain(t, value.sub(&due[idx]));
                output.resize((asset + 1) * 64, Lin::zero());
            }
            output.extend((start + 4 * 64..start + 6 * 64).map(bit));
            for (claim, body, digest) in [
                (
                    false,
                    (start..start + WORDS * 64).map(bit).collect(),
                    self.inputs[i],
                ),
                (true, output, self.claims[i]),
            ] {
                t.seals.push(SealSpec {
                    hdr: seal::header_limbs(self.program.header(i, claim))
                        .map(Lin::constant)
                        .to_vec(),
                    body_bits: body,
                    digest: seal::unpack_digest(&digest).map(Lin::constant).to_vec(),
                });
            }
        }
    }
}

impl Program {
    /// Each role runs this with the same public book and only its own packets.
    /// An input commitment covers all 64 slots. Never reuse packets.
    pub fn prove<L: Channels>(
        &self,
        inputs: [Digest; OWNERS],
        packets: [Packet; OWNERS],
        role: &mut Role<L>,
    ) -> Result<Receipt, Error> {
        let mut rel = Settlement {
            program: self,
            inputs,
            masked: [[0; ASSETS]; OWNERS],
            claims: [[0; 50]; OWNERS],
        };
        role.agree(&proof::to_words(&rel.statement()))?;
        let i = role.index;
        let x: Vec<_> = packets
            .into_iter()
            .flat_map(|p| p.parts)
            .map(|pair| {
                let mut s = Shares::default();
                s.0[i] = pair[0];
                s.0[(i + 1) % 3] = pair[1];
                s
            })
            .collect();
        let replica = |j: usize| {
            hash_leaf(
                &x.iter()
                    .flat_map(|s: &Shares<u64>| s.0[j].to_le_bytes())
                    .collect::<Vec<_>>(),
            )
        };
        role.check_replicas(&replica(i), &replica((i + 1) % 3))?;
        let mut checked = Checked::new(role);
        let items: Vec<_> = x
            .chunks_exact(WORDS)
            .enumerate()
            .map(|(i, body)| (self.header(i, false), body.to_vec(), inputs[i]))
            .collect();
        if !seal::check_seals_mpc(&mut checked, WORDS, &items)? {
            return Err(Error::Admission);
        }
        let totals = self.totals(&mut checked, &x);
        let mut report = Vec::new();
        for (i, amounts) in totals.chunks_exact(ASSETS).enumerate() {
            let body = &x[i * WORDS..];
            for a in 0..ASSETS {
                report.push(amounts[a].xor(body[2 + a]).mask(MASK));
            }
            let mut out = self.header(i, true).map(Shares::public).to_vec();
            out.extend(amounts);
            out.extend(&body[4..6]);
            report.extend(crate::circuit::seal(&mut checked, &out));
        }
        let opened = checked.reveal_vec(&report)?;
        for (i, row) in opened.chunks_exact(ASSETS + 7).enumerate() {
            rel.masked[i].copy_from_slice(&row[..ASSETS]);
            for (chunk, value) in rel.claims[i].chunks_mut(8).zip(&row[ASSETS..]) {
                chunk.copy_from_slice(&value.to_le_bytes()[..chunk.len()]);
            }
        }
        let proof = proof::prove_role(&rel, &x, role)?;
        let mut bytes = Vec::new();
        proof.write_to(&mut bytes).map_err(|_| Error::Encoding)?;
        Ok(Receipt {
            masked: rel.masked,
            claims: rel.claims,
            proof: bytes,
        })
    }

    /// Verification has no access to policy selectors, salts or shares.
    pub fn verify(&self, inputs: [Digest; OWNERS], receipt: &Receipt) -> Result<(), Error> {
        if receipt.proof.first() != Some(&3) || receipt.masked.iter().flatten().any(|x| *x > MASK) {
            return Err(Error::Encoding);
        }
        let rel = Settlement {
            program: self,
            inputs,
            masked: receipt.masked,
            claims: receipt.claims,
        };
        proof::read_checked(&rel, &mut receipt.proof.as_slice(), false)?;
        Ok(())
    }
}

impl Wallet {
    /// A wallet can recover a claim from the public receipt even after all
    /// three roles disappear. The ledger independently checks the receipt.
    pub fn recover(
        &self,
        program: &Program,
        inputs: [Digest; OWNERS],
        receipt: &Receipt,
    ) -> Result<Claim, Error> {
        if self.program != program.id || self.digest != inputs[self.owner] {
            return Err(Error::Admission);
        }
        program.verify(inputs, receipt)?;
        let amount = array::from_fn(|a| receipt.masked[self.owner][a] ^ (self.pads[a] & MASK));
        let claim = Claim {
            owner: self.owner,
            amount,
            salt: self.salt,
        };
        if claim.digest(program) != receipt.claims[self.owner] {
            return Err(Error::Certificate);
        }
        Ok(claim)
    }
}
impl Claim {
    fn digest(&self, p: &Program) -> Digest {
        hash(
            p.header(self.owner, true),
            &[self.amount[0], self.amount[1], self.salt[0], self.salt[1]],
        )
    }
}
