//! Native single-input S03 cash-out experiment. The same key and policy
//! authorize both slots. No plan bytes are taken from the prover.
use super::*;
#[cfg(not(target_arch = "wasm32"))]
use std::io::Read;

pub(super) const PROFILE: &[u8] = b"DWW/ExitP/528/quad16/Poly64-192/21/54/104/8/salt8";
pub(super) type Request = [u64; 44];
pub(super) type Opening = [u8; 1668]; // key, policy, salt, dummy salt, index, 16 paths
type State = [usize; 25];
type Transition = (State, State);

fn words<const N: usize>(raw: &[u8]) -> [u64; N] {
    assert_eq!(raw.len(), N * 8);
    std::array::from_fn(|i| u64::from_le_bytes(raw[i * 8..i * 8 + 8].try_into().unwrap()))
}

pub(super) fn validate(public: &Request) -> Result<(), String> {
    let req = bytes(public);
    let mut preimage = [0u8; 143];
    preimage[..7].copy_from_slice(b"DRGPN5K");
    let empty = Keccak256Hash.hash_slice(&preimage);
    let zero = |x: &[u8]| x.iter().all(|&b| b == 0);
    if zero(&req[64..96])
        || zero(&req[96..128])
        || req[64..96] == req[96..128]
        || req[128..224].chunks_exact(32).any(|x| x != empty)
        || !zero(&req[224..272])
        || zero(&req[272..288])
        || !zero(&req[288..300])
        || zero(&req[300..320])
        || req[320..] != Keccak256Hash.hash_slice(&[])
    {
        return Err("not a standard ETH full withdrawal".into());
    }
    Ok(())
}

fn projections(public: &Request) -> [u64; 20] {
    let req = bytes(public);
    let mut buf = [0u8; 160];
    buf[7..23].copy_from_slice(&req[272..288]);
    buf[31..63].copy_from_slice(&req[..32]);
    buf[63] = 31;
    buf[64..].copy_from_slice(&req[32..128]);
    words(&buf)
}

fn take<const N: usize>(input: &mut &[u8]) -> [u8; N] {
    let (raw, tail) = input.split_at(N);
    *input = tail;
    raw.try_into().unwrap()
}

impl Circuit {
    pub(super) fn build(plan: &Permutation, public: &Request, private: Option<&Opening>) -> Self {
        let mut cs = Self {
            values: vec![0; WORDS],
            gates: vec![std::array::from_fn(|_| constant(0)); WORDS],
        };
        let fields = projections(public);
        let mut buf = &include_bytes!(env!("EXIT_PRIVATE_PLAN"))[..];
        for gate in &mut cs.gates[ORDINARY..ORDINARY + 724] {
            for side in gate {
                let k = u64::from_le_bytes(take(&mut buf));
                let slot = k.wrapping_sub(0xeeee000000000000);
                side.constant = if slot < 20 { fields[slot as usize] } else { k };
                for _ in 0..take::<1>(&mut buf)[0] {
                    side.terms.push(Term {
                        word: u16::from_le_bytes(take(&mut buf)) as usize,
                        tag: take::<1>(&mut buf)[0],
                        arg: take::<1>(&mut buf)[0],
                    });
                }
            }
        }
        let mut rounds = Vec::with_capacity(528);
        for _ in 0..528 {
            let src: State = std::array::from_fn(|_| u16::from_le_bytes(take(&mut buf)) as usize);
            let dst: State = std::array::from_fn(|_| u16::from_le_bytes(take(&mut buf)) as usize);
            let rc = u64::from_le_bytes(take(&mut buf));
            let b: [Side; 25] = std::array::from_fn(|j| {
                let terms = p3_native_trace::Plan::b_terms(&plan.rho, 0, j).map(|t| Term {
                    word: src[t.word],
                    ..t
                });
                Side {
                    constant: 0,
                    terms: terms.to_vec(),
                }
            });
            for j in 0..25 {
                let row = j / 5 * 5;
                let a = xor(constant(!0), b[row + (j + 1) % 5].clone());
                let y = b[row + (j + 2) % 5].clone();
                let mut z = xor(at(dst[j]), b[j].clone());
                if j == 0 {
                    z.constant = rc;
                }
                cs.gates[src[j]] = [a, y, z];
            }
            rounds.push((src, dst));
        }
        assert!(buf.is_empty());
        if let Some(w) = private {
            cs.fill(&rounds, w);
        }
        cs
    }

    // Initial-state constraints have the form ALL_ONES & (input ^ c) = affine.
    // A constant beside the input is the part of a limb the statement
    // projection leaves out, such as the dummy index bit in a nullifier.
    fn absorb_private(&mut self, rounds: &[Transition], first: usize) {
        for (j, &k) in rounds[0].0.iter().enumerate() {
            let [_, input, value] = &self.gates[ORDINARY + first + j];
            self.values[k] = eval(value, &self.values) ^ input.constant;
        }
        self.advance(rounds);
    }
    fn advance(&mut self, rounds: &[Transition]) {
        for (src, dst) in rounds {
            for (&i, &j) in src.iter().zip(dst) {
                let [x, y, z] = &self.gates[i];
                assert_eq!(self.values[j], 0);
                self.values[j] =
                    (eval(x, &self.values) & eval(y, &self.values)) ^ eval(z, &self.values);
            }
        }
    }
    fn fill(&mut self, r: &[Transition], w: &Opening) {
        self.values[KEY_AT..KEY_AT + 14].copy_from_slice(&words::<14>(&w[..112]));
        self.absorb_private(&r[..12], 512); // key
        self.absorb_private(&r[12..24], 537); // owner
        self.absorb_private(&r[24..48], 562); // real commitment
        self.absorb_private(&r[48..72], 587);
        let index = u32::from_le_bytes(w[112..116].try_into().unwrap());
        let mut current: [u64; 4] = std::array::from_fn(|j| self.values[r[71].1[j]]);
        for (level, step) in w[116..].chunks_exact(97).enumerate() {
            let rounds = &r[72 + 24 * level..96 + 24 * level];
            let base = rounds[0].0[0];
            let mut input = [0u8; 136];
            input[..7].copy_from_slice(b"DRGQN5K");
            input[135] = 0x81;
            let mut siblings = step[1..].chunks_exact(32);
            for (j, child) in input[7..135].chunks_exact_mut(32).enumerate() {
                if j == step[0] as usize {
                    child.copy_from_slice(&bytes(&current));
                } else {
                    child.copy_from_slice(siblings.next().unwrap());
                }
            }
            self.values[base..base + 17].copy_from_slice(&words::<17>(&input));
            // Four private position words and eight conditional products.
            for bit in 0..2 {
                let i = level * 2 + bit;
                let mask = 0u64.wrapping_sub(((index >> i) & 1) as u64);
                self.values[base + 25 + bit * 2] = mask;
                self.values[base + 26 + bit * 2] = mask & (1u64 << i);
            }
            for k in 0..4 {
                for side in 0..2 {
                    let [a, b, c] = &self.gates[ORDINARY + 32 * level + 6 + 3 * k + side];
                    self.values[c.terms[0].word] = eval(a, &self.values) & eval(b, &self.values);
                }
            }
            self.advance(rounds);
            current = std::array::from_fn(|j| self.values[rounds[23].1[j]]);
        }
        self.absorb_private(&r[456..468], 612); // real nullifier
        self.absorb_private(&r[480..504], 674); // randomized dummy
        self.absorb_private(&r[504..528], 699);
        self.absorb_private(&r[468..480], 637); // dummy nullifier
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(super) fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args().collect();
    if args.len() != 3 {
        return Err("expected issue|verify DIR".into());
    }
    let dir = Path::new(&args[2]);
    let read = |name: &str| fs::read(dir.join(name)).map_err(|e| e.to_string());
    let req = read("request")?;
    if req.len() != 352 {
        return Err("request length".into());
    }
    let public: Request = words(&req);
    validate(&public)?;
    let now = Instant::now();
    match args[1].as_str() {
        "issue" | "issue-test" => {
            let raw = read("opening")?;
            let opening: Opening = if args[1] == "issue-test" {
                if raw.len() != 1604 {
                    return Err("test opening length".into());
                }
                let mut fixture = [0; 1668];
                // Only the public development wallet used by the local rehearsal.
                #[cfg(workshop_p3)]
                dsig_field::keccak::turboshake256(
                    &[b"DRGPOOL5/SPEND/v1".as_slice(), &[23; 32]].concat(),
                    31,
                    &mut fixture[..32],
                );
                #[cfg(not(workshop_p3))]
                fixture[..32].copy_from_slice(include_bytes!(env!("EXIT_PRIVATE_TEST_KEY")));
                fixture[64..].copy_from_slice(&raw);
                fixture
            } else {
                raw.try_into().map_err(|_| "opening length")?
            };
            let index = u32::from_le_bytes(opening[112..116].try_into().unwrap());
            for (t, step) in opening[116..].chunks_exact(97).enumerate() {
                if step[0] != ((index >> (2 * t)) & 3) as u8 {
                    return Err("path position".into());
                }
            }
            let mut seed = [0; 32];
            fs::File::open("/dev/urandom")
                .and_then(|mut f| f.read_exact(&mut seed))
                .map_err(|e| e.to_string())?;
            let packet = prove(&KECCAK, &public, &opening, seed)?;
            println!(
                "private exit: {} bytes, prove {:?}",
                packet.len(),
                now.elapsed()
            );
            fs::write(dir.join("proof"), packet).map_err(|e| e.to_string())?;
        }
        "verify" => {
            let packet = read("proof")?;
            let recorder = p3_exit_wire::Recorder::default();
            let verified = verify(&KECCAK, &public, &packet, recorder.clone())?;
            println!("cold verification {:?}", now.elapsed());
            p3_exit_wire::export(dir, &packet, &verified, recorder)?;
        }
        _ => return Err("expected issue|verify".into()),
    }
    Ok(())
}
pub(super) const PERMUTATION: Permutation = Permutation {
    rc: [
        1,
        32898,
        9223372036854808714,
        9223372039002292224,
        32907,
        2147483649,
        9223372039002292353,
        9223372036854808585,
        138,
        136,
        2147516425,
        2147483658,
        2147516555,
        9223372036854775947,
        9223372036854808713,
        9223372036854808579,
        9223372036854808578,
        9223372036854775936,
        32778,
        9223372039002259466,
        9223372039002292353,
        9223372036854808704,
        2147483649,
        9223372039002292232,
    ],
    rho: [
        0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56,
        14,
    ],
};

#[cfg(test)]
mod tests {
    use super::*;

    /// `P3ExitForms.lean` serializes every side of every nonzero gate of the
    /// Lean graph `P3ExitGraph.gates`, in gate-index order, for the statement
    /// 1..=44, and pins the digest. `Circuit::build` must expand the same
    /// forms, projections included: `u32 gate, u8 side, u64 constant, u8
    /// count`, then `u32 word, u8 tag, u8 arg` per term.
    #[test]
    fn exit_forms_are_the_lean_gates() {
        let public: Request = std::array::from_fn(|i| i as u64 + 1);
        let cs = Circuit::build(&KECCAK, &public, None);
        let mut bytes = Vec::new();
        let mut count = 0;
        for (gate, sides) in cs.gates.iter().enumerate() {
            if sides.iter().all(|s| s.constant == 0 && s.terms.is_empty()) {
                continue;
            }
            count += 1;
            for (side, s) in sides.iter().enumerate() {
                bytes.extend((gate as u32).to_le_bytes());
                bytes.push(side as u8);
                bytes.extend(s.constant.to_le_bytes());
                bytes.push(s.terms.len() as u8);
                for t in &s.terms {
                    bytes.extend((t.word as u32).to_le_bytes());
                    bytes.extend([t.tag, t.arg]);
                }
            }
        }
        // 528 rounds of 25 chi rows, and the 724 ordinary rows less the six
        // empty rows closing each of the 16 path levels.
        assert_eq!(count, 528 * 25 + 724 - 16 * 6);
        let digest: [u8; 32] = Keccak256Hash.hash_slice(&bytes);
        assert_eq!(
            digest,
            *include_bytes!("../../../lean/Dreggference/Evm/ExitPForms.keccak")
        );

        // One changed rotation, constant or word moves the digest.
        let at = bytes.len() / 2;
        bytes[at] ^= 1;
        let other: [u8; 32] = Keccak256Hash.hash_slice(&bytes);
        assert_ne!(other, digest);
    }

    struct TestRng(u64);
    impl TestRng {
        fn raw(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn draw(&mut self) -> F {
            F::new([(); 3].map(|_| K::new(self.raw())))
        }
    }

    fn book() -> serde_json::Value {
        serde_json::from_str(include_str!("../../../lean/Dreggference/Evm/ExitP.json")).unwrap()
    }

    /// The constant and matrix reading of the given gates at `u`, `gamma`
    /// and the table point `v`, as the prover and verifier expand them.
    fn reading(cs: &Circuit, gates: &[usize], u: &[F], gamma: F, v: &[F]) -> (F, F) {
        let terms = wire::affine(u, gamma, |emit| {
            for &g in gates {
                for (j, side) in cs.gates[g].iter().enumerate() {
                    emit(g, j, side.constant, &side.terms);
                }
            }
        });
        wire::terminal(&[terms], v)
    }

    /// The ExitP tape `P3ExitTape.lean` compiles returns, at sampled points
    /// and statements, the constant and matrix of the 724 ordinary rows of
    /// `Circuit::build`, with the 20 statement projections as its public
    /// words, as `P3NativeOrdinary.progLayout _ _ 984 1144` reads them.
    #[test]
    fn exit_tape_matches_the_ordinary_terms() {
        let (tape, fields) = wire::ordinary_tape(&book());
        let rows: Vec<usize> = (ORDINARY..ORDINARY + 724).collect();
        let mut rng = TestRng(0x0e17_7a9e);
        for _ in 0..4 {
            let public: Request = std::array::from_fn(|_| rng.raw());
            let cs = Circuit::build(&KECCAK, &public, None);
            let u = [(); 20].map(|_| rng.draw());
            let v = [(); 20].map(|_| rng.draw());
            let gamma = rng.draw();
            let scalars: Vec<F> = u.iter().chain(&v).copied().chain([gamma]).collect();
            assert_eq!(
                wire::run_tape(&tape, &fields, &scalars, &projections(&public)),
                reading(&cs, &rows, &u, gamma, &v)
            );
        }
    }

    /// The extra kernel `P3ExitRegular.privateProfile` runs returns the
    /// constant and matrix of the 1,200 round gates of the two dummy-note
    /// ports, which sit in words 25 to 28 of other ports' cells
    /// (`P3ExitGraph.sparse`), from the registers `P3ExitRegular` fills:
    /// zero, one, `u`, `v`, `gamma`, the offset weights 25 to 28 of
    /// `u[6:11]` and `v[6:11]`, the 64 rotation correlations of the bit
    /// points and four sums over the dummy rows `r + 3`, rounds 0 to 23, of
    /// the round weights of `u[15:20]` and `v[15:20]`.
    #[test]
    fn exit_kernel_matches_the_dummy_rounds() {
        let book = book();
        let kernel = &book["extraKernel"];
        let at = |key: &str| kernel[key].as_u64().unwrap() as usize;
        let ops: Vec<[usize; 3]> = kernel["ops"]
            .as_array()
            .unwrap()
            .iter()
            .map(|op| std::array::from_fn(|i| op[i].as_u64().unwrap() as usize))
            .collect();
        let mut dummy = Vec::new();
        for port in 0..2 {
            for round in 0..24 {
                for lane in 0..25 {
                    let (y, x) = (lane / 5, lane % 5);
                    let (offset, group) = if x < 4 { (x, y) } else { (y % 4, 5 + y / 4) };
                    let cell = 16 * (round + 3) + 8 * port + group;
                    dummy.push(32 * cell + 25 + offset);
                }
            }
        }
        let mut rng = TestRng(0xd0_77e5);
        let cs = Circuit::build(&KECCAK, &std::array::from_fn(|i| i as u64 + 1), None);
        assert!(dummy.iter().all(|&g| cs.gates[g].iter().any(|s| !s.terms.is_empty())));
        for _ in 0..4 {
            let u = [(); 20].map(|_| rng.draw());
            let v = [(); 20].map(|_| rng.draw());
            let gamma = rng.draw();
            let (ub, vb) = (wire::eq(&u[..6]), wire::eq(&v[..6]));
            let (ul, vl) = (wire::eq(&u[6..11]), wire::eq(&v[6..11]));
            let (ur, vr) = (wire::eq(&u[15..20]), wire::eq(&v[15..20]));
            let rot: Vec<F> = (0..64)
                .map(|s| (0..64).fold(ZERO, |a, i| a + ub[(i + s) % 64] * vb[i]))
                .collect();
            let sum = |f: &dyn Fn(usize) -> F| (0..24).fold(ZERO, |a, r| a + f(r));
            let rc = |r: usize| (0..64).filter(|b| KECCAK.rc[r] >> b & 1 == 1).fold(ZERO, |a, b| a + ub[b]);
            let mut regs = vec![ZERO, ONE];
            regs.extend(u.iter().chain(&v).copied().chain([gamma]));
            regs.extend(&ul[25..29]);
            regs.extend(&vl[25..29]);
            regs.extend(&rot);
            regs.extend([
                sum(&|r| ur[r + 3] * vr[r + 3]),
                sum(&|r| ur[r + 3] * vr[r + 4]),
                sum(&|r| ur[r + 3]),
                sum(&|r| ur[r + 3] * rc(r)),
            ]);
            assert_eq!(regs.len(), 119);
            for &[op, x, y] in &ops {
                regs.push(if op == 1 { regs[x] * regs[y] } else { regs[x] + regs[y] });
            }
            assert_eq!(
                (regs[at("offset")], regs[at("linear")]),
                reading(&cs, &dummy, &u, gamma, &v)
            );
        }
    }
}
