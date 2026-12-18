//! Standalone transparent PanZK slab experiment. Only public bytes and the
//! serialized proof enter verify. The .path files are differential test vectors.
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::{
    keccak::{keccak_p, keccak256},
    rng::XofRng,
};
use dsig_slab::{
    Bits, KeccakCo, KeccakSponge1BlockCo, Layout, SlabOpening, SlabProver, SlabVerifier,
    SpongeProof, Wiring, WiringProof, keccak::Variant,
};
use std::{fs, path::Path, sync::LazyLock, time::Instant};

const D: usize = 16;
const TAG: &[u8] = b"DRGQN5K";
const DOMAIN: &[u8] = b"dregg/evm-quad/v1";
const TARGET: BinTarget = BinTarget::Everyday80;
type Node = [u8; 32];

static EMPTY: LazyLock<[Node; D]> = LazyLock::new(|| {
    let mut zero = [[0; 32]; D];
    for i in 1..D {
        zero[i] = keccak256(&[TAG, &zero[i - 1].repeat(4)].concat());
    }
    zero
});

#[derive(Clone, Copy, Debug)]
enum Mode {
    Literal,
    Folded,
    Fused,
}

#[derive(Clone, Copy)]
enum Source {
    Fixed(Node),
    Output(usize),
}

#[derive(Default)]
struct Program {
    rows: Vec<[Source; 4]>,
    results: Vec<(Source, Node)>,
}

impl Program {
    fn quad(&mut self, children: [Source; 4]) -> Source {
        let i = self.rows.len();
        self.rows.push(children);
        Source::Output(i)
    }
}

struct Plan {
    layout: Layout,
    sponge: KeccakSponge1BlockCo,
    rows: Vec<[Source; 4]>,
    links: Wiring,
}

// The first child starts 56 bits into the state. Preserve byte order across
// lane boundaries. Wiring::fix_word accepts unaligned starting bit offsets.
fn fix(w: &mut Wiring, start: usize, bytes: &[u8]) {
    for (i, chunk) in bytes.chunks(8).enumerate() {
        let mut lane = [0; 8];
        lane[..chunk.len()].copy_from_slice(chunk);
        w.fix_word(start + 64 * i, u64::from_le_bytes(lane), 8 * chunk.len());
    }
}

fn digit(index: u64, level: usize) -> usize {
    ((index >> (2 * level)) & 3) as usize
}

fn lower(mode: Mode, public: &[u8]) -> Option<Program> {
    use Source::Fixed;
    // index:u32 count:u64 slot:u8 cm:32 write:32 root:32 left:32*, big-endian.
    let index = u32::from_be_bytes(public.get(..4)?.try_into().ok()?) as u64;
    let t = index.trailing_ones() as usize / 2;
    let n: usize = (0..D).map(|l| digit(index, l)).sum();
    if public.len() != 109 + 32 * n
        || public[4..12] != (index + 1).to_be_bytes()
        || usize::from(public[12]) != 30 + 3 * t + digit(index, t)
    {
        return None;
    }
    let cm = Fixed(public[13..45].try_into().ok()?);
    let write: Node = public[45..77].try_into().ok()?;
    let root: Node = public[77..109].try_into().ok()?;
    let mut left = public[109..].chunks_exact(32);
    let mut frontier = [[Fixed([0; 32]); 3]; D];
    for (l, row) in frontier.iter_mut().enumerate() {
        for child in &mut row[..digit(index, l)] {
            *child = Fixed(left.next()?.try_into().ok()?);
        }
    }
    let mut p = Program::default();
    if matches!(mode, Mode::Literal) {
        // Literal insertion and changed-count commit. Only the written
        // cell gets forwarded, and the carry out of row 15 is slot 78.
        let mut after = frontier;
        let mut carried = cm;
        for row in &frontier[..t] {
            carried = p.quad([row[0], row[1], row[2], carried]);
        }
        p.results.push((carried, write));
        if t < D {
            after[t][digit(index, t)] = carried;
        }
        let mut cur = Fixed([0; 32]);
        let mut empty = cur;
        for (l, row) in after.iter().enumerate() {
            let c = digit(index + 1, l);
            let mut children = [empty; 4];
            children[..c].copy_from_slice(&row[..c]);
            children[c] = cur;
            cur = p.quad(children);
            empty = p.quad([empty; 4]);
        }
        p.results.push((if t == D { carried } else { cur }, root));
    }
    // Literal still owes an independent receipt fold, including its zeros.
    // Folded specializes both paths independently. Fused emits just one.
    let paths = if matches!(mode, Mode::Folded) { 2 } else { 1 };
    for path in 0..paths {
        let mut cur = cm;
        let mut empty = Fixed([0; 32]);
        let mut carried = cm;
        for (l, row) in frontier.iter().enumerate() {
            let c = digit(index, l);
            let z = if matches!(mode, Mode::Literal) {
                empty
            } else {
                Fixed(EMPTY[l])
            };
            let mut children = [z; 4];
            children[..c].copy_from_slice(&row[..c]);
            children[c] = cur;
            cur = p.quad(children);
            if t == l + 1 {
                carried = cur;
            }
            if matches!(mode, Mode::Literal) {
                empty = p.quad([empty; 4]);
            }
        }
        if path == 0 && !matches!(mode, Mode::Literal) {
            p.results.push((carried, write));
        }
        p.results.push((cur, root));
    }
    Some(p)
}

fn compile(mode: Mode, public: &[u8]) -> Option<Plan> {
    let Program { rows, results } = lower(mode, public)?;
    let slots = rows.len().next_power_of_two();
    let layout = Layout::new(&[("quad", KeccakCo::vars(slots))]).ok()?;
    let sponge =
        KeccakSponge1BlockCo::new(Variant::Keccak24, layout.id("quad")?, slots, 135, 1).ok()?;
    let output = |l| sponge.bit_position(&layout, l, 0, true);
    let mut links = Wiring::default();
    for (l, children) in rows.iter().enumerate() {
        let start = sponge.bit_position(&layout, l, 0, false);
        fix(&mut links, start, TAG);
        for (c, source) in children.iter().enumerate() {
            let pos = start + 56 + 256 * c;
            match source {
                Source::Fixed(node) => fix(&mut links, pos, node),
                Source::Output(i) => links.equal_run(output(*i), pos, 256),
            }
        }
    }
    for (source, expected) in results {
        match source {
            Source::Output(i) => fix(&mut links, output(i), &expected),
            // With zero carry, the write is the public leaf itself.
            Source::Fixed(value) if value != expected => return None,
            Source::Fixed(_) => (),
        }
    }
    Some(Plan {
        layout,
        sponge,
        rows,
        links,
    })
}

impl Plan {
    // Interpret the very same graph that compiles to Wiring. The claimed
    // results and reference .path file never enter witness generation.
    fn table(&self) -> Vec<u64> {
        let slots = self.sponge.keccak.instances;
        let mut inputs = vec![[0; 25]; slots];
        let mut outputs = vec![[0; 25]; slots];
        for i in 0..slots {
            let mut msg = [0; 135];
            if let Some(children) = self.rows.get(i) {
                msg[..7].copy_from_slice(TAG);
                for (dst, source) in msg[7..].chunks_exact_mut(32).zip(children) {
                    let node = match source {
                        Source::Fixed(value) => *value,
                        Source::Output(j) => digest(&outputs[*j]),
                    };
                    dst.copy_from_slice(&node);
                }
            }
            inputs[i] = self.sponge.input_state(&msg);
            outputs[i] = inputs[i];
            keccak_p(&mut outputs[i], 24);
        }
        let mut words = vec![0; self.layout.words()];
        self.sponge
            .fill_states(&self.layout, &inputs, &outputs, &mut words);
        words
    }

    fn compare(&self, words: &[u64], path: &[u8]) {
        assert_eq!(path.len(), self.rows.len() * (135 + 32));
        for (level, row) in path.chunks_exact(167).enumerate() {
            let i = self.sponge.bit_position(&self.layout, level, 0, false) / 64;
            let o = self.sponge.bit_position(&self.layout, level, 0, true) / 64;
            let bytes = words[i..i + 25]
                .iter()
                .flat_map(|v| v.to_le_bytes())
                .collect::<Vec<_>>();
            assert_eq!(bytes[..135], row[..135]);
            assert_eq!(bytes[135], 0x81);
            assert_eq!(bytes[136..], [0; 64]);
            assert_eq!(digest(words[o..o + 25].try_into().unwrap()), row[135..]);
        }
        assert!(self.links.holds(&Bits {
            layout: &self.layout,
            words
        }));
    }
}

fn digest(state: &[u64; 25]) -> Node {
    std::array::from_fn(|i| (state[i / 8] >> (8 * (i % 8))) as u8)
}

// Keep the three canonical byte strings separate, without additional framing.
struct Proof(Vec<u8>, Vec<u8>, Vec<u8>);

fn prove(p: Plan, public: &[u8], words: Vec<u64>) -> Proof {
    let mut t = BinTranscript::new(DOMAIN);
    let mut rng = XofRng::from_seed([0; 32]); // transparent, deterministic benchmark
    let mut prover = SlabProver::commit(p.layout, words, TARGET, dsig_binfield::Destination::Offchain, public, &mut t).unwrap();
    let sponge = prover.run(&p.sponge, &mut rng, &mut t).unwrap();
    let links = prover.run(&p.links, &mut rng, &mut t).unwrap();
    let opening = prover.open(&mut t).unwrap();
    Proof(sponge.to_bytes(), links.to_bytes(), opening.to_bytes())
}

fn verify(public: &[u8], proof: &Proof) -> Result<(), &'static str> {
    verify_mode(Mode::Fused, public, proof)
}

fn verify_mode(mode: Mode, public: &[u8], proof: &Proof) -> Result<(), &'static str> {
    let p = compile(mode, public).ok_or("statement")?;
    let mut t = BinTranscript::new(DOMAIN);
    let sponge = SpongeProof::from_bytes(&proof.0).ok_or("sponge encoding")?;
    let links = WiringProof::from_bytes(&proof.1).ok_or("wiring encoding")?;
    let opening = SlabOpening::from_bytes(&proof.2).ok_or("opening encoding")?;
    let mut v = SlabVerifier::new(p.layout, &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, public, &mut t)
        .map_err(|_| "commit")?;
    v.run(&p.sponge, &sponge, &mut t).map_err(|_| "sponge")?;
    v.run(&p.links, &links, &mut t).map_err(|_| "wiring")?;
    v.finish(&opening, &mut t).map_err(|_| "opening")
}

fn controls(public: &[u8], words: &[u64], proof: &Proof) {
    let compile = |p: &[u8]| compile(Mode::Fused, p);
    for at in [0, 11, 12, 44, 76, 108, public.len() - 1] {
        let mut bad = public.to_vec();
        bad[at] ^= 1;
        assert!(verify(&bad, proof).is_err());
    }
    assert!(compile(&public[..public.len() - 1]).is_none());
    assert!(compile(&[public, &[0]].concat()).is_none());
    // Re-prove under the changed public bytes so transcript binding alone
    // cannot explain rejection. All sixteen permutations remain correct.
    for at in [44, 76, 108, public.len() - 1] {
        let mut bad = public.to_vec();
        bad[at] ^= 1;
        assert_eq!(
            verify(&bad, &prove(compile(&bad).unwrap(), &bad, words.to_vec())),
            Err("wiring")
        );
    }
    let p = compile(public).unwrap();
    for (bit, reason) in [
        (0, "wiring"),
        (56, "wiring"),
        (1079, "wiring"),
        (1080, "sponge"),
        (1088, "sponge"),
    ] {
        // Change the last message, recompute its *entire* output, and
        // advertise the matching root. Bit 56 breaks only the last link.
        let mut table = words.to_vec();
        let pos = p.sponge.bit_position(&p.layout, D - 1, bit, false);
        table[pos / 64] ^= 1 << (pos % 64);
        let i = p.sponge.bit_position(&p.layout, D - 1, 0, false) / 64;
        let o = p.sponge.bit_position(&p.layout, D - 1, 0, true) / 64;
        let mut state = table[i..i + 25].try_into().unwrap();
        keccak_p(&mut state, 24);
        table[o..o + 25].copy_from_slice(&state);
        let mut bad = public.to_vec();
        bad[77..109].copy_from_slice(&digest(&state));
        assert_eq!(
            verify(&bad, &prove(compile(&bad).unwrap(), &bad, table)),
            Err(reason)
        );
    }
    println!("Mutation checks passed, including fresh proofs for broken links, pad and capacity.");
}

fn bench(mode: Mode, public: &[u8], reps: usize) -> Proof {
    let mut times = Vec::new();
    let mut last = None;
    for _ in 0..reps {
        let start = Instant::now();
        let p = compile(mode, public).unwrap();
        let witness = p.table();
        let proof = prove(p, public, witness);
        let pt = start.elapsed();
        let start = Instant::now();
        verify_mode(mode, public, &proof).unwrap();
        times.push((pt, start.elapsed()));
        last = Some(proof);
    }
    times.sort_by_key(|t| t.0);
    let pt = times[reps / 2].0;
    times.sort_by_key(|t| t.1);
    let vt = times[reps / 2].1;
    let proof = last.unwrap();
    let plan = compile(mode, public).unwrap();
    println!(
        "{mode:?} public={} calls={} table={} proof={}+{}+{}={} B prove={pt:?} verify={vt:?}",
        public.len(),
        plan.rows.len(),
        plan.layout.words() * 8,
        proof.0.len(),
        proof.1.len(),
        proof.2.len(),
        proof.0.len() + proof.1.len() + proof.2.len()
    );
    proof
}

fn main() {
    let directory = std::env::args().nth(1).expect("path to fixtures.py output");
    let dir = Path::new(&directory);
    for name in [
        "fill",
        "five-fill",
        "v3-fill",
        "v4-fill",
        "high-fill",
        "synthetic-2",
        "synthetic-11",
        "synthetic-4294967295",
        "large-fill",
    ] {
        let public = fs::read(dir.join(format!("{name}.public"))).unwrap();
        let path = fs::read(dir.join(format!("{name}.path"))).unwrap();
        let literal = fs::read(dir.join(format!("{name}.literal"))).unwrap();
        assert_eq!(path.len(), D * 167);
        for (mode, reference) in [(Mode::Folded, path.repeat(2)), (Mode::Literal, literal)] {
            let baseline = compile(mode, &public).unwrap();
            baseline.compare(&baseline.table(), &reference);
        }
        let plan = compile(Mode::Fused, &public).unwrap();
        let words = plan.table();
        plan.compare(&words, &path);
        print!("{name} ");
        let reps = if name == "large-fill" { 5 } else { 1 };
        let proof = bench(Mode::Fused, &public, reps);
        if name == "large-fill" {
            controls(&public, &words, &proof);
            for mode in [Mode::Folded, Mode::Literal] {
                let baseline = bench(mode, &public, reps);
                assert!(verify(&public, &baseline).is_err());
            }
        }
    }
}
