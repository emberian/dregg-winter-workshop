// SPDX-License-Identifier: AGPL-3.0-or-later
//! The studio of private generative pieces, in a browser, with the engine's own code (`panzk_zkvm::solana_squared::collection`).
//!
//! A picture is drawn, and a proof made, on the device of whoever has the secret: the seed and the settings go into this module and nothing that has them comes out.
//! A piece that the node shows is taken when the collection it is in has the state of the ledger's account, which `wallet.wasm` has checked under a certified header;
//! and a mint's proof is checked here as every member of the committee checks it.
//!
//! What moves a piece is the holder's spend key, which the page never has: `wallet.wasm` leaves a [`MoveJob`] when its user has approved, and [`prove`] takes it.
//!
//! The module's only imports are four functions of the browser's GPU (`dreggference/web/webgpu-prover`), which take numbers and give numbers, so it has no way to
//! send what it is given anywhere. Without a GPU it does not call them. A request is JSON beside one blob of bytes, and so is an answer.

use dsig_field::keccak::{RC12, round as keccak_round};
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address};
use dsig_slab::slab_circuit::SlabCircuitProof;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use zeroize::Zeroize;

#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/collection.rs"]
#[allow(dead_code)]
pub mod collection;
#[path = "../../../../crates/oblivious-naming/src/kept.rs"]
#[allow(dead_code)]
pub mod kept;
#[cfg(target_arch = "wasm32")]
#[path = "../../../webgpu-prover/wasm/src/device.rs"]
mod device;

pub type Digest = [u8; 50];
type Key = Digest;

/// What the engine's file takes from its crate.
pub struct Delta {
    pub delta: i64,
}
pub struct LegStatement {
    pub tx: Digest,
    pub key: Key,
    pub before: Digest,
    pub after: Digest,
    pub deltas: Vec<Delta>,
}
mod bushel_host {
    pub use dsig_field::keccak::digest50_framed as digest50;
}

use collection::{Book, CANVAS_WORDS, CollectionKey, Given, Handover, MoveJob, NewPiece, STUDIO, Secret, TraitProof, art, pixels, word_guest::WordGuest, words4};

const STUDIO_WORD_PINS_RAW: &[u8; 128] = include_bytes!(concat!(env!("OUT_DIR"), "/studio_pins.bin"));

fn studio_word_pin(index: usize) -> [u8; 32] {
    let start = index * 32;
    STUDIO_WORD_PINS_RAW[start..start + 32].try_into().unwrap()
}

/// Authenticate the whole length-delimited `(guest.words.slbc, guest.words.slrn)` pair
/// against its compile-time SHA-256 pin before loading either file. The caller cannot
/// supply a different witness schedule for a pinned drawing or move word circuit.
fn load_word_guest<'a>(src: &'static collection::Guest, expected_pin: [u8; 32], blob: &'a [u8]) -> Result<WordGuest<'a>, String> {
    if <[u8; 32]>::from(Sha256::digest(blob)) != expected_pin {
        return Err("The Studio word circuit does not match this wallet.".into());
    }
    let take = |bytes: &[u8]| -> Result<usize, String> {
        let len: [u8; 4] = bytes.get(..4).ok_or("Invalid Studio witness framing.")?.try_into().unwrap();
        Ok(u32::from_le_bytes(len) as usize)
    };
    let key_len = take(blob)?;
    let rest = blob.get(4..).ok_or("Invalid Studio witness framing.")?;
    let (key, tail) = rest.split_at_checked(key_len).ok_or("Invalid Studio witness framing.")?;
    let order_len = take(tail)?;
    let order = tail.get(4..).ok_or("Invalid Studio witness order.")?;
    if order_len != order.len() {
        return Err("Invalid Studio witness order.".into());
    }
    let pin = WordGuest::registration(src, key, order);
    WordGuest::load(src, key, order, &pin)
}

fn mint_guest(kind: u8, blob: &[u8]) -> Result<WordGuest<'_>, String> {
    let src = collection::piece_program(kind).ok_or("No such drawing program.")?;
    load_word_guest(src, studio_word_pin(usize::from(kind)), blob)
}

fn move_guest(blob: &[u8]) -> Result<WordGuest<'_>, String> {
    load_word_guest(collection::move_program(), studio_word_pin(3), blob)
}

/// Magic prefix for a bundled Studio handover/mint returned by `ssq_prove` / `Call::Mint`:
/// `SSQMVW01 || u32_le(given_bytes.len()) || given_bytes || word_proof_wire_bytes`.
pub const HANDOVER_WORDS_MAGIC: &[u8; 8] = b"SSQMVW01";

/// Magic prefix for a side-loaded handover proving job sent to `ssq_prove`:
/// `DRGAJBW1 || u32_le(move_job_len) || move_job_bytes || framed_move_word_circuit_blob`.
pub const BOUND_MOVE_JOB_MAGIC: &[u8; 8] = b"DRGAJBW1";

/// Exact `HashSpongeKind::TurboShake12::hash64` compression matching `panzk_ledger::solana_squared::step::h`.
fn ts12_h(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let mut st = [0u64; 25];
    st[..4].copy_from_slice(&a);
    st[4..8].copy_from_slice(&b);
    st[8] = 0x1F;
    st[16] = 1u64 << 63;
    for rc in RC12 {
        keccak_round(&mut st, rc);
    }
    [st[0], st[1], st[2], st[3]]
}

/// Exact `panzk_ledger::solana_squared::step::chain`.
fn ts12_chain(blocks: &[[u64; 4]]) -> [u64; 4] {
    blocks.iter().fold([0u64; 4], |acc, &b| ts12_h(acc, b))
}

fn short_digest50(d: &Digest) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap()))
}

// The randomness comes with each request. The crates below link a source for provers this module does not call.
#[cfg(target_arch = "wasm32")]
getrandom_02::register_custom_getrandom!(no_randomness);
#[cfg(target_arch = "wasm32")]
fn no_randomness(_: &mut [u8]) -> Result<(), getrandom_02::Error> {
    Err(getrandom_02::Error::UNSUPPORTED)
}

macro_rules! program {
    ($name:literal, $steps:literal) => {
        ($name, include_bytes!(concat!("../../../../../rvlift/guests/elf/rv64/", $name)), $steps)
    };
}
/// The programs that are proved, as `rvlift/guests` builds them: name, ELF, and the instructions of a run, which are the same for every input. Those that draw are first,
/// in the order of `collection::KINDS`.
pub const PROGRAMS: [(&str, &[u8], u64); 5] = [
    program!("gen_art_agate", 477_023),
    program!("gen_art_bloom", 853_073),
    program!("gen_art_weave", 838_815),
    program!("gen_art_move", 11_285),
    program!("gen_art_trait", 3_798),
];

fn guest(program: usize) -> &'static collection::Guest {
    match program {
        3 => collection::move_program(),
        4 => collection::trait_program(),
        k => collection::piece_program(k as u8).expect("a program of PROGRAMS"),
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase", deny_unknown_fields)]
enum Call {
    /// The programs: their names, digests and sizes.
    Programs,
    /// The ELF of program `which`: the answer's blob.
    Elf { which: usize },
    /// The palettes: their names, and the 32 colours of each.
    Palettes,
    /// The picture that program `kind` draws from a secret, its traits, and the digest that a studio takes once. The answer's blob is 128 rows of 128 pixels, four bytes
    /// each.
    Draw { kind: u8, secret: Drawn },
    /// Prove the picture of program `kind` and mint it to the payment address `to`, `shown` to everybody or encrypted. The answer's blob is what the node takes.
    Mint { kind: u8, secret: Drawn, shown: bool, to: String, at: At, random: String, gpu: bool, #[serde(default)] bound: bool },
    /// Check such a blob as a member of the committee does.
    Check { at: At },
    /// Fresh worker check: pinned public drawing word-circuit pair followed by the full `SSQMVW01` mint frame.
    CheckMint { at: At, kind: u8, program_bytes: usize },
    /// Take the studio: the blob, `names` and `doors` being the names' and the doors' parts of the state `state` of the account `account`.
    Studio(StudioState),
    /// The picture of piece `number`, for whoever has the key it is encrypted under, or without one where it was shown.
    Picture { number: u64, content_key: Option<String> },
    /// Check that the blob, a mint, is that of piece `number`.
    Provenance { number: u64, at: At },
    /// Prove that trait `which` of piece `number` is from `least` to `most`, for whoever asked `asked`. The answer's blob is the proof.
    Trait { number: u64, trait_word: String, trait_salt: String, which: u8, least: u8, most: u8, asked: String, level: u8, random: String, gpu: bool },
    /// Check such a proof: the blob.
    CheckTrait { number: u64, which: u8, least: u8, most: u8, asked: String, level: u8 },
}

/// The secret of a piece: its seed in hex, its palette and its detail, each below 16.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Drawn {
    seed: String,
    palette: u8,
    detail: u8,
}

/// Bound-key composite directory account frame (`SolanaSquaredDirectoryLeg` `Frame`),
/// verified directly against the L1-certified `VkAccount.commitment`.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct BoundFrameInput {
    directory: String,
    studio: String,
    doors: String,
    config: String,
}

/// Node-supplied studio pointers verified against the certified ledger state.
/// Unknown future node fields (such as `proofMode` or extra metadata) are ignored, while
/// every required field remains strictly validated.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct StudioState {
    names: String,
    doors: String,
    account: String,
    state: String,
    #[serde(default)]
    bound_frame: Option<BoundFrameInput>,
}

/// The ledger, by its instance, and the level of its proofs: 0 for 80 bits, 1 for 128.
/// Derived from node `/network` and `/studio` metadata, so unknown future node fields are ignored.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct At {
    instance: String,
    level: u8,
}

fn bytes<const N: usize>(what: &str, h: &str) -> Result<[u8; N], String> {
    hex::decode(h).ok().and_then(|b| b.try_into().ok()).ok_or_else(|| format!("{what} is not {N} bytes in hex"))
}

fn number(what: &str, s: &str) -> Result<u64, String> {
    s.parse().map_err(|_| format!("{what} is not a number"))
}

impl Drawn {
    fn read(&self) -> Result<Secret, String> {
        if self.palette > 15 || self.detail > 15 {
            return Err("The palette and the detail are below 16.".into());
        }
        Ok(Secret { seed: words4(&bytes("the seed", &self.seed)?), settings: u64::from(self.palette | self.detail << 4) })
    }
}

impl Drop for Drawn {
    fn drop(&mut self) {
        self.seed.zeroize();
    }
}

impl At {
    fn account(&self) -> Result<Digest, String> {
        Ok(kept::studio(&bytes("the instance", &self.instance)?))
    }
}

fn studio() -> CollectionKey {
    CollectionKey::new(STUDIO)
}

fn drawn_by(kind: u8) -> Result<art::Kind, String> {
    collection::KINDS.get(usize::from(kind)).copied().ok_or_else(|| "There is no such program.".into())
}

fn rgba(kind: u8, canvas: &[u64; CANVAS_WORDS]) -> Vec<u8> {
    pixels(kind, canvas).into_iter().flatten().collect()
}

/// Two uses of one randomness.
fn split(random: &str) -> Result<[[u8; 32]; 2], String> {
    let r: [u8; 32] = bytes("the randomness", random)?;
    Ok([1u8, 2].map(|n| bushel_host::digest50(b"solana2-art.random/v1", &[&[n], &r])[..32].try_into().expect("32 bytes")))
}

/// Run a prover with the browser's GPU, or without.
fn on<R>(gpu: bool, shown: bool, f: impl FnOnce() -> R) -> R {
    #[cfg(target_arch = "wasm32")]
    if gpu {
        let policy = if shown { device::WebGpu::ALL } else { device::WebGpu::PUBLIC };
        return device::with_webgpu(policy, f);
    }
    let _ = (gpu, shown);
    f()
}

/// Frame `(given, word_proof)` for `ssq_prove` so the browser sends both the collection
/// record/envelope proof and the hiding `WordGuest` (`Common128` `BinExt192` `CanopyPaths`)
/// proof for `studio_move_bound` ClosingBook lane-18 discharge.
pub fn encode_bound_handover(given: &[u8], word_proof: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(12 + given.len() + word_proof.len());
    out.extend_from_slice(HANDOVER_WORDS_MAGIC);
    out.extend_from_slice(&(given.len() as u32).to_le_bytes());
    out.extend_from_slice(given);
    out.extend_from_slice(word_proof);
    out
}

/// Prove a framed `DRGAJBW1` [`MoveJob`] + side-loaded SHA-256-pinned `gen_art_move` word
/// circuit, producing BOTH `Given::On(moved).to_bytes()` and the hiding `WordGuest`
/// (`Common128` `BinExt192` `CanopyPaths`) handover proof for `studio_move_bound` ClosingBook
/// lane-18 discharge. Always zeroizes `sk` and `seed` before returning.
pub fn prove_with_words(input: &[u8]) -> Result<(Vec<u8>, Vec<u8>), String> {
    let rest = input
        .strip_prefix(BOUND_MOVE_JOB_MAGIC)
        .ok_or("Missing Studio move word circuit.")?;
    let (len_bytes, rest) = rest.split_at_checked(4).ok_or("Invalid Studio move job framing.")?;
    let job_len = u32::from_le_bytes(len_bytes.try_into().unwrap()) as usize;
    let (job_bytes, guest_blob) = rest.split_at_checked(job_len).ok_or("Truncated Studio move job.")?;
    let mut job = MoveJob::from_bytes(job_bytes).ok_or("Not a move to prove.")?;
    let word_seed: [u8; 32] = bushel_host::digest50(b"solana2-art.move-words/v1", &[&job.seed])[..32]
        .try_into()
        .expect("32 bytes");
    let key = studio();
    let result = (|| {
        let guest = move_guest(guest_blob)?;
        let moved = Handover::of_job(&key, &[0; 50], &job)
            .map_err(|e| format!("The move was not proved: {e}."))?;
        let word = guest
            .handover(&key, &job.account, &moved, &job.held, &job.sk, word_seed)
            .map_err(|e| format!("The lane-18 move was not proved: {e}."))?;
        Ok::<_, String>((guest, moved, word))
    })();
    job.sk.zeroize();
    job.seed.zeroize();
    let (guest, moved, word) = result?;
    moved
        .check(&key, &job.account, &[0; 50], collection::level(job.level)?)
        .map_err(|_| "The proof does not check. Nothing was sent.")?;
    guest
        .verify(&moved.before.holder, &word.context, &word.proof)
        .map_err(|_| "The lane-18 move proof does not check. Nothing was sent.")?;
    Ok((Given::On(Box::new(moved)).to_bytes(), word.proof.to_wire_bytes()))
}

/// The move of a [`MoveJob`], checked as a member of the committee checks it: `Given::to_bytes`.
pub fn prove(job: &[u8]) -> Result<Vec<u8>, String> {
    Ok(prove_with_words(job)?.0)
}

/// A piece as everybody sees it.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Piece {
    number: u64,
    kind: u8,
    shown: bool,
    moves: u64,
    /// Digests of the picture and of the seed and settings.
    art: String,
    process: String,
    /// For the wallet, which finds its own among them.
    record: String,
    envelope: String,
}

type Answer = (Value, Vec<u8>);

#[derive(Default)]
pub struct Desk {
    book: Option<Book>,
}

impl Desk {
    fn book(&self) -> Result<&Book, String> {
        self.book.as_ref().ok_or_else(|| "The studio is not here yet.".into())
    }

    fn at(&self, number: u64) -> Result<(&Book, usize), String> {
        let b = self.book()?;
        let at = usize::try_from(number).ok().filter(|i| *i < b.records.len()).ok_or("There is no piece of that number.")?;
        Ok((b, at))
    }

    pub fn call(&mut self, request: &[u8], blob: &[u8]) -> Result<Answer, String> {
        match serde_json::from_slice(request).map_err(|e| format!("Not a request: {e}"))? {
            Call::Programs => {
                let of = |(i, (name, elf, steps)): (usize, &(&str, &[u8], u64))| {
                    json!({ "name": name, "elfBytes": elf.len(), "elfSha256": hex::encode(Sha256::digest(elf)), "instructions": steps, "key": hex::encode(guest(i).digest()), "words": guest(i).words() })
                };
                Ok((PROGRAMS.iter().enumerate().map(of).collect(), vec![]))
            }
            Call::Elf { which } => Ok((Value::Null, PROGRAMS.get(which).ok_or("There is no such program.")?.1.to_vec())),
            Call::Palettes => {
                let of = |(which, name): (usize, &&str)| json!({ "name": name, "colours": art::colours(which as u64).map(|c| hex::encode(&c.to_le_bytes()[..3])) });
                Ok((art::PALETTE_NAMES.iter().enumerate().map(of).collect(), vec![]))
            }
            Call::Draw { kind, secret } => {
                let p = art::piece(drawn_by(kind)?, &secret.read()?);
                Ok((json!({ "traits": p.traits.to_string(), "process": hex::encode(collection::digest(&p.unique)) }), rgba(kind, &p.canvas)))
            }
            Call::Mint { kind, secret, shown, to, at, random, gpu, bound } => {
                let ([m, seed], to) = (split(&random)?, Address(bytes::<ADDRESS_BYTES>("the payment address", &to)?));
                let guest = bound.then(|| mint_guest(kind, blob)).transpose()?;
                let (secret, account, level) = (secret.read()?, at.account()?, collection::level(at.level)?);
                let made = on(gpu, shown, || NewPiece::make(&studio(), &account, kind, &secret, shown, &to, level, &m, seed)).map_err(|e| format!("The piece was not proved: {e}."))?;
                let (process, proof) = (hex::encode(made.process()), made.proof.to_wire_bytes().len());
                let evidence = if let Some(guest) = guest {
                    let word_seed = bushel_host::digest50(b"solana2-art.mint-words/v1", &[&seed])[..32]
                        .try_into().expect("32 bytes");
                    let word = guest.mint(&studio(), &account, &made, &secret, word_seed)?;
                    let ctx = guest.mint_statement(&studio(), &account, &made)?;
                    guest.verify(&made.written[..], &ctx, &word)?;
                    let bytes = word.to_wire_bytes();
                    let given = Given::New(Box::new(made)).to_bytes();
                    encode_bound_handover(&given, &bytes)
                } else {
                    Given::New(Box::new(made)).to_bytes()
                };
                Ok((json!({ "process": process, "proofBytes": proof }), evidence))
            }
            Call::CheckMint { at, kind, program_bytes } => {
                let (program, frame) = blob.split_at_checked(program_bytes).ok_or("Missing drawing program.")?;
                let guest = mint_guest(kind, program)?;
                let frame = frame.strip_prefix(HANDOVER_WORDS_MAGIC).ok_or("Missing Studio mint proof.")?;
                let (n, frame) = frame.split_at_checked(4).ok_or("Missing Studio proof length.")?;
                let n = u32::from_le_bytes(n.try_into().unwrap()) as usize;
                let (given, word) = frame.split_at_checked(n).ok_or("Incomplete Studio proof.")?;
                let Some(Given::New(piece)) = Given::from_bytes(given) else { return Err("Not a Studio mint.".into()) };
                if piece.kind != kind {
                    return Err("Drawing program does not match the minted piece.".into());
                }
                let key = studio();
                let account = at.account()?;
                let ctx = guest.mint_statement(&key, &account, &piece)?;
                piece.check(&key, &account, collection::level(at.level)?)?;
                let proof = collection::word_guest::Proof::decode(word).ok_or("Invalid Studio word proof.")?;
                guest.verify(&piece.written[..], &ctx, &proof)?;
                Ok((Value::Null, vec![]))
            }
            Call::Check { at } => {
                let (account, level) = (at.account()?, collection::level(at.level)?);
                let checked = match Given::from_bytes(blob).ok_or("Not a piece.")? {
                    Given::New(p) => p.check(&studio(), &account, level).map(|_| ()),
                    Given::On(h) => h.check(&studio(), &account, &[0; 50], level).map(|_| ()),
                };
                checked.map(|()| (Value::Null, vec![])).map_err(|e| format!("The proof does not check: {e}."))
            }
            Call::Studio(StudioState { names, doors, account, state, bound_frame }) => {
                let lies = "The node's studio is not the ledger's.";
                let b = Book::from_bytes(blob).ok_or(lies)?;
                if b.key != studio() {
                    return Err("The network's studio has other programs than this page. The page and the network were not made from one build.".into());
                }
                if bytes::<32>("the account", &account)? != kept::ACCOUNT {
                    return Err(lies.into());
                }
                let state_bytes = bytes::<32>("the state", &state)?;
                if let Some(bf) = bound_frame {
                    let studio_short = short_digest50(&b.state().commitment());
                    let bf_dir = words4(&bytes::<32>("boundFrame.directory", &bf.directory)?);
                    let bf_studio = words4(&bytes::<32>("boundFrame.studio", &bf.studio)?);
                    let bf_doors = words4(&bytes::<32>("boundFrame.doors", &bf.doors)?);
                    let bf_config = words4(&bytes::<32>("boundFrame.config", &bf.config)?);
                    if bf_studio != studio_short || ts12_chain(&[bf_dir, studio_short, bf_doors, bf_config]) != words4(&state_bytes) {
                        return Err(lies.into());
                    }
                } else {
                    let of = kept::state(&bytes("the names' state", &names)?, &b.state().commitment(), &bytes("the doors' state", &doors)?);
                    if state_bytes != of {
                        return Err(lies.into());
                    }
                }
                let piece = |(i, (r, e)): (usize, (&collection::Record, &collection::Envelope))| {
                    let (mut record, mut envelope) = (vec![], vec![]);
                    r.write(&mut record);
                    e.write(&mut envelope);
                    let process = hex::encode(b.process(i as u64).expect("a piece has a process"));
                    Piece { number: i as u64, kind: r.kind, shown: r.shown, moves: r.moves, art: hex::encode(r.art), process, record: hex::encode(record), envelope: hex::encode(envelope) }
                };
                let all: Vec<Piece> = b.records.iter().zip(&b.envelopes).enumerate().map(piece).collect();
                self.book = Some(b);
                Ok((json!(all), vec![]))
            }
            Call::Picture { number, content_key } => {
                let (b, at) = self.at(number)?;
                let (r, canvas) = (&b.records[at], &b.canvases[at]);
                if r.shown {
                    return Ok((Value::Null, rgba(r.kind, canvas)));
                }
                let key = words4(&bytes("the key", &content_key.ok_or("The picture is encrypted.")?)?);
                let open = collection::uncovered(canvas, &key, r).ok_or("That key does not open the picture.")?;
                Ok((Value::Null, rgba(r.kind, &open)))
            }
            Call::Provenance { number, at } => {
                let (b, i) = self.at(number)?;
                let Some(Given::New(p)) = Given::from_bytes(blob) else { return Err("Not the proof of a piece.".into()) };
                let (made, process) = p.check(&studio(), &at.account()?, collection::level(at.level)?).map_err(|e| format!("The proof does not check: {e}."))?;
                let r = &b.records[i];
                let same = (made.kind, made.art, made.traits, made.cipher, made.content, made.shown) == (r.kind, r.art, r.traits, r.cipher, r.content, r.shown) && b.process(number) == Some(&process);
                if same { Ok((json!({ "proofBytes": p.proof.to_wire_bytes().len() }), vec![])) } else { Err("The proof is of another piece.".into()) }
            }
            Call::Trait { number: of, trait_word, trait_salt, which, least, most, asked, level, random, gpu } => {
                let (b, at) = self.at(of)?;
                let traits = (number("the traits", &trait_word)?, words4(&bytes("the salt", &trait_salt)?));
                let (level, [seed, _]) = (collection::level(level)?, split(&random)?);
                let p = on(gpu, false, || TraitProof::prove(&b.records[at], traits, which, [least, most], asked.as_bytes(), level, seed)).map_err(|e| format!("The trait was not proved: {e}."))?;
                p.check(&b.records[at], asked.as_bytes(), level).map_err(|_| "The proof does not check.")?;
                Ok((Value::Null, p.proof.to_wire_bytes()))
            }
            Call::CheckTrait { number, which, least, most, asked, level } => {
                let (b, at) = self.at(number)?;
                let proof = SlabCircuitProof::from_wire_bytes(blob).map_err(|_| "Not a proof.")?;
                TraitProof { which, least, most, proof }.check(&b.records[at], asked.as_bytes(), collection::level(level)?).map_err(|_| "The proof does not show that.")?;
                Ok((Value::Null, vec![]))
            }
        }
    }
}

#[cfg(target_arch = "wasm32")]
mod exports {
    use std::cell::RefCell;

    use super::Desk;

    thread_local!(static DESK: RefCell<Desk> = RefCell::default());

    fn take(p: *mut u8, n: usize) -> Box<[u8]> {
        // SAFETY: `p` is of `ssq_alloc(n)` and is given once; the caller is this module's loader.
        unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(p, n)) }
    }

    fn give(b: Vec<u8>) -> u64 {
        let b = b.into_boxed_slice();
        let n = b.len() as u64;
        (Box::into_raw(b).cast::<u8>() as u64) << 32 | n
    }

    /// Room for `n` bytes, which the call that takes them gives back.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_alloc(n: usize) -> *mut u8 {
        Box::into_raw(vec![0u8; n].into_boxed_slice()).cast()
    }

    #[unsafe(no_mangle)]
    extern "C" fn ssq_free(p: *mut u8, n: usize) {
        let mut buf = take(p, n);
        zeroize::Zeroize::zeroize(&mut buf);
    }

    /// Prove the job at `p`, which is wiped: a byte, zero for a move, and then the framed
    /// `SSQMVW01` `(given, word_proof)` payload or why there is none.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_prove(p: *mut u8, n: usize) -> u64 {
        let mut job = take(p, n);
        let answer: Result<Vec<u8>, String> = super::device::public_on_gpu(|| {
            let (given, word_proof) = super::prove_with_words(&job)?;
            Ok(super::encode_bound_handover(&given, &word_proof))
        });
        super::device::set_gpu_active(false);
        zeroize::Zeroize::zeroize(&mut job);
        give(match answer {
            Ok(b) => [&[0][..], &b].concat(),
            Err(e) => [&[1][..], e.as_bytes()].concat(),
        })
    }

    /// The answer to a request, which is wiped, and its blob: the length of the JSON in four bytes, the JSON, and the answer's blob.
    #[unsafe(no_mangle)]
    extern "C" fn ssq_call(p: *mut u8, n: usize, blob: *mut u8, blob_n: usize) -> u64 {
        let (mut request, blob) = (take(p, n), take(blob, blob_n));
        let r = DESK.with_borrow_mut(|d| d.call(&request, &blob));
        zeroize::Zeroize::zeroize(&mut request);
        let (v, b) = match r {
            Ok((v, b)) => (serde_json::json!({ "ok": v }), b),
            Err(e) => (serde_json::json!({ "error": e }), vec![]),
        };
        let v = v.to_string().into_bytes();
        give([&(v.len() as u32).to_le_bytes()[..], &v, &b].concat())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use collection::bytes4;
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;

    fn ask(d: &mut Desk, v: Value, blob: &[u8]) -> Answer {
        d.call(v.to_string().as_bytes(), blob).unwrap()
    }

    /// The key of each drawing program serves every palette and every detail: no run of it goes another way than the one the key was made from. And the proof says
    /// which program it was.
    #[test]
    fn one_key_for_every_secret_of_a_program() {
        let (mut d, at) = (Desk::default(), json!({ "instance": hex::encode([5; 32]), "level": 0 }));
        let to = Wallet::from_seed(&[4; 32], &pool5_pk_prf(&[3; 32]));
        let to = hex::encode(to.address(&to.index(&[1; 8])).0);
        for (kind, detail) in (0..3).flat_map(|k| (0..16).map(move |d| (k, d))) {
            let (seed, palette) = (17 * kind + 5 * detail + 1, (5 * detail + kind) % 16);
            let secret = json!({ "seed": hex::encode([seed as u8; 32]), "palette": palette, "detail": detail });
            let now = std::time::Instant::now();
            let mint = ask(&mut d, json!({ "mint": { "kind": kind, "secret": secret, "shown": true, "to": to, "at": at, "random": hex::encode([1; 32]), "gpu": false } }), &[]).1;
            if detail == 15 {
                println!("{}: {} bytes, {:?}", PROGRAMS[kind].0, mint.len(), now.elapsed());
            }
            ask(&mut d, json!({ "check": { "at": at } }), &mint);
            // the kind is the first byte after the tag
            let mut other = mint.clone();
            other[1] = (kind as u8 + 1) % 3;
            assert!(d.call(json!({ "check": { "at": at } }).to_string().as_bytes(), &other).is_err());
        }
    }

    /// An artist mints an encrypted piece for a collector; the collector's page draws it, proves a trait of it, and checks where it is from.
    #[test]
    fn a_page_mints_shows_and_proves() {
        let (mut d, at) = (Desk::default(), json!({ "instance": hex::encode([5; 32]), "level": 0 }));
        let programs = ask(&mut d, json!("programs"), &[]).0;
        for k in 0..3 {
            assert_eq!(programs[k]["key"], hex::encode(studio().pieces[k]));
        }
        assert_eq!(programs[3]["key"], hex::encode(studio().moving));
        let secret = json!({ "seed": hex::encode([9; 32]), "palette": 5, "detail": 9 });
        let (traits, picture) = ask(&mut d, json!({ "draw": { "kind": 0, "secret": secret } }), &[]);
        assert_eq!(picture.len(), 4 * 128 * 128);
        let sk = [3; 32];
        let (pk, view) = (pool5_pk_prf(&sk), [4; 32]);
        let wallet = Wallet::from_seed(&view, &pk);
        let to = wallet.address(&wallet.index(&[1; 8]));
        let (told, mint) = ask(&mut d, json!({ "mint": { "kind": 0, "secret": secret, "shown": false, "to": hex::encode(to.0), "at": at, "random": hex::encode([1; 32]), "gpu": false } }), &[]);
        ask(&mut d, json!({ "check": { "at": at } }), &mint);
        // The page asks for the seed in hex and the module gives none of it back.
        assert!(!mint.windows(32).any(|w| w == [9; 32]) && !told.to_string().contains(&hex::encode([9; 32])));

        let (account, names, doors) = (kept::studio(&[5; 32]), [6; 32], [8; 32]);
        let mut book = Book::new(studio());
        let leg = book.place(Given::from_bytes(&mint).unwrap()).unwrap();
        book.take(&account, &[0; 50], &leg, collection::level(0).unwrap()).unwrap();
        let state = |b: &Book| hex::encode(kept::state(&names, &b.state().commitment(), &doors));
        let show = |b: &Book| json!({ "studio": { "names": hex::encode(names), "doors": hex::encode(doors), "account": hex::encode(kept::ACCOUNT), "state": state(b) } });
        assert!(d.call(json!({ "studio": { "names": hex::encode(names), "doors": hex::encode(doors), "account": hex::encode([7; 32]), "state": state(&book) } }).to_string().as_bytes(), &book.to_bytes()).is_err());
        assert!(d.call(show(&Book::new(studio())).to_string().as_bytes(), &book.to_bytes()).is_err());
        let all = ask(&mut d, show(&book), &book.to_bytes()).0;
        assert_eq!((all.as_array().unwrap().len(), &all[0]["process"]), (1, &told["process"]));
        assert_eq!(traits["process"], told["process"]);

        let held = book.envelopes[0].open(&wallet, &pk, &book.records[0]).unwrap();
        assert!(d.call(json!({ "picture": { "number": 0, "contentKey": null } }).to_string().as_bytes(), &[]).is_err());
        assert_eq!(ask(&mut d, json!({ "picture": { "number": 0, "contentKey": hex::encode(bytes4(&held.content_key)) } }), &[]).1, picture);
        assert_eq!(held.trait_word.to_string(), traits["traits"]);
        ask(&mut d, json!({ "provenance": { "number": 0, "at": at } }), &mint);

        let live = (held.trait_word >> 8) as u8;
        let salt = hex::encode(bytes4(&held.trait_salt));
        let proof = ask(&mut d, json!({ "trait": { "number": 0, "traitWord": held.trait_word.to_string(), "traitSalt": salt, "which": 1, "least": live, "most": 255, "asked": "a gallery", "level": 0, "random": hex::encode([2; 32]), "gpu": false } }), &[]).1;
        let check = |least: u8, asked: &str| json!({ "checkTrait": { "number": 0, "which": 1, "least": least, "most": 255, "asked": asked, "level": 0 } });
        ask(&mut d, check(live, "a gallery"), &proof);
        for v in [check(live + 1, "a gallery"), check(live, "another gallery")] {
            assert!(d.call(v.to_string().as_bytes(), &proof).is_err());
        }

        // One trait exactly, and no other value of it.
        let exact = |palette: u8| json!({ "trait": { "number": 0, "traitWord": held.trait_word.to_string(), "traitSalt": salt, "which": 3, "least": palette, "most": palette, "asked": "you", "level": 0, "random": hex::encode([2; 32]), "gpu": false } });
        assert!(d.call(exact(4).to_string().as_bytes(), &[]).is_err());
        let proof = ask(&mut d, exact(5), &[]).1;
        ask(&mut d, json!({ "checkTrait": { "number": 0, "which": 3, "least": 5, "most": 5, "asked": "you", "level": 0 } }), &proof);

        // The wallet's job moves it, and then it is somebody else's.
        let friend = Wallet::from_seed(&[8; 32], &pool5_pk_prf(&[7; 32]));
        let job = MoveJob { account, number: 0, before: book.records[0], held, sk, to: friend.address(&friend.index(&[2; 8])), level: 0, m: [1; 32], seed: [2; 32] };
        let job_bytes = job.to_bytes();
        // Bare unframed DRGAJOB1 without side-loaded pinned move word circuit is refused.
        assert!(prove_with_words(&job_bytes).is_err());
        let move_dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_move"));
        let move_slbc = std::fs::read(move_dir.join("guest.words.slbc")).unwrap();
        let move_slrn = std::fs::read(move_dir.join("guest.words.slrn")).unwrap();
        let mut move_blob = Vec::with_capacity(8 + move_slbc.len() + move_slrn.len());
        move_blob.extend_from_slice(&(move_slbc.len() as u32).to_le_bytes());
        move_blob.extend_from_slice(&move_slbc);
        move_blob.extend_from_slice(&(move_slrn.len() as u32).to_le_bytes());
        move_blob.extend_from_slice(&move_slrn);
        let frame_move = |blob: &[u8]| {
            let mut framed = Vec::with_capacity(12 + job_bytes.len() + blob.len());
            framed.extend_from_slice(BOUND_MOVE_JOB_MAGIC);
            framed.extend_from_slice(&(job_bytes.len() as u32).to_le_bytes());
            framed.extend_from_slice(&job_bytes);
            framed.extend_from_slice(blob);
            framed
        };
        let mut tampered_move_blob = move_blob.clone();
        *tampered_move_blob.last_mut().unwrap() ^= 1;
        assert!(prove_with_words(&frame_move(&tampered_move_blob)).is_err());
        let (moved, word_proof_bytes) = prove_with_words(&frame_move(&move_blob)).unwrap();
        let framed = encode_bound_handover(&moved, &word_proof_bytes);
        assert_eq!(&framed[..8], HANDOVER_WORDS_MAGIC);
        assert_eq!(u32::from_le_bytes(framed[8..12].try_into().unwrap()) as usize, moved.len());
        assert_eq!(&framed[12..12 + moved.len()], &moved[..]);
        assert_eq!(&framed[12 + moved.len()..], &word_proof_bytes[..]);
        let parsed_wp = collection::word_guest::Proof::decode(&word_proof_bytes).unwrap();
        let Given::On(ref h_moved) = Given::from_bytes(&moved).unwrap() else { panic!("expected handover") };
        let after_rec = collection::Record { holder: h_moved.holder, moves: h_moved.before.moves + 1, ..h_moved.before };
        let ctx = bushel_host::digest50(
            b"solana-squared.collection.move/v1",
            &[&studio().digest(), &account, &[0; 50], &0u64.to_le_bytes(), &h_moved.before.leaf(), &after_rec.leaf(), &h_moved.envelope.digest()],
        );
        let mg = move_guest(&move_blob).unwrap();
        mg.verify(&h_moved.before.holder, &ctx, &parsed_wp).unwrap();
        let mut bad_holder = h_moved.before.holder;
        bad_holder[0] ^= 1;
        assert!(mg.verify(&bad_holder, &ctx, &parsed_wp).is_err());
        let mut bad_ctx = ctx;
        bad_ctx[49] ^= 1;
        assert!(mg.verify(&h_moved.before.holder, &bad_ctx, &parsed_wp).is_err());

        let leg = book.place(Given::from_bytes(&moved).unwrap()).unwrap();
        book.take(&account, &[0; 50], &leg, collection::level(0).unwrap()).unwrap();
        assert!(book.envelopes[0].open(&friend, &pool5_pk_prf(&[7; 32]), &book.records[0]).is_some());
        ask(&mut d, show(&book), &book.to_bytes());
        ask(&mut d, json!({ "provenance": { "number": 0, "at": at } }), &mint);
    }

    #[test]
    fn bound_frame_verifies_studio_and_rejects_any_tampering() {
        let mut d = Desk::default();
        let book = Book::new(studio());
        let studio_short = short_digest50(&book.state().commitment());
        let dir = [11u64, 22, 33, 44];
        let doors = [55u64, 66, 77, 88];
        let config = [99u64, 100, 101, 102];
        let frame_commit = ts12_chain(&[dir, studio_short, doors, config]);
        let req = |dir_w: [u64; 4], st_w: [u64; 4], dr_w: [u64; 4], cfg_w: [u64; 4], acct: [u8; 32], state_w: [u64; 4]| {
            json!({
                "studio": {
                    "names": hex::encode([0u8; 32]),
                    "doors": hex::encode([0u8; 32]),
                    "account": hex::encode(acct),
                    "state": hex::encode(bytes4(&state_w)),
                    "boundFrame": {
                        "directory": hex::encode(bytes4(&dir_w)),
                        "studio": hex::encode(bytes4(&st_w)),
                        "doors": hex::encode(bytes4(&dr_w)),
                        "config": hex::encode(bytes4(&cfg_w)),
                        "meta": hex::encode([7u8; 32]),
                        "graceSlots": "0",
                    }
                }
            })
        };
        let all = ask(&mut d, req(dir, studio_short, doors, config, kept::ACCOUNT, frame_commit), &book.to_bytes()).0;
        assert_eq!(all.as_array().unwrap().len(), 0);
        // Any 1-bit tamper in directory, studio, doors, config, account, or state must be rejected.
        for bad in [
            req([dir[0] ^ 1, dir[1], dir[2], dir[3]], studio_short, doors, config, kept::ACCOUNT, frame_commit),
            req(dir, [studio_short[0] ^ 1, studio_short[1], studio_short[2], studio_short[3]], doors, config, kept::ACCOUNT, frame_commit),
            req(dir, studio_short, [doors[0] ^ 1, doors[1], doors[2], doors[3]], config, kept::ACCOUNT, frame_commit),
            req(dir, studio_short, doors, [config[0] ^ 1, config[1], config[2], config[3]], kept::ACCOUNT, frame_commit),
            req(dir, studio_short, doors, config, [0x42; 32], frame_commit),
            req(dir, studio_short, doors, config, kept::ACCOUNT, [frame_commit[0] ^ 1, frame_commit[1], frame_commit[2], frame_commit[3]]),
        ] {
            assert!(d.call(bad.to_string().as_bytes(), &book.to_bytes()).is_err(), "tampered boundFrame accepted: {bad}");
        }
    }

    #[test]
    fn bound_mint_authenticates_pinned_word_guest_and_refuses_tampering() {
        let framed = |name: &str| {
            let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art"))
                .join(format!("gen_art_{name}"));
            let slbc = std::fs::read(dir.join("guest.words.slbc")).unwrap();
            let slrn = std::fs::read(dir.join("guest.words.slrn")).unwrap();
            let mut out = Vec::with_capacity(8 + slbc.len() + slrn.len());
            out.extend_from_slice(&(slbc.len() as u32).to_le_bytes());
            out.extend_from_slice(&slbc);
            out.extend_from_slice(&(slrn.len() as u32).to_le_bytes());
            out.extend_from_slice(&slrn);
            out
        };
        let bloom_blob = framed("bloom");
        let agate_blob = framed("agate");
        assert!(mint_guest(1, &bloom_blob).is_ok());
        // Wrong drawing program blob is refused.
        assert!(mint_guest(1, &agate_blob).is_err());
        // Single flipped byte is refused.
        let mut flipped = bloom_blob.clone();
        *flipped.last_mut().unwrap() ^= 1;
        assert!(mint_guest(1, &flipped).is_err());
        // Empty / truncated blobs are refused cleanly without panicking.
        assert!(mint_guest(1, &[]).is_err());
        assert!(mint_guest(1, &[0, 0, 0]).is_err());

        // End-to-end bound mint produces SSQMVW01 (Given::New + verified WordGuest proof).
        let (mut d, at) = (Desk::default(), json!({ "instance": hex::encode([9; 32]), "level": 0 }));
        let to = Wallet::from_seed(&[14; 32], &pool5_pk_prf(&[13; 32]));
        let to_hex = hex::encode(to.address(&to.index(&[1; 8])).0);
        let secret = json!({ "seed": hex::encode([0x5a; 32]), "palette": 3, "detail": 7 });
        let req = json!({ "mint": { "kind": 1, "secret": secret, "shown": false, "to": to_hex, "at": at, "random": hex::encode([0x33; 32]), "gpu": false, "bound": true } });
        let (_, evidence) = ask(&mut d, req.clone(), &bloom_blob);
        assert!(evidence.len() > 12 && &evidence[..8] == HANDOVER_WORDS_MAGIC);
        let given_len = u32::from_le_bytes(evidence[8..12].try_into().unwrap()) as usize;
        let given_bytes = &evidence[12..12 + given_len];
        let word_bytes = &evidence[12 + given_len..];
        let Given::New(made) = Given::from_bytes(given_bytes).unwrap() else { panic!("expected Given::New") };
        let wp = collection::word_guest::Proof::decode(word_bytes).expect("valid word proof");
        let guest = mint_guest(1, &bloom_blob).unwrap();
        let account = kept::studio(&[9; 32]);
        let ctx = guest.mint_statement(&studio(), &account, &made).unwrap();
        guest.verify(&made.written[..], &ctx, &wp).expect("bound mint word proof verifies");
        // Fresh-worker CheckMint verifies BOTH Given::New and the pinned WordGuest proof.
        let mut fresh = Desk::default();
        let check_req = json!({ "checkMint": { "at": at, "kind": 1, "programBytes": bloom_blob.len() } });
        let combined = [&bloom_blob[..], &evidence[..]].concat();
        ask(&mut fresh, check_req.clone(), &combined);
        // Flipping 1 byte inside the word proof fails CheckMint.
        let mut damaged_word = combined.clone();
        *damaged_word.last_mut().unwrap() ^= 1;
        assert!(fresh.call(check_req.to_string().as_bytes(), &damaged_word).is_err());
        // Flipping 1 byte inside the drawing program fails CheckMint.
        let mut damaged_prog = combined.clone();
        damaged_prog[bloom_blob.len() - 1] ^= 1;
        assert!(fresh.call(check_req.to_string().as_bytes(), &damaged_prog).is_err());
        // Wrong account instance fails CheckMint.
        let wrong_at = json!({ "checkMint": { "at": { "instance": hex::encode([8; 32]), "level": 0 }, "kind": 1, "programBytes": bloom_blob.len() } });
        assert!(fresh.call(wrong_at.to_string().as_bytes(), &combined).is_err());
        // A bad public pin fails before secret decoding, even with an invalid seed.
        let mut invalid = req.clone();
        invalid["mint"]["secret"]["seed"] = json!("invalid");
        let bad_pin = "The Studio word circuit does not match this wallet.";
        for blob in [&flipped, &agate_blob] {
            assert_eq!(d.call(invalid.to_string().as_bytes(), blob).unwrap_err(), bad_pin);
            assert_eq!(d.call(req.to_string().as_bytes(), blob).unwrap_err(), bad_pin);
        }
        assert!(d.call(invalid.to_string().as_bytes(), &bloom_blob).unwrap_err().contains("the seed"));
    }

    #[test]
    fn node_records_ignore_unknown_fields_while_commands_stay_strict() {
        let mut d = Desk::default();
        let (names, doors) = ([6; 32], [8; 32]);
        let book = Book::new(studio());
        let state = hex::encode(kept::state(&names, &book.state().commitment(), &doors));
        let base_studio = json!({
            "names": hex::encode(names),
            "doors": hex::encode(doors),
            "account": hex::encode(kept::ACCOUNT),
            "state": state,
        });
        let expected = ask(&mut d, json!({ "studio": base_studio }), &book.to_bytes()).0;

        // Extra future node fields on `studio` (e.g. `proofMode`, nested metadata) are ignored.
        let mut extended = base_studio.clone();
        extended["proofMode"] = json!("l1_proof");
        extended["l1Proved"] = json!(true);
        extended["futureMeta"] = json!({ "rate": -0.25, "tags": ["v2"] });
        assert_eq!(ask(&mut d, json!({ "studio": extended }), &book.to_bytes()).0, expected);

        // Missing or wrong-typed required fields on `studio` still fail.
        for missing in ["names", "doors", "account", "state"] {
            let mut bad = base_studio.clone();
            bad.as_object_mut().unwrap().remove(missing);
            assert!(d.call(json!({ "studio": bad }).to_string().as_bytes(), &book.to_bytes()).is_err(), "missing {missing}");
        }
        let mut bad_type = base_studio.clone();
        bad_type["state"] = json!(42);
        assert!(d.call(json!({ "studio": bad_type }).to_string().as_bytes(), &book.to_bytes()).is_err());

        // `at` tolerates extra node-derived metadata while still requiring `instance` and `level`.
        // Note: an empty blob fails at piece decoding ("Not a piece."), NOT JSON parsing ("Not a request:").
        let at_extra = json!({ "instance": hex::encode([5; 32]), "level": 0, "proofMode": "l1_proof", "profile": "everyday80" });
        let err = d.call(json!({ "check": { "at": at_extra } }).to_string().as_bytes(), &[]).unwrap_err();
        assert_eq!(err, "Not a piece.");
        for bad_at in [json!({ "instance": hex::encode([5; 32]) }), json!({ "level": 0 }), json!({ "instance": 7, "level": 0 })] {
            let err = d.call(json!({ "check": { "at": bad_at } }).to_string().as_bytes(), &[]).unwrap_err();
            assert!(err.starts_with("Not a request:"), "expected request parse error, got {err}");
        }

        // Page-to-worker command envelopes and `Drawn` remain strict.
        let secret = json!({ "seed": hex::encode([9; 32]), "palette": 5, "detail": 9 });
        let mut extra_secret = secret.clone();
        extra_secret["extra"] = json!(true);
        for bad_cmd in [
            json!({ "draw": { "kind": 0, "secret": extra_secret } }),
            json!({ "draw": { "kind": 0, "secret": secret, "extra": 1 } }),
            json!({ "elf": { "which": 0, "extra": 1 } }),
            json!({ "picture": { "number": 0, "contentKey": null, "extra": 1 } }),
            json!({ "check": { "at": at_extra, "extra": 1 } }),
            json!({ "provenance": { "number": 0, "at": at_extra, "extra": 1 } }),
            json!({ "checkTrait": { "number": 0, "which": 0, "least": 0, "most": 1, "asked": "x", "level": 0, "extra": 1 } }),
            json!({ "unknownCommand": {} }),
        ] {
            let err = d.call(bad_cmd.to_string().as_bytes(), &[]).unwrap_err();
            assert!(err.starts_with("Not a request:"), "command {bad_cmd} should fail parse, got {err}");
        }
    }
}
