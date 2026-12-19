//! A WETH9 `transfer` proved from the logic lifted out of its deployed bytecode.
//!
//! The circuit is `Dreggference.Evm.Weth9.transferCircuit`, emitted by `lake exe emit-evm-weth9`
//! (`dreggference/lean/Dreggference/Evm/Weth9Emit.lean`) as `artifacts/evm/weth9_transfer.wprg`,
//! together with the 52 public words of one transfer recorded on a local anvil node
//! (`dreggference/fixtures/evm/weth9-transfer-anvil.json`). `Weth9Prove.transfer_proved` states
//! what an accepted proof means: for the deployed WETH9 bytes on `transfer` call data whose call
//! value, caller and call data words are public words 0-3, and whose token storage holds words 6
//! and 7 at keys 4 and 5, Jaune's run either halts exceptionally or returns 1 and leaves storage
//! with word 9 at key 8 and word 11 at key 10. The emitter checked those keys and words against
//! the fixture's pre-state and post-state storage proofs with `Finality.Trie.lookup`.
//!
//! This test proves the circuit with the hiding word-bundle prover, verifies the proof, checks
//! that a statement with a different written balance is refused, and prints proof bytes, prover
//! and verifier time and peak RSS beside the opcode trace of the same transaction.
//!
//! The transfer's two storage writes are proved as well, as state access: each is
//! `Dreggference.Evm.TrieCircuit.updateCircuit` of `Weth9Trie.updA` / `updB`
//! (`artifacts/evm/weth9_storage_{a,b}.*`), which hashes the opened Merkle-Patricia nodes before
//! and after the write. `TrieCircuit.update_root` states what an accepted proof means: for every
//! storage trie in Ethereum's shape whose root is public digest 0, either Keccak-256 has a
//! collision, or the trie holds public value 2 at the slot's key and public digest 1 is the
//! storage root after writing public value 3 there.
//!
//! `weth9_transfer_as_one_statement` proves the transfer as one circuit
//! (`Dreggference.Evm.Weth9Tx.fixTx`: execution, both storage writes and the token's account
//! update over one witness), whose public words are the state root before and after and the call
//! words; `Weth9Tx.fixTx_root` states what its accepted proof means. It and
//! `weth9_transfer_state_access_with_keccak_calls` load the `SLCL` form, in which each Keccak
//! permutation is a call of the Keccak coprocessor, and compute the witness by running the
//! emitted definitions (`.run`).

use std::time::Instant;

use panzk_zkvm::bundle::{
    prove_word_bundle_zk, verify_word_bundle_zk, BinZkProfile, WordBundle, WordBundleSpec,
    WordBundleStatement,
};

const WPRG: &[u8] = include_bytes!("../artifacts/evm/weth9_transfer.wprg");
const PUB: &[u8] = include_bytes!("../artifacts/evm/weth9_transfer.pub");
const FIXTURE: &str = include_str!("../../../fixtures/evm/weth9-transfer-anvil.json");

fn pub_words() -> Vec<u64> {
    PUB.chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

/// Public 256-bit word `i` as 32 big-endian bytes.
fn word_be(words: &[u64], i: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    for limb in 0..4 {
        out[32 - 8 * (limb + 1)..32 - 8 * limb].copy_from_slice(&words[4 * i + limb].to_be_bytes());
    }
    out
}

/// A JSON-RPC quantity or 32-byte word as 32 big-endian bytes; quantities such as `0x0` have an
/// odd number of digits.
fn hex32(s: &str) -> [u8; 32] {
    let digits = s.trim_start_matches("0x");
    let even = if digits.len() % 2 == 1 { format!("0{digits}") } else { digits.to_string() };
    let raw = hex::decode(even).expect("hex");
    let mut out = [0u8; 32];
    out[32 - raw.len()..].copy_from_slice(&raw);
    out
}

fn bundle() -> WordBundle {
    let spec = WordBundleSpec {
        name: "weth9_transfer".into(),
        pub_input_words: (0..52).collect(),
        sec_input_words: vec![],
        pub_output_words: vec![],
        muls: vec![],
    };
    WordBundle::from_wprg_bytes(spec, WPRG).expect("Lean-emitted WPRG loads")
}

#[test]
fn weth9_transfer_public_words_are_the_recorded_transfer() {
    let words = pub_words();
    assert_eq!(words.len(), 52);
    let fx: serde_json::Value = serde_json::from_str(FIXTURE).expect("fixture json");
    // Words 0-3: call value, caller, amount, recipient word.
    assert_eq!(word_be(&words, 0), hex32(fx["tx"]["value"].as_str().unwrap()));
    assert_eq!(word_be(&words, 1), hex32(fx["tx"]["from"].as_str().unwrap()));
    let input = hex::decode(fx["tx"]["input"].as_str().unwrap().trim_start_matches("0x")).unwrap();
    assert_eq!(&input[..4], &[0xa9, 0x05, 0x9c, 0xbb]);
    assert_eq!(word_be(&words, 2)[..], input[36..68]);
    assert_eq!(word_be(&words, 3)[..], input[4..36]);
    // Words 4-7: the two keys read and their values in the pre-state; 8-11: the writes.
    let pre = fx["pre"]["storageProof"].as_array().unwrap();
    let post = fx["post"]["storageProof"].as_array().unwrap();
    for (j, (p, q)) in pre.iter().zip(post).enumerate() {
        let key = hex32(p["key"].as_str().unwrap());
        assert_eq!(word_be(&words, 4 + j), key);
        assert_eq!(word_be(&words, 6 + j), hex32(p["value"].as_str().unwrap()));
        assert_eq!(word_be(&words, 8 + 2 * j), key);
        assert_eq!(word_be(&words, 9 + 2 * j), hex32(q["value"].as_str().unwrap()));
    }
    assert_eq!(word_be(&words, 12), {
        let mut one = [0u8; 32];
        one[31] = 1;
        one
    });
}

#[test]
fn weth9_transfer_proves_and_verifies() {
    let rss_before = dreggference_node::dsketch::peak_rss_bytes();
    let bundle = bundle();
    let words = pub_words();

    let t = Instant::now();
    let (wit, outputs) = bundle.evaluate(&words, &[]).expect("the recorded transfer satisfies the circuit");
    let witness_time = t.elapsed();
    let stmt = WordBundleStatement { pub_inputs: words.clone(), pub_outputs: outputs };

    let t = Instant::now();
    let proof = prove_word_bundle_zk(&bundle, &stmt, &wit, BinZkProfile::Everyday80, [0x57; 32])
        .expect("prove");
    let prove_time = t.elapsed();

    let t = Instant::now();
    verify_word_bundle_zk(&bundle, &stmt, BinZkProfile::Everyday80, &proof).expect("verify");
    let verify_time = t.elapsed();
    let rss = dreggference_node::dsketch::peak_rss_bytes();

    // A statement with a different balance written to the recipient is refused, by the
    // verifier for this proof and by the circuit for any witness.
    let mut other = words.clone();
    other[4 * 11] ^= 1;
    let other_stmt = WordBundleStatement { pub_inputs: other.clone(), pub_outputs: vec![] };
    assert!(verify_word_bundle_zk(&bundle, &other_stmt, BinZkProfile::Everyday80, &proof).is_err());
    assert!(bundle.evaluate(&other, &[]).is_err());

    let fx: serde_json::Value = serde_json::from_str(FIXTURE).expect("fixture json");
    let (bytes, parts) = proof.byte_len();
    eprintln!(
        "EVM_WETH9_TRANSFER | circuit {} words {} rows {} public words | proof {} B (opening {}, word {}, wiring {}) | witness {:.1} ms | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB (before {:.0} MiB)",
        bundle.system.word_count,
        bundle.system.num_rows(),
        words.len(),
        bytes,
        parts[0],
        parts[1],
        parts[3],
        witness_time.as_secs_f64() * 1e3,
        prove_time.as_secs_f64() * 1e3,
        verify_time.as_secs_f64() * 1e3,
        rss as f64 / 1048576.0,
        rss_before as f64 / 1048576.0,
    );
    eprintln!(
        "EVM_WETH9_TRANSFER_TRACE | same transaction executed: {} opcodes, {} KECCAK256, {} gas | pre storage root {} | post storage root {}",
        fx["trace"]["opcodes"],
        fx["trace"]["keccak256"],
        fx["trace"]["gas"],
        fx["pre"]["storageHash"].as_str().unwrap(),
        fx["post"]["storageHash"].as_str().unwrap(),
    );
}

/// The 32 bytes of a digest published as four little-endian words from word `4 i`.
fn digest_bytes(words: &[u64], i: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    for k in 0..4 {
        out[8 * k..8 * k + 8].copy_from_slice(&words[4 * i + k].to_le_bytes());
    }
    out
}

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

#[test]
fn weth9_transfer_storage_writes_prove_and_verify() {
    let parts: [(&str, &[u8], &[u8], &[u8]); 2] = [
        (
            "a",
            include_bytes!("../artifacts/evm/weth9_storage_a.wprg"),
            include_bytes!("../artifacts/evm/weth9_storage_a.pub"),
            include_bytes!("../artifacts/evm/weth9_storage_a.sec"),
        ),
        (
            "b",
            include_bytes!("../artifacts/evm/weth9_storage_b.wprg"),
            include_bytes!("../artifacts/evm/weth9_storage_b.pub"),
            include_bytes!("../artifacts/evm/weth9_storage_b.sec"),
        ),
    ];
    let fx: serde_json::Value = serde_json::from_str(FIXTURE).expect("fixture json");
    let pre = fx["pre"]["storageProof"].as_array().unwrap();
    let post = fx["post"]["storageProof"].as_array().unwrap();
    let pre_root = hex32(fx["pre"]["storageHash"].as_str().unwrap());
    let post_root = hex32(fx["post"]["storageHash"].as_str().unwrap());

    let pubs: Vec<Vec<u64>> = parts.iter().map(|p| le_words(p.2)).collect();
    // The writes chain: the sender's write starts from the pre-state storage root, the
    // recipient's starts where it ended and ends at the post-state storage root.
    assert_eq!(digest_bytes(&pubs[0], 0), pre_root);
    assert_eq!(digest_bytes(&pubs[0], 1), digest_bytes(&pubs[1], 0));
    assert_eq!(digest_bytes(&pubs[1], 1), post_root);
    for j in 0..2 {
        assert_eq!(word_be(&pubs[j], 2), hex32(pre[j]["value"].as_str().unwrap()));
        assert_eq!(word_be(&pubs[j], 3), hex32(post[j]["value"].as_str().unwrap()));
    }

    let mut total_bytes = 0usize;
    let mut total_prove = 0f64;
    let mut total_verify = 0f64;
    for ((name, wprg, _, sec), words) in parts.iter().zip(&pubs) {
        let (bytes, prove_ms, verify_ms) =
            prove_update(&format!("storage_{name}"), wprg, words, &le_words(sec));
        total_bytes += bytes;
        total_prove += prove_ms;
        total_verify += verify_ms;
    }
    eprintln!(
        "EVM_WETH9_STORAGE_WRITES | both writes, depth-1 storage trie | proofs {} B | prove {:.1} ms | verify {:.1} ms | pre {} -> post {}",
        total_bytes,
        total_prove,
        total_verify,
        fx["pre"]["storageHash"].as_str().unwrap(),
        fx["post"]["storageHash"].as_str().unwrap(),
    );
}

/// Prove and verify one update circuit (16 public words, then its private stub words), check
/// that another root after the write is refused, print its cost, and return proof bytes and
/// times.
fn prove_update(name: &str, wprg: &[u8], words: &[u64], sec: &[u64]) -> (usize, f64, f64) {
    let spec = WordBundleSpec {
        name: format!("weth9_{name}"),
        pub_input_words: (0..16).collect(),
        sec_input_words: (16..16 + sec.len()).collect(),
        pub_output_words: vec![],
        muls: vec![],
    };
    let bundle = WordBundle::from_wprg_bytes(spec, wprg).expect("Lean-emitted WPRG loads");
    let (wit, outputs) = bundle.evaluate(words, sec).expect("the write satisfies the circuit");
    let stmt = WordBundleStatement { pub_inputs: words.to_vec(), pub_outputs: outputs };

    let t = Instant::now();
    let proof = prove_word_bundle_zk(&bundle, &stmt, &wit, BinZkProfile::Everyday80, [0x58; 32])
        .expect("prove");
    let prove_time = t.elapsed();
    let t = Instant::now();
    verify_word_bundle_zk(&bundle, &stmt, BinZkProfile::Everyday80, &proof).expect("verify");
    let verify_time = t.elapsed();

    // Another post-state root is refused by the verifier for this proof and by the circuit for
    // any witness.
    let mut other = words.to_vec();
    other[4] ^= 1;
    let other_stmt = WordBundleStatement { pub_inputs: other.clone(), pub_outputs: vec![] };
    assert!(verify_word_bundle_zk(&bundle, &other_stmt, BinZkProfile::Everyday80, &proof).is_err());
    assert!(bundle.evaluate(&other, sec).is_err());

    let (bytes, _) = proof.byte_len();
    let rss = dreggference_node::dsketch::peak_rss_bytes();
    eprintln!(
        "EVM_WETH9_STATE_ACCESS {name} | circuit {} words {} rows | proof {} B | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB",
        bundle.system.word_count,
        bundle.system.num_rows(),
        bytes,
        prove_time.as_secs_f64() * 1e3,
        verify_time.as_secs_f64() * 1e3,
        rss as f64 / 1048576.0,
    );
    (bytes, prove_time.as_secs_f64() * 1e3, verify_time.as_secs_f64() * 1e3)
}

/// State access of one transfer at mainnet depth: the sender's storage write under six full
/// branches (`Weth9Trie.updDeep`, 50 Keccak-f permutations) and the token's account under seven
/// full branches of the state trie (`Weth9Trie.acctDeep`), its storage root moving from that
/// write's root before to its root after. A transfer writes two balances, so its state access
/// is two such writes and one account update; the sum is printed beside the execution circuit.
#[test]
fn weth9_transfer_state_access_at_mainnet_depth() {
    let words = le_words(include_bytes!("../artifacts/evm/weth9_storage_deep.pub"));
    let sec = le_words(include_bytes!("../artifacts/evm/weth9_storage_deep.sec"));
    let (sb, sp, sv) =
        prove_update("storage_deep", include_bytes!("../artifacts/evm/weth9_storage_deep.wprg"), &words, &sec);
    let acct = le_words(include_bytes!("../artifacts/evm/weth9_account_deep.pub"));
    let acct_sec = le_words(include_bytes!("../artifacts/evm/weth9_account_deep.sec"));
    // The account's storage root before and after is the write's root before and after.
    assert_eq!(acct[8..16], words[0..8]);
    let (ab, ap, av) =
        prove_update("account_deep", include_bytes!("../artifacts/evm/weth9_account_deep.wprg"), &acct, &acct_sec);
    eprintln!(
        "EVM_WETH9_STATE_ACCESS_MAINNET | one transfer = 2 storage writes + 1 account update | proofs {} B | prove {:.1} ms | verify {:.1} ms | compare EVM_WETH9_TRANSFER (execution)",
        2 * sb + ab,
        2.0 * sp + ap,
        2.0 * sv + av,
    );
}

/// One circuit proved from its `SLCL` form (`Dreggference.Evm.TrieCall.emitCalls`: the row
/// circuit with every Keccak-f slot a call of the Keccak coprocessor on its 25 input and 25 output
/// words, the 575 words between them no longer in the witness). The witness is computed by running
/// the emitted definitions (`.run`, Lean `Dsig.Compiler.SlabRun`) from the input words: the `npub`
/// public words, then the private inputs `sec`. Returns proof bytes and prove and verify times.
fn prove_calls(name: &str, slcl: &[u8], run: &[u8], words: &[u64], sec: &[u64], npub: usize) -> (usize, f64, f64) {
    use dsig_field::rng::XofRng;
    use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit};

    let circuit = LoadedSlabCircuit::from_slcl_bytes(slcl).expect("Lean-emitted SLCL loads");
    let pub_io = &words[..npub];
    assert_eq!(circuit.pub_io_len(), npub);
    let t = Instant::now();
    let witness = circuit.run(run, &[pub_io, sec].concat()).expect("the definitions run");
    let witness_time = t.elapsed();
    circuit.check_witness(pub_io, &witness).expect("the computed witness satisfies the circuit with calls");

    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, pub_io, &witness, b"weth9", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([0x59; 32]))
        .expect("prove");
    let prove_time = t.elapsed();
    let t = Instant::now();
    verify_slab_circuit(&circuit, pub_io, b"weth9", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).expect("verify");
    let verify_time = t.elapsed();

    // Another root after (public words 4-7) is refused by the verifier for this proof and by
    // the circuit for this witness.
    let mut other = pub_io.to_vec();
    other[4] ^= 1;
    assert!(verify_slab_circuit(&circuit, &other, b"weth9", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).is_err());
    assert!(circuit.check_witness(&other, &witness).is_err());
    // A changed Keccak output word is refused by the circuit: the calls constrain it.
    let mut wrong = witness.clone();
    wrong[circuit.call_output_words()[0]] ^= 1;
    assert!(circuit.check_witness(pub_io, &wrong).is_err());

    let bytes = proof.byte_len();
    let rss = dreggference_node::dsketch::peak_rss_bytes();
    eprintln!(
        "EVM_WETH9_CALLS {name} | {} words {} rows {} Keccak calls, SLCL {} B | witness {:.1} ms | proof {} B | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        circuit.call_instances(),
        slcl.len(),
        witness_time.as_secs_f64() * 1e3,
        bytes,
        prove_time.as_secs_f64() * 1e3,
        verify_time.as_secs_f64() * 1e3,
        rss as f64 / 1048576.0,
    );
    (bytes, prove_time.as_secs_f64() * 1e3, verify_time.as_secs_f64() * 1e3)
}

/// The mainnet-depth storage write and account update proved from their `SLCL` forms; compare
/// with the `EVM_WETH9_STATE_ACCESS storage_deep` and `account_deep` lines of
/// `weth9_transfer_state_access_at_mainnet_depth`, the same circuits as rows.
#[test]
fn weth9_transfer_state_access_with_keccak_calls() {
    let words = le_words(include_bytes!("../artifacts/evm/weth9_storage_deep.pub"));
    let sec = le_words(include_bytes!("../artifacts/evm/weth9_storage_deep.sec"));
    prove_calls(
        "storage_deep",
        include_bytes!("../artifacts/evm/weth9_storage_deep.slcl"),
        include_bytes!("../artifacts/evm/weth9_storage_deep.run"),
        &words,
        &sec,
        16,
    );
    let acct = le_words(include_bytes!("../artifacts/evm/weth9_account_deep.pub"));
    let acct_sec = le_words(include_bytes!("../artifacts/evm/weth9_account_deep.sec"));
    prove_calls(
        "account_deep",
        include_bytes!("../artifacts/evm/weth9_account_deep.slcl"),
        include_bytes!("../artifacts/evm/weth9_account_deep.run"),
        &acct,
        &acct_sec,
        16,
    );
}

fn input_bytes(fx: &serde_json::Value) -> Vec<u8> {
    hex::decode(fx["tx"]["input"].as_str().unwrap().trim_start_matches("0x")).expect("hex")
}

/// The recorded transfer as one statement (`Dreggference.Evm.Weth9Tx.fixTx`, `fixTx_root`): one
/// circuit holding the execution path, both storage writes on the recorded storage trie and the
/// token's account update, whose public words are the state root before and after, the four
/// call words and the gas the call starts with; the test also checks the receipt's gas against
/// the intrinsic gas and the 12,862 `tx_root` states the call uses. The test checks the call words against the recorded transaction, that the
/// storage roots the witness chains through start at the fixture's pre-state storage root and end
/// at its post-state storage root, and proves and verifies the circuit with its Keccak
/// permutations as calls.
#[test]
fn weth9_transfer_as_one_statement() {
    let words = le_words(include_bytes!("../artifacts/evm/weth9_tx.pub"));
    let sec = le_words(include_bytes!("../artifacts/evm/weth9_tx.sec"));
    assert_eq!(words.len(), 28);
    let fx: serde_json::Value = serde_json::from_str(FIXTURE).expect("fixture json");
    // Public words 8-23 are the call value, caller, amount and recipient words.
    let exec = pub_words();
    assert_eq!(words[8..24], exec[0..16]);
    assert_eq!(word_be(&words, 2), hex32(fx["tx"]["value"].as_str().unwrap()));
    assert_eq!(word_be(&words, 3), hex32(fx["tx"]["from"].as_str().unwrap()));
    // Private inputs: the execution's other 36 words, then the storage roots S0, S1, S2.
    assert_eq!(sec[0..36], exec[16..52]);
    assert_eq!(digest_bytes(&sec, 9), hex32(fx["pre"]["storageHash"].as_str().unwrap()));
    assert_eq!(digest_bytes(&sec, 11), hex32(fx["post"]["storageHash"].as_str().unwrap()));
    // Public words 24-27: the gas the call starts with, which the recorded transaction left it
    // (its limit 34,494 less 21,632 of intrinsic gas): exactly what `tx_root` says the call uses.
    assert_eq!(words[24..28], [12_862, 0, 0, 0]);
    let limit = u64::from_str_radix(fx["tx"]["gas"].as_str().unwrap().trim_start_matches("0x"), 16).unwrap();
    let used = u64::from_str_radix(fx["receipt"]["gasUsed"].as_str().unwrap().trim_start_matches("0x"), 16).unwrap();
    let call_data: u64 = input_bytes(&fx).iter().map(|&b| if b == 0 { 4 } else { 16 }).sum();
    assert_eq!(used, 21_000 + call_data + words[24]);
    assert_eq!(limit - (21_000 + call_data), words[24]);
    prove_calls(
        "transfer_as_one_statement",
        include_bytes!("../artifacts/evm/weth9_tx.slcl"),
        include_bytes!("../artifacts/evm/weth9_tx.run"),
        &words,
        &sec,
        28,
    );
}

/// The eight transfers of half an ether that `evm_weth9_cycle` folds one per step
/// (`weth9_tx_chain.in`), proved as one block statement
/// (`Dreggference.Evm.Weth9BlockCircuit.blockCircuit`; `block_chain` states that an accepted proof
/// is a chain of eight transfers from public digest 0 to public digest 1, each link
/// `Weth9Tx.TxRoot` for its call words): each distinct balance's storage path is opened once and
/// the account once, and the balances between transfers are witness words. Public words: the two
/// state roots, the two holders' addresses, each transfer's value, amount and gas. The test checks
/// those against the sequence, proves and verifies the block with its Keccak permutations as
/// calls, and its merged form (`weth9_block_merged`, the certified tier), then proves the same
/// eight transfers one by one under `weth9_tx` and prints all three; the
/// cycle receipt of the same eight is `evm_weth9_cycle`'s `EVM_WETH9_CYCLE fixture` lines.
#[test]
fn weth9_block_of_eight_transfers_as_one_statement() {
    use dsig_slab::slab_circuit::LoadedSlabCircuit;

    // Read at run time: `emit-evm-weth9` writes these next to the other artifacts.
    let artifact = |name: &str| {
        let path = format!("{}/artifacts/evm/{name}", env!("CARGO_MANIFEST_DIR"));
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run emit-evm-weth9)"))
    };
    let words = le_words(&artifact("weth9_block.pub"));
    let sec = le_words(&artifact("weth9_block.sec"));
    let chain = le_words(include_bytes!("../artifacts/evm/weth9_tx_chain.in"));
    let n = 8;
    assert_eq!(words.len(), 8 + 4 * 2 + 12 * n);
    let per = chain.len() / n;
    let tx = |k: usize| &chain[k * per..(k + 1) * per];
    // The state roots are the sequence's first and last; the call words are each transfer's
    // value, caller, amount and recipient (its public words 8-23) and its gas (24-27).
    assert_eq!(words[0..4], tx(0)[0..4]);
    assert_eq!(words[4..8], tx(n - 1)[4..8]);
    for k in 0..n {
        assert_eq!(words[8..12], tx(k)[12..16]);
        assert_eq!(words[12..16], tx(k)[20..24]);
        assert_eq!(words[16 + 12 * k..20 + 12 * k], tx(k)[8..12]);
        assert_eq!(words[20 + 12 * k..24 + 12 * k], tx(k)[16..20]);
        assert_eq!(words[24 + 12 * k..28 + 12 * k], tx(k)[24..28]);
    }
    let (block_bytes, block_prove, block_verify) = prove_calls(
        "block_of_8_transfers",
        &artifact("weth9_block.slcl"),
        &artifact("weth9_block.run"),
        &words,
        &sec,
        words.len(),
    );
    // The certified tier on the same instance: the block circuit with repeated computations held
    // once (`Dsig.Compiler.SlabMerge.mergeCircuit`), its certificate checked by the emitter.
    let (merged_bytes, merged_prove, merged_verify) = prove_calls(
        "block_of_8_transfers_merged",
        &artifact("weth9_block_merged.slcl"),
        &artifact("weth9_block_merged.run"),
        &words,
        &sec,
        words.len(),
    );

    let tx_slcl = include_bytes!("../artifacts/evm/weth9_tx.slcl");
    let tx_run = include_bytes!("../artifacts/evm/weth9_tx.run");
    let tx_npub = LoadedSlabCircuit::from_slcl_bytes(tx_slcl).expect("Lean-emitted SLCL loads").pub_io_len();
    let (mut one_bytes, mut one_prove, mut one_verify) = (0, 0.0, 0.0);
    for k in 0..n {
        let (b, p, v) = prove_calls(&format!("chain_transfer_{k}"), tx_slcl, tx_run, tx(k), &tx(k)[tx_npub..], tx_npub);
        one_bytes += b;
        one_prove += p;
        one_verify += v;
    }
    eprintln!(
        "EVM_WETH9_BLOCK {n} transfers | one block statement: proof {block_bytes} B, prove {block_prove:.1} ms, verify {block_verify:.1} ms | merged: proof {merged_bytes} B, prove {merged_prove:.1} ms, verify {merged_verify:.1} ms | one statement per transfer: proofs {one_bytes} B, prove {one_prove:.1} ms, verify {one_verify:.1} ms"
    );
}

/// The compiled Lean check of a call circuit (`dsig_slab::witness_proof::lean_check_slcl`, Lean
/// `Dsig.Verifier.SlbcCheckCSound.checkSlcl_iff`: the base circuit, then each Keccak call's 25
/// output words against `Keccak-f[1600]` of its 25 input words) on the mainnet-depth storage write
/// and account update in their `SLCL` forms: it accepts the computed witness and refuses another
/// root after and a changed Keccak output word; on one-word changes spread over the witness it
/// refuses exactly where Lean's locator names a failing constraint (or a public word differs).
/// Prints each check's time.
#[test]
fn weth9_keccak_calls_lean_check_and_locate() {
    use dsig_slab::slab_circuit::LoadedSlabCircuit;
    use dsig_slab::witness_proof::{lean_check_slcl, lean_locate};
    let cases: [(&str, &[u8], &[u8], &[u8], &[u8]); 2] = [
        (
            "storage_deep",
            include_bytes!("../artifacts/evm/weth9_storage_deep.slcl"),
            include_bytes!("../artifacts/evm/weth9_storage_deep.run"),
            include_bytes!("../artifacts/evm/weth9_storage_deep.pub"),
            include_bytes!("../artifacts/evm/weth9_storage_deep.sec"),
        ),
        (
            "account_deep",
            include_bytes!("../artifacts/evm/weth9_account_deep.slcl"),
            include_bytes!("../artifacts/evm/weth9_account_deep.run"),
            include_bytes!("../artifacts/evm/weth9_account_deep.pub"),
            include_bytes!("../artifacts/evm/weth9_account_deep.sec"),
        ),
    ];
    for (name, slcl, run, pubb, secb) in cases {
        let circuit = LoadedSlabCircuit::from_slcl_bytes(slcl).expect("Lean-emitted SLCL loads");
        let words = le_words(pubb);
        let pub_io = &words[..16];
        let witness = circuit.run(run, &[pub_io, &le_words(secb)].concat()).expect("the definitions run");
        let agree = |p: &[u64], w: &[u64]| {
            let t = Instant::now();
            let lean = lean_check_slcl(slcl, p, w);
            let dt = t.elapsed();
            let pub_ok = circuit.pub_io_words().iter().zip(p).all(|(&i, &x)| w[i] == x);
            let full = [w, &circuit.arx_registers(w)].concat();
            assert_eq!(lean, pub_ok && lean_locate(slcl, true, p, &full) == 0, "{name}");
            eprintln!("LEAN_CHECK_SLCL {name} | {} calls | {lean} in {:.3} ms", circuit.call_instances(), dt.as_secs_f64() * 1e3);
            lean
        };
        assert!(agree(pub_io, &witness));
        let mut other = pub_io.to_vec();
        other[4] ^= 1;
        assert!(!agree(&other, &witness));
        let mut wrong = witness.clone();
        wrong[circuit.call_output_words()[0]] ^= 1;
        assert!(!agree(pub_io, &wrong));
        let mut refused = 0;
        for i in (0..witness.len()).step_by(witness.len() / 40 + 1) {
            let mut w = witness.clone();
            w[i] ^= 1 << (i % 64);
            refused += usize::from(!agree(pub_io, &w));
        }
        assert!(refused > 0);
    }
}
