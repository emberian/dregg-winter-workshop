// SPDX-License-Identifier: AGPL-3.0-or-later
//! cargo run -p panzk-zkvm --example agent_rv64 -- ELF KEYDIR RV-CFG-WIT
//! Use the agent_budget guest and its own rv-cfg-key directory.
use panzk_zkvm::solana_squared::agent::{Agent, Beacon, BeaconTree, Opening, AssetCap, AssetVault, Brain, Host, Letter, Mind, Move, Shown, Terms};
use dsig_slab::rv_cfg::RvCfgVerifyingKey;
use std::{env, fs, path::Path, process::Command, sync::Arc};

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [elf, dir, runner] = &args[..] else { panic!("expected ELF KEYDIR RV-CFG-WIT") };
    let dir = Path::new(dir);
    let key = fs::read(dir.join("cfg.key")).unwrap();
    let mosaic = fs::read(dir.join("cfg.mosvk")).unwrap();
    let vk = RvCfgVerifyingKey::from_bytes(&key, &mosaic).unwrap();
    // Public capacities for this guest, independent of the draw.
    let mut lanes = vec![4; vk.region_count()];
    lanes[16] = 64; // byte copy loop in the pinned agent_budget ELF
    *lanes.last_mut().unwrap() = 512;
    let brain = Brain::rv64(key, &mosaic, &lanes, 1024, 22).unwrap();
    let (k, r) = brain.parts();
    let receiver = Brain::load(k.to_vec(), r.to_vec()).unwrap();
    let id = brain.digest();
    assert_eq!(receiver.digest(), id);
    let mut host = Host::default();
    let tree = BeaconTree::new([44; 4], 5, 0);
    let opening = |t: &BeaconTree| Opening(vec![t.open(8).unwrap()]);
    host.brains.insert(id, Arc::new(receiver));
    let me = [12; 50];
    let terms = Terms {
        least: 1, reserve: 0, epoch_cap: 100, epoch_slots: 100, bounty: 0, room: 8, words: 8, lapse: 50, delay: 20,
        asset_caps: vec![AssetCap { asset: 7, reserve: 10, epoch_cap: 16 }], soon_vks: vec![], asks: None, beacon: Beacon { depth: 5, roots: vec![tree.root()] },
    };
    let agent = Agent {
        inbox: vec![Letter { sender: [3; 50], words: vec![1], fee: 1 }],
        asset_vaults: vec![AssetVault { asset: 7, treasury: 26, spent: 0 }],
        ..Agent::new(Mind::Vk(id))
    };
    let (cut, _) = agent.step(&terms, &me, 7, &host, &Move::Cut).unwrap();
    let prompt = cut.rv64_prompt(&terms, &me, 9, &opening(&tree), &host).unwrap();
    let scratch = dir.join(format!("episode-{}", std::process::id()));
    fs::create_dir(&scratch).unwrap();
    let stdin = scratch.join("prompt");
    fs::write(&stdin, &prompt).unwrap();
    assert!(Command::new(runner).arg(elf).arg(dir).arg(&stdin).arg(&scratch).status().unwrap().success());
    let witness = fs::read(scratch.join("witness.bin")).unwrap();
    fs::remove_dir_all(scratch).unwrap();
    let shape = vk.transparent_shape(&witness).unwrap();
    println!("guest lanes {:?}, memory {}", shape.lanes, shape.memory);
    let shown = brain.prove_rv64(&prompt, &witness).unwrap();
    let crank = |s: Shown| Move::Crank { keeper: [2; 50], opening: opening(&tree), shown: Some(s) };
    let action = crank(Shown::from_bytes(&shown.to_bytes()).unwrap());
    let (after, _) = cut.step(&terms, &me, 9, &host, &action).unwrap();
    assert_eq!(after.memory, [1]);
    assert_eq!(after.asset_dues.len(), 1);
    assert_eq!(after.asset_dues[0].deltas, [(7, 1 + u64::from(prompt[0] & 15))]);
    assert!(after.asset_vaults[0].treasury >= 10);
    println!("proved thought {} bytes, asset payment {:?}", shown.to_bytes().len(), after.asset_dues[0].deltas);
    let mut wrong = shown.clone();
    wrong.words[21] ^= 1;
    assert!(cut.step(&terms, &me, 9, &host, &crank(wrong)).is_err());
    let mut padded = shown;
    padded.words[22] = 1;
    assert!(cut.step(&terms, &me, 9, &host, &crank(padded)).is_err());
    // The thought is of this draw, and not of another beacon's.
    let other = BeaconTree::new([45; 4], 5, 0);
    let elsewhere = Terms { beacon: Beacon { depth: 5, roots: vec![other.root()] }, ..terms };
    let Move::Crank { keeper, shown, .. } = action else { unreachable!() };
    assert!(cut.step(&elsewhere, &me, 9, &host, &Move::Crank { keeper, opening: opening(&other), shown }).is_err());
}
