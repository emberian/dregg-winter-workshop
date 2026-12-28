// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use std::{fs, sync::OnceLock};

// Run the actual weighted genesis exchange once. Only public inputs and
// the independently retained pin leave this scope. Drop even the fixture
// directory containing the identities before calling the reader.
struct Case {
    policy: Policy,
    parent: Pin,
    retained: OwnerPin,
    raw: Vec<u8>,
    expected: Vec<([u8; 32], Root)>,
    bond: u64,
}

fn case() -> Result<&'static Case, String> {
    static FIRST: OnceLock<Result<Case, String>> = OnceLock::new();
    FIRST.get_or_init(|| {
        let dir = tempfile::tempdir().map_err(why)?;
        let path = dir.path().join("consent");
        let (made, m, old) = GeneratedCluster::weighted_flow_genesis(dir.path());
        let policy = Policy::of(&m, &PoolEnv::of(&m)?.ok_or("no pool")?)?;
        let parent = pin(&old);
        let (retained, keys) = enroll(&made, &m, &old, &path)?;
        assert!(!dir.path().join("prepare-1").exists());
        let expected = m.member_pubkeys()?.into_iter().zip(keys.iter().map(Keys::vk)).collect();
        let bond = m.min_bond;
        let raw = fs::read(path).map_err(why)?;
        drop((keys, made, m, old));
        dir.close().map_err(why)?;
        Ok(Case { policy, parent, retained, raw, expected, bond })
    }).as_ref().map_err(Clone::clone)
}

// Original fb5043bd0160 grant prefix through the parent. Serialize
// separately to guard the common prefix extraction against byte drift.
fn original_prefix(p: &Policy, parent: Pin) -> [u8; 32] {
    let mut w = BinWriter::new();
    w.fixed(&p.roster.to_bytes());
    w.fixed(&p.vault_header.to_bytes());
    w.fixed(&p.execution);
    let g = p.genesis;
    w.u64(g.next);
    w.fixed(&g.state);
    w.fixed(&g.trail);
    w.u64(g.inbox);
    w.fixed(&g.link);
    w.u64(p.owners.len() as u64);
    for (owner, &weight) in p.owners.iter().zip(&p.stakes) {
        w.fixed(owner);
        w.u64(weight);
    }
    for root in [p.stake_root, p.step, p.notes] { w.root(&root); }
    w.fixed(&p.venue);
    for n in [p.ladder.base, p.ladder.step, p.ladder.size, p.windows.first, p.windows.each,
        parent.generation, parent.first, parent.end] {
        w.u64(n);
    }
    w.fixed(&parent.public);
    w.fixed(&parent.epoch_ref);
    blake3::derive_key("solana-squared/independent-flow-grant-input/v1", &w.finish())
}

#[test]
fn reload_pre_cut_owner_map() -> Result<(), String> {
    let c = case()?;
    let p = &c.policy;
    let grant = authorization::parent_statement("solana-squared/independent-flow-grant-input/v1", p, &c.parent);
    assert!(grant.finalize().as_bytes() == &original_prefix(p, c.parent));
    let dir = tempfile::tempdir().map_err(why)?;
    let path = dir.path().join("copy");
    let load = || reopen(p, c.parent, Some(&c.retained), &path);
    assert!(load().is_err());
    fs::write(&path, &c.raw).map_err(why)?;
    let actual = load()?;
    assert!(actual.owners == c.expected && actual.owners.len() == COUNT);
    assert!(actual.step == p.step && actual.vault == p.roster.instance);
    assert!(actual.parent == c.parent.public && actual.generation == 0);
    // Keygen options are multiples of the minimum bond. Check ledger
    // units independently of the policy used to reconstruct the map.
    let weights = Weights {
        total: 100 * c.bond,
        of: [30, 25, 20, 15, 10].map(|n| n * c.bond).to_vec(),
        before: vec![],
    };
    assert_eq!(actual.weights, weights);
    assert!(actual.weights.reached(&[0, 1, 2].into_iter().collect()));
    assert!(!actual.weights.reached(&[0, 1].into_iter().collect()));
    let original = Installation {
        step: p.step, vault: p.roster.instance, parent: c.parent.public, generation: 0,
        owners: c.expected.clone(), weights,
    };
    assert!(actual.scope().is_some() && actual.scope() == original.scope());
    Ok(())
}

#[test]
fn reject_wrong_owner_context() -> Result<(), String> {
    let c = case()?;
    let dir = tempfile::tempdir().map_err(why)?;
    let path = dir.path().join("copy");
    fs::write(&path, &c.raw).map_err(why)?;
    let p = &c.policy;
    let load = |policy: &Policy, parent| reopen(policy, parent, Some(&c.retained), &path);
    load(p, c.parent)?;
    assert!(reopen(p, c.parent, None, &path).is_err());
    let mut wrong = OwnerPin(c.retained.0);
    wrong.0[0] ^= 1;
    assert!(reopen(p, c.parent, Some(&wrong), &path).is_err());
    for change in [
        (|x: &mut Pin| x.generation += 1) as fn(&mut Pin),
        |x| x.public[0] ^= 1,
        |x| x.first += 1,
        |x| x.end += 1,
        |x| x.epoch_ref[0] ^= 1,
    ] {
        let mut parent = c.parent;
        change(&mut parent);
        assert!(load(p, parent).is_err());
    }
    for change in [
        (|p: &mut Policy| p.roster.epoch += 1) as fn(&mut Policy),
        |p| p.roster.instance[0] ^= 1,
        |p| p.step[0] ^= 1,
        |p| p.execution[0] ^= 1,
        |p| p.genesis.state[0] ^= 1,
        |p| p.owners.swap(3, 4),
        |p| p.stakes.swap(3, 4),
        |p| { p.stakes[0] -= 1; p.stakes[1] += 1; },
        |p| p.stakes[0] = u64::MAX,
    ] {
        let mut policy = p.clone();
        change(&mut policy);
        assert!(load(&policy, c.parent).is_err());
    }
    Ok(())
}

#[test]
fn reject_incomplete_owner_consent() -> Result<(), String> {
    let c = case()?;
    let p = &c.policy;
    let dir = tempfile::tempdir().map_err(why)?;
    let path = dir.path().join("copy");
    let read = |bytes: &[u8], pin: &OwnerPin| -> Result<Installation, String> {
        fs::write(&path, bytes).map_err(why)?;
        reopen(p, c.parent, Some(pin), &path)
    };
    let (roots, cert) = decode(&c.raw).ok_or("missing consent")?;
    let msg = c.retained.message();
    assert!(certified(&p.roster, &msg, &cert));
    read(&c.raw, &c.retained)?;
    for change in [
        (|c: &mut Certificate| c.signatures.truncate(3)) as fn(&mut Certificate),
        |c| c.signatures[4] = c.signatures[3],
        |c| c.signatures.swap(3, 4),
    ] {
        let mut partial = cert.clone();
        change(&mut partial);
        assert!(certified(&p.roster, &msg, &partial));
        let err = read(&encode(&roots, &partial), &c.retained).err().unwrap();
        assert_eq!(err, "incomplete or misordered Flow owner consent");
    }
    let mut bad = cert.clone();
    bad.signatures[4].1[0] ^= 1;
    let err = read(&encode(&roots, &bad), &c.retained).err().unwrap();
    assert_eq!(err, "invalid Flow owner signature");
    for change in [
        (|c: &mut Certificate| c.signatures.clear()) as fn(&mut Certificate),
        |c| c.members.swap(3, 4),
        |c| c.stakes.swap(3, 4),
        |c| c.signatures[0].1 = c.signatures[1].1,
    ] {
        let mut other = cert.clone();
        change(&mut other);
        assert!(read(&encode(&roots, &other), &c.retained).is_err());
    }

    // Even a change confined to the two non-voting accounts changes the
    // pin. A matching checksum supplied with it cannot replace signatures.
    let mut changed = roots.clone();
    changed.swap(3, 4);
    let raw = encode(&changed, &cert);
    let (_, supplied) = map(p, c.parent, &changed)?;
    assert!(read(&raw, &c.retained).is_err());
    let err = read(&raw, &supplied).err().unwrap();
    assert_eq!(err, "invalid Flow owner signature");
    changed[4] = changed[3];
    assert!(map(p, c.parent, &changed).is_err());
    let mut extra = c.raw.clone();
    extra.push(0);
    for malformed in [&c.raw[..c.raw.len() - 1], &extra, &[0; 1025][..]] {
        assert!(read(malformed, &c.retained).is_err());
    }
    read(&c.raw, &c.retained)?;
    Ok(())
}
