// SPDX-License-Identifier: AGPL-3.0-or-later
/// Search, then check in every way there is: the certificate, the interpreter's own reader and run of both circuits, and Lean's compiled check of the witness.
fn hunt(name: &str, old: [&[u8]; 2], values: usize) -> Option<Upgrade> {
    let weights = Weights::default();
    let up = supercompile_slbc_slrn(old[0], old[1], &weights).unwrap()?;
    let finder = [7; 32];
    let cert = up.certificate(old[0], old[1], &finder);
    // One whose inputs are all public is held to what a bounty asks; private-input circuits are refused by `check`.
    let (c, o) = (Circuit::decode(old[0]).unwrap(), Order::decode(old[1]).unwrap());
    let open = o.inputs.iter().all(|(w, at)| c.public.get(*at as usize) == Some(w));
    if open {
        check((old[0], old[1]), (&up.slbc, &up.slrn), &cert, &finder, &weights, values).unwrap();
    } else {
        assert_eq!(check((old[0], old[1]), (&up.slbc, &up.slrn), &cert, &finder, &weights, values), Err(HuntError::Refused("an input that is not of the prompt")));
    }
    assert!(run_ok(&Circuit::decode(&up.slbc).unwrap(), &Order::decode(&up.slrn).unwrap()));
    let (a, b) = (LoadedSlabCircuit::from_slbc_bytes(old[0]).unwrap(), LoadedSlabCircuit::from_slbc_bytes(&up.slbc).unwrap());
    let mut z = 0x9e37_79b9_7f4a_7c15u64;
    let (mut fine, mut tried) = (0, 0);
    for round in 0..64 {
        let v: Vec<u64> = (0..values)
            .map(|_| {
                z = z.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(1);
                let x = z ^ z >> 29;
                match round % 4 {
                    0 => x,
                    1 => x & 7,
                    2 => 0u64.wrapping_sub(x & 3),
                    _ => x >> 32,
                }
            })
            .collect();
        let (p, q) = (a.run(old[1], &v).unwrap(), b.run(&up.slrn, &v).unwrap());
        let public = |c: &LoadedSlabCircuit, w: &[u64]| c.pub_io_words().iter().map(|i| w[*i]).collect::<Vec<_>>();
        let (pa, pb) = (public(&a, &p), public(&b, &q));
        let (sa, sb) = (a.check_witness(&pa, &p).is_ok(), b.check_witness(&pb, &q).is_ok());
        assert_eq!(sa, sb, "{name}: one of the circuits accepts {v:x?}");
        tried += 1;
        if sa {
            fine += 1;
            assert_eq!(pa, pb, "{name}: {v:x?}");
        }
    }
    eprintln!("{name}: {:?} -> {:?}, words {:?}, weight {} -> {}, {} passes, {fine} of {tried} inputs accepted", up.before, up.after, up.words, up.before.weigh(&weights), up.after.weigh(&weights), up.passes.len());
    if let Ok(dir) = std::env::var("BOUNTY_HUNTER_OUT") {
        let put = |what: &str, b: &[u8]| std::fs::write(format!("{dir}/{name}.{what}"), b).unwrap();
        put("old", old[0]);
        put("new", &up.slbc);
        put("order", &up.slrn);
        put("passes", &encode_passes(&up.passes));
    }
    assert_eq!(supercompile_slbc_slrn(&up.slbc, &up.slrn, &weights).unwrap(), None, "{name}: the search stops where it can go no further");
    Some(up)
}
