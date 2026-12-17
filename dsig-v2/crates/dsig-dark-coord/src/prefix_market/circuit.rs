//! Same public test vectors as Coordination.Circuit.Interop. The 0x21 pin
//! covers the entire canonical pre-expansion Dsig tape, including all six
//! seal relations and public commitments. Never use these test salts live.
use super::*;

#[test]
fn prefix_market_lean_tape() {
    let leg = |payer, payee, asset, clauses| Leg {
        payer,
        payee,
        asset,
        selector: 0,
        clauses,
    };
    let program = Program::compile(
        [7; 32],
        &[
            leg(0, 2, 0, [Some(0), Some(4)]),
            leg(0, 1, 0, [None, Some(4)]),
            leg(1, 0, 1, [None, Some(2)]),
        ],
    )
    .unwrap();
    let selectors = [0x6666_6666_6666_6666, 0x4444_4444_4444_4444, 0];
    let bodies = array::from_fn::<_, OWNERS, _>(|i| {
        let v = i as u64;
        [selectors[i], 0, 51 + v, 172 + v, v, v + 1, v + 2, v + 3]
    });
    // 32 unconditional gifts, 16 swaps with a gift, 16 unexecuted slots.
    let due = [[64, 16], [16, 48], [48, 0]];
    let rel = Settlement {
        program: &program,
        inputs: array::from_fn(|i| hash(program.header(i, false), &bodies[i])),
        masked: array::from_fn(|i| array::from_fn(|a| due[i][a] ^ bodies[i][2 + a])),
        claims: array::from_fn(|i| {
            hash(
                program.header(i, true),
                &[due[i][0], due[i][1], bodies[i][4], bodies[i][5]],
            )
        }),
    };
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    let x = bodies.as_flattened();
    let base = rel.fill_clear(x).unwrap();
    let w = tape.complete_clear(base).unwrap();
    assert_eq!(program.totals(&mut Clear, x), due.as_flattened());
    assert_eq!(
        (w.len(), tape.rows.len(), tape.muls.len(), tape.seals.len()),
        (3510, 3570, 1920, 6)
    );
    let pin = crate::tape_loader::tape_pin(&tape, SLOTS, program.legs().len());
    let hex: String = pin.iter().map(|x| format!("{x:02x}")).collect();
    assert_eq!(
        hex,
        "cdd5a535c0710d6753fc9667690851777ba1038aebcf8afd3a330e60dee0fdb6"
    );
}
