//! Project the emitted HOL environment order check from a checked
//! substitution. Pass --prove to issue and verify an actual receipt.
use panzk_zkvm::word_ivc::calls::{
    Access::{Alloc, Off, Read},
    CallRelation, CallTree,
};
use panzk_zkvm::zkhol::{Builder, check_dag};
use panzk_zkvm::zolean::{HolTheory, execute_hol_semvm, hol_input_image, zkhol_semvm_program};

fn main() {
    check_sort(std::env::args().any(|x| x == "--prove"));
}

#[test]
fn substitution_order() {
    check_sort(false);
}

fn check_sort(prove: bool) {
    let mut b = Builder::new();
    let ty = b.bool_ty();
    let xn = b.name(&["x"]);
    let x = b.fvar(xn, ty);
    let yn = b.name(&["y"]);
    let y = b.fvar(yn, ty);
    let xx = b.refl(x);
    b.subst(xx, &[(x, y)]);
    let dag = b.finish();
    check_dag(&dag).unwrap();
    let theory = HolTheory::from_dag(&dag);
    let last = dag.steps.len() - 1;
    let source = hol_input_image(&dag, &theory, last, &[]).unwrap();
    let query = source.environment(0).unwrap();
    let n = source.environment_len() as u64 + 2;
    let bundle = query.args[1];
    let mut image = query.image.to_vec();
    let state = (image.len() / 2) as u64;
    image.extend([0, bundle]);
    let env = image[2 * (bundle + 3) as usize + 1];
    let mut route = Vec::new();
    let mut tail = None;
    for i in 0..=n {
        tail = Some(CallTree {
            entry: 10,
            children: vec![tail],
        });
        route.push(Read(state + i));
        if i < n {
            let addr = env + i;
            let rec = image[2 * addr as usize + 1];
            route.extend([
                Read(bundle + 3),
                Read(addr),
                Read(rec),
                Read(rec ^ 1),
                Alloc,
            ]);
        } else {
            route.extend([Off; 5]);
        }
    }
    let tree = tail.unwrap();
    let p = zkhol_semvm_program();
    let calls = CallRelation::projected(p, &tree, &image, &route).unwrap();
    let input = [10, n << 32, state, n + 1];
    let mut row = calls.witness_on(input[1], state, input[3], &image).unwrap();
    let output = calls.ports().output.map(|i| row[i]);
    assert_eq!(output, [10, 1, 0, 0]);
    let (whole, _) = execute_hol_semvm(&dag, &theory, last).unwrap();
    assert_eq!(whole.activation_counts[10], n as usize + 1);
    let native = p
        .execute(10, input[1], state, input[3], [0; 4], image.clone())
        .unwrap()
        .statement;
    assert_eq!(
        output,
        [10, native.ret0, native.outcome as u64, native.fuel_out]
    );
    println!(
        "HOL environment sort, {n} entries, {} initial cells, {} words, {} rows",
        image.len() / 2,
        row.len(),
        calls.system().num_rows()
    );
    let key = calls.transition().unwrap();
    row.resize(key.lane_words(), 0);
    assert_eq!(key.check_block(input, &[&row]).unwrap(), output);
    // An untouched image cell is outside the claim. The original state
    // is read even when its previous key is unused at index zero.
    let mut alternate = image.clone();
    alternate[0] ^= 1;
    assert_eq!(
        calls
            .witness_on(input[1], state, input[3], &alternate)
            .unwrap(),
        row[..calls.system().word_count]
    );
    alternate[2 * state as usize] ^= 1;
    assert!(
        calls
            .witness_on(input[1], state, input[3], &alternate)
            .is_err()
    );
    assert!(CallRelation::projected(p, &tree, &image, &route[1..]).is_err());
    let mut wrong = route.clone();
    wrong[0] = Read(state + 1);
    assert!(CallRelation::projected(p, &tree, &image, &wrong).is_err());
    wrong[0] = Read(state);
    wrong[6] = Read(state);
    assert!(
        !CallRelation::projected(p, &tree, &image, &wrong)
            .unwrap()
            .system()
            .eval_check(&row[..calls.system().word_count])
    );
    // The last invocation has no successor and never compares the
    // incoming key. Recompute all its internals with a false state read.
    // Its local equations alone cannot distinguish this change.
    let r = &p.regions()[10];
    let mut changed = row[..calls.system().word_count].to_vec();
    let terminal = &mut changed[n as usize * r.system.word_count..];
    let panzk_zkvm::sem_vm::SemEffect::Read(prev) = &r.effects[0] else {
        panic!()
    };
    terminal[prev.fst_word] ^= 1;
    let args: Vec<_> = r
        .jit
        .input_words()
        .iter()
        .map(|&i| terminal[i as usize])
        .collect();
    r.jit.eval_1(&args, terminal);
    assert!(r.system.eval_check(terminal));
    assert_eq!(calls.ports().output.map(|i| changed[i]), output);
    assert!(!calls.system().eval_check(&changed));
    // Rebuild the key on a different public image in which the first
    // proper key duplicates the lower sentinel. Even a fresh witness
    // under this new registration must fail the actual ordering check.
    let mut duplicate = image.clone();
    let first = image[2 * (env + 1) as usize + 1];
    duplicate[2 * first as usize] = 0;
    assert!(
        CallRelation::projected(p, &tree, &duplicate, &route)
            .unwrap()
            .witness_on(input[1], state, input[3], &duplicate)
            .is_err()
    );

    if prove {
        let tip = key.append_receipt(input, None, &[row], [29; 32]).unwrap();
        let verifier = CallRelation::projected(p, &tree, &image, &route)
            .unwrap()
            .transition()
            .unwrap();
        verifier.verify(&tip, input, 1, output).unwrap();
        assert!(verifier.verify(&tip, input, 1, [10, 0, 0, 0]).is_err());
        println!("{} receipt bytes", tip.len());
    }
}
