//! Build the native ExitP verifier from the same public graph as the Lean linker.
use std::{env, fs, path::PathBuf};

fn main() {
    let out = PathBuf::from(env::args_os().nth(1).expect("destination"));
    let plan = include_bytes!("../lean/Dreggference/Evm/ExitP.json");
    let plan: serde_json::Value = serde_json::from_slice(plan).unwrap();
    assert_eq!(plan["format"], "Pool5/S03/private-dummy/528/experiment1");
    let gates = plan["ordinary"].as_array().unwrap();
    let rounds = plan["rounds"].as_array().unwrap();
    assert_eq!((gates.len(), rounds.len()), (724, 528));
    let mut data = Vec::new();
    for gate in gates {
        let sides = gate.as_array().unwrap();
        assert_eq!(sides.len(), 3);
        for side in sides {
            data.extend(side[0].as_u64().unwrap().to_le_bytes());
            let terms = side[1].as_array().unwrap();
            data.push(u8::try_from(terms.len()).unwrap());
            for term in terms {
                data.extend(
                    u16::try_from(term[0].as_u64().unwrap())
                        .unwrap()
                        .to_le_bytes(),
                );
                for i in [1, 2] {
                    data.push(u8::try_from(term[i].as_u64().unwrap()).unwrap());
                }
            }
        }
    }
    for round in rounds {
        for i in [0, 1] {
            let words = round[i].as_array().unwrap();
            assert_eq!(words.len(), 25);
            for word in words {
                data.extend(u16::try_from(word.as_u64().unwrap()).unwrap().to_le_bytes());
            }
        }
        data.extend(round[2].as_u64().unwrap().to_le_bytes());
    }
    fs::write(out.join("plan.bin"), data).unwrap();
    // Public fixture only. The native rehearsal uses the same fixed test
    // PRF as the Wasm wallet. No wallet credential crosses this interface.
    let mut test_key = [0; 32];
    dsig_field::keccak::turboshake256(
        &[b"DRGPOOL5/SPEND/v1".as_slice(), &[23; 32]].concat(),
        31,
        &mut test_key,
    );
    fs::write(out.join("fixture.bin"), test_key).unwrap();
}
