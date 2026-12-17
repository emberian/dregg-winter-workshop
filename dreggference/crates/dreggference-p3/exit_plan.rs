//! Encode the public graph once, with the same word order as the Lean reader.
pub fn encode(plan: &[u8]) -> Vec<u8> {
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
    data
}
