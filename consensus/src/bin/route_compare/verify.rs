//! Native and fragment routes end at the same receiver-enrolled record.
//! bank-xof admits a fragment against an authenticated header before the
//! ordinary Run10 reader projects Clock, marker and funded parties.
use super::*;

fn native(t: &Tools, q: &Demand, items: &Inventory, name: &str) -> Result<Records> {
    let elf = if name.ends_with("compact") {
        Some(items[ELF][0].as_slice())
    } else {
        None
    };
    let edges = deployment::restore(&items[name][0], &t.pins, elf)?;
    require(edges["expire"]["block"] == BLOCKS[1], "wrong expiry bank")?;
    let values = if name.starts_with("history-") {
        bank::recover(&t.cert, &t.pins, &edges)?
    } else {
        require(edges["credit"]["block"] == BLOCKS[0], "wrong credit bank")?;
        let p = &t.pins["policy"];
        let a = &t.pins["anchor"];
        let mut values = bank::observe_credits(&t.cert, a, &[&p["credit"]], &edges["credit"])?;
        values.extend(bank::observe_credits(
            &t.cert,
            a,
            &[&p["expire"], &p["second"]],
            &edges["expire"],
        )?);
        values
    };
    require(values.len() == 3, "incomplete native response")?;
    Ok(q.ids.iter().map(|&i| values[i]).collect())
}

fn fragment(t: &Tools, q: &Demand, items: &Inventory, needs: &Names) -> Result<Records> {
    let raw = &items[REG][0];
    require(
        hex::encode(Sha256::digest(raw)) == REG_DIGEST,
        "wrong registration",
    )?;
    let reg: Value = serde_json::from_slice(raw)?;
    let a = &t.pins["anchor"];
    for field in ["genesis", "program", "elf"] {
        require(reg[field] == a[field], "wrong deployment")?
    }
    let mut records = BTreeMap::new();
    let scratch = tempfile::tempdir()?;
    let edge_path = scratch.path().join("edge");
    let policy_path = scratch.path().join("policy");
    let proof_path = scratch.path().join("proof");
    for b in q.banks() {
        let proof = needs.contains(PACKETS[b][1]);
        require(proof || !q.omitted, "omission required")?;
        let files = &items[PACKETS[b][usize::from(proof)]];
        let edge: Value = if proof {
            serde_json::from_slice(&files[0])?
        } else {
            deployment::decode(&files[0])?
        };
        require(edge["block"] == BLOCKS[b], "wrong block")?;
        let (bank_hash, last, nanos) = bank::certified_headers(&t.cert, a, &edge)?;
        let slot = edge["slot"].as_u64().ok_or("missing slot")?;
        // Ask only once per distinct order. Restore repetitions in the receiver's order.
        let ids = BTreeSet::from_iter(q.ids.iter().copied().filter(|&i| usize::from(i != 0) == b));
        let routes = ids
            .iter()
            .map(|&i| {
                let order = &t.pins["policy"][ORDER[i]];
                json!({
                    "program": a["program"], "genesis": a["genesis"],
                    "tier": order["tier"], "terms": order["terms"], "pin": order["pin"]
                })
            })
            .collect::<Vec<_>>();
        let policy = json!({
            "bank": hex::encode(bank_hash), "routes": routes,
            "registration": reg, "fragment_sha256": REG_DIGEST
        });
        let witness = json!({
            "genesis": edge["genesis"], "parent_inner": edge["parent_inner"],
            "parent_raw": edge["parent_raw"], "signatures": edge["signatures"],
            "changes": edge["changes"], "last": hex::encode(last)
        });
        fs::write(&edge_path, serde_json::to_vec(&witness)?)?;
        fs::write(&policy_path, serde_json::to_vec(&policy)?)?;
        let mut cmd = Command::new(&t.xof);
        if proof {
            fs::write(&proof_path, &files[1])?;
            cmd.arg("accept")
                .arg(&edge_path)
                .arg(&proof_path)
                .arg("fragment");
        } else {
            cmd.arg("replay").arg(&edge_path).args(["-", "frontier"]);
        }
        let output = cmd.arg(&policy_path).output()?;
        require(output.status.success(), "fragment verifier refused")?;
        let result: Value = serde_json::from_slice(&output.stdout)?;
        let returned = result["records"].as_array().ok_or("missing records")?;
        require(returned.len() == ids.len(), "fragment record count")?;
        // The only multi-leaf bank in this profile holds the two distinct expiries.
        let roots = ids
            .iter()
            .map(|&i| hex::decode(ROOTS[i]))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let root = match roots.as_slice() {
            [one] => hex::encode(one),
            [left, right] => hex::encode(
                Keccak256::new()
                    .chain_update(b"DRGSPV02/EVM/NODE/v1")
                    .chain_update(left)
                    .chain_update(right)
                    .finalize(),
            ),
            _ => return Err("unsupported bank batch".into()),
        };
        require(result["root"] == root, "fragment result root")?;
        // This is a projection of already verified fragment rows, never a
        // native rehash of opaque bodies. A missing plaintext marker is fatal.
        let opened = delta::opened_projection(&edge, nanos)?;
        for (i, value) in ids.into_iter().zip(returned) {
            let record = bank::credit(a, &t.pins["policy"][ORDER[i]], slot, &opened)?;
            require(
                *value == hex::encode(record),
                "fragment projection mismatch",
            )?;
            records.insert(i, record);
        }
    }
    Ok(q.ids.iter().map(|i| records[i]).collect())
}

pub(super) fn read(t: &Tools, q: &Demand, items: &Inventory, needs: &Names) -> Result<Vec<String>> {
    let values = if let Some(name) = NATIVE.iter().find(|&&n| needs.contains(n)) {
        require(!q.omitted, "omission required")?;
        native(t, q, items, name)?
    } else {
        fragment(t, q, items, needs)?
    };
    require(values.len() == q.ids.len(), "incomplete observation")?;
    values
        .iter()
        .zip(&q.ids)
        .map(|(value, &i)| {
            let root = Keccak256::new()
                .chain_update(b"JSP2REV1/ACCOUNT/v1")
                .chain_update(value)
                .finalize();
            require(hex::encode(root) == ROOTS[i], "wrong settlement input")?;
            Ok(hex::encode(value))
        })
        .collect()
}
