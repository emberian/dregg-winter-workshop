use super::*;
use sha2::{Digest, Sha256};
use std::io::{Seek, Write};

const ARCHIVE: &str = "ec0a0543c5831ef145450270103c6424ced2b49ac1343c64bf642384fa8da92d";

fn table(rows: &[Value]) -> Result<String> {
    let mut blob = u32::try_from(rows.len())?.to_le_bytes().to_vec();
    for row in rows {
        let key: [u8; 48] = fixed(&row["bls_pubkey"])?;
        blob.extend(key);
        blob.extend(num(&row["stake"])?.to_le_bytes());
    }
    Ok(hex::encode(blob))
}

// All tar reads use the same verified bytes. Never unpack to sender-selected paths.
pub fn run(path: &Path) -> Result<()> {
    let bytes = fs::read(path)?;
    ensure!(
        hex::encode(Sha256::digest(&bytes)) == ARCHIVE,
        "wrong solana-thin 0.2.0 archive"
    );
    let mut file = tempfile::NamedTempFile::new()?;
    file.write_all(&bytes)?;
    let fixture = |name: &str| -> Result<Value> {
        let out = Command::new("tar")
            .arg("-xOzf")
            .arg(file.path())
            .arg(format!("solana-thin-0.2.0/tests/vectors/{name}.json"))
            .output()?;
        ensure!(out.status.success(), "tar failed for {name}");
        Ok(serde_json::from_slice(&out.stdout)?)
    };
    let oracle = fixture("agave-v4.4.1")?;
    let synthetic = json!({"epoch":1064,"validator_set":table(array(&oracle["validators"])?)?,
        "shred_version":oracle["shred_version"],"certificates":oracle["certificates"]});
    let source = fixture("mainnet-block-473100911")?;
    let proof = hex::decode(text(&source["proof_of_first_transaction"])?)?;
    ensure!(
        proof.len() >= 143 && &proof[..5] == b"STP\x01\x00",
        "STP1 prefix"
    );
    let slot = u64::from_le_bytes(proof[5..13].try_into()?);
    let block = hex::encode(&proof[13..45]);
    ensure!(
        slot == 473_100_911 && source["slot"] == slot && source["block_id"] == block,
        "STP1 target"
    );
    let n = usize::from(u16::from_le_bytes(proof[141..143].try_into()?));
    let sig = json!({"slot":slot,"block_id":block,"signature":hex::encode(&proof[45..141]),
        "bitmap":hex::encode(proof.get(143..143+n).context("short STP1 bitmap")?)});
    let single = json!({"epoch":source["epoch"], "shred_version":source["shred_version"],
        "validator_set":source["validator_set"], "certificates":[sig]});
    let mut mixed = fixture("mainnet-certificates-1096")?;
    let mut rows = array(&fixture("mainnet-vote-accounts")?["accounts"])?.to_vec();
    for row in &mut rows {
        let stake = num(&mixed["stake_in_epoch_stakes"][text(&row["vote_pubkey"])?])?;
        row["stake"] = json!(stake);
        fixed::<48>(&row["bls_pubkey"])?;
    }
    rows.sort_by(|a, b| {
        b["stake"]
            .as_u64()
            .cmp(&a["stake"].as_u64())
            .then(a["bls_pubkey"].as_str().cmp(&b["bls_pubkey"].as_str()))
    });
    mixed["validator_set"] = json!(table(&rows)?);
    let docs = [
        synthetic,
        single,
        mixed,
        fixture("mainnet-certificates-1097")?,
    ];
    let mut input = tempfile::tempfile()?;
    serde_json::to_writer(&input, &docs)?;
    input.rewind()?;
    let out = Command::new(env::current_exe()?.with_file_name("votor-certificate-replay"))
        .stdin(input)
        .output()
        .context("build sibling votor-certificate-replay")?;
    ensure!(
        out.status.success(),
        "native Votor replay failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = std::str::from_utf8(&out.stdout)?;
    let results = stdout
        .lines()
        .map(serde_json::from_str::<Value>)
        .collect::<Result<Vec<_>, _>>()?;
    ensure!(results.len() == 9, "historical aggregate count");
    let targets = results
        .iter()
        .filter(|row| row["slot"] == slot)
        .collect::<Vec<_>>();
    let [row] = targets.as_slice() else {
        bail!("certified target missing or repeated")
    };
    let version = u16::try_from(num(&row["shred_version"])?)?;
    let shreds = array(&source["shreds"])?
        .iter()
        .map(|s| Ok(hex::decode(text(s)?)?))
        .collect::<Result<Vec<_>>>()?;
    ensure!(shreds.len() == 512, "mainnet shred count");
    let witness = footer::compact(slot, version, &shreds).map_err(anyhow::Error::msg)?;
    let opened = footer::open(slot, version, fixed(&row["block_id"])?, &witness)
        .map_err(anyhow::Error::msg)?;
    eprint!("{}", std::str::from_utf8(&out.stderr)?);
    print!("{stdout}");
    println!(
        "footer slot={slot} bank_hash={} tick={} parent={}",
        hex::encode(opened.bank),
        hex::encode(opened.last),
        opened.parent_slot
    );
    Ok(())
}

#[test]
fn refuses_wrong_archive_before_decoding() {
    let mut file = tempfile::NamedTempFile::new().unwrap();
    file.write_all(b"incorrect archive").unwrap();
    assert_eq!(
        run(file.path()).unwrap_err().to_string(),
        "wrong solana-thin 0.2.0 archive"
    );
}
