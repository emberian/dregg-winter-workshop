//! Each distinct frozen bank needs one joined XOF proof. The two expiry
//! requests share the frozen bank but each gets its own checked projection.
use super::*;
use std::collections::BTreeMap;

pub struct Gate {
    dir: PathBuf,
    xof: PathBuf,
    banks: BTreeMap<u64, Key>,
}

impl Gate {
    pub fn new(dir: &Path) -> Result<Self> {
        let xof = env::var_os("BANK_XOF")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../panzk/research/bank/target/release/bank-xof")
            });
        Ok(Self {
            dir: dir.into(),
            xof: xof.canonicalize().map_err(|e| format!("BANK_XOF: {e}"))?,
            banks: BTreeMap::new(),
        })
    }
    pub fn check(
        &mut self,
        label: &str,
        anchor: &Value,
        request: &Value,
        edge: &Value,
        record: &bank::Record,
    ) -> Result<()> {
        // bank::accept has already checked the slot, certificate and footer.
        let slot = number(&edge["slot"])?;
        let bank = fixed::<32>(&edge["bank"])?;
        let proof = self.dir.join(format!("{slot}.bin"));
        let witness = self.dir.join(format!("{slot}.edge"));
        let local = self.dir.join(format!("{label}.policy"));
        let route = json!({"program":anchor["program"],"genesis":anchor["genesis"],
            "tier":request["tier"],"terms":request["terms"],"pin":request["pin"]});
        let policy = json!({"bank":hex::encode(bank),"routes":[route]});
        let normalized = json!({"genesis":edge["genesis"],"parent_inner":edge["parent_inner"],
            "parent_raw":edge["parent_raw"],"signatures":edge["signatures"],"changes":edge["changes"],
            "last":edge["last"]});
        let bytes = serde_json::to_vec(&normalized)?;
        if let Some(old) = self.banks.get(&slot) {
            require(
                old == &bank && fs::read(&witness)? == bytes,
                "different bank under repeated slot",
            )?;
        } else {
            fs::write(&witness, bytes)?;
            require(
                Command::new(&self.xof)
                    .arg("prove")
                    .arg(&witness)
                    .arg(&proof)
                    .arg("joined")
                    .status()?
                    .success(),
                "joined proof generation failed",
            )?;
            self.banks.insert(slot, bank);
        }
        fs::write(&local, serde_json::to_vec(&policy)?)?;
        let result = Command::new(&self.xof)
            .arg("accept")
            .arg(&witness)
            .arg(&proof)
            .arg("joined")
            .arg(&local)
            .stderr(Stdio::inherit())
            .output()?;
        require(result.status.success(), "joined proof rejected")?;
        let result: Value = serde_json::from_slice(&result.stdout)?;
        let root = digest(&[b"JSP2REV1/ACCOUNT/v1", record]);
        require(
            result["root"] == hex::encode(root)
                && result["records"] == json!([hex::encode(record)]),
            "proof projected another account",
        )?;
        println!(
            "{label} joined proof slot {slot} {} bytes",
            fs::metadata(&proof)?.len()
        );
        Ok(())
    }
}
