//! Ephemeral private Osaka deployment of the Lean vault, bridge and ReverseOrigin.
use super::*;
use crate::anvil::Anvil;
const TERMS:&str="(bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint128,bytes32,bytes32,bytes32,uint64,bytes32,bytes16,bytes32)";
const CLAIM:&str="(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint128,bytes32,uint64,bytes32,bytes16)";
const PRINCIPAL: u64 = 1_000_000_000_000_000;
type Address = [u8; 20];
fn addr(x: &[u8]) -> String {
    format!("0x{}", hex::encode(x))
}
fn raw(v: &Value) -> Result<Vec<u8>> {
    Ok(hex::decode(
        string(v)?.strip_prefix("0x").ok_or("expected 0x")?,
    )?)
}
fn quantity(v: &Value) -> Result<u128> {
    Ok(u128::from_str_radix(
        string(v)?.strip_prefix("0x").ok_or("expected 0x")?,
        16,
    )?)
}
fn word(n: u64) -> Key {
    let mut w = [0; 32];
    w[24..].copy_from_slice(&n.to_be_bytes());
    w
}
fn pad(a: &Address) -> Key {
    let mut w = [0; 32];
    w[12..].copy_from_slice(a);
    w
}
fn call(sig: &str, args: &[&[u8]]) -> Vec<u8> {
    [&digest(&[sig.as_bytes()])[..4], &args.concat()].concat()
}
fn address(v: &Value) -> Result<Address> {
    raw(v)?.try_into().map_err(|_| "bad address".into())
}

fn adapter(base: &Path) -> Result<Vec<u8>> {
    let tmp = tempfile::tempdir()?;
    let types = fs::read_to_string(base.join("evm/src/DreggFiTypes.sol"))?;
    let source = fs::read_to_string(base.join("scripts/ReverseOrigin.sol.in"))?;
    let body = source.splitn(3, '\n').nth(2).ok_or("bad adapter")?;
    fs::write(
        tmp.path().join("Experiment.sol"),
        format!("{types}\n{body}"),
    )?;
    let out = Command::new("solc")
        .current_dir(tmp.path())
        .args([
            "--via-ir",
            "--optimize",
            "--optimize-runs",
            "10000",
            "--evm-version",
            "cancun",
            "--combined-json",
            "bin",
            "Experiment.sol",
        ])
        .output()?;
    require(out.status.success(), String::from_utf8_lossy(&out.stderr))?;
    let value: Value = serde_json::from_slice(&out.stdout)?;
    Ok(hex::decode(string(
        &value["contracts"]["Experiment.sol:ReverseOrigin"]["bin"],
    )?)?)
}

pub struct Origin {
    rpc: Anvil,
    actors: Vec<Address>,
    vault: Address,
    bridge: Address,
    source: Key,
    wrapper: Option<Address>,
    adapter: Vec<u8>,
    runtime: Vec<u8>,
    liability: u64,
}

pub struct Order {
    pub name: String,
    pub intent: Key,
    pub terms: Vec<u8>,
    pub payer: Key,
    pub payee: Address,
    pub pin: Key,
    pub program: Key,
    pub genesis: Key,
    pub marker: Key,
    maker: usize,
    expiry: u64,
    abi: Vec<u8>,
    expected: Vec<u8>,
    costs: Value,
    rejected: Vec<String>,
}

impl Origin {
    pub fn new(base: &Path, scratch: &Path) -> Result<Self> {
        let code = adapter(base)?;
        let rpc = Anvil::start(scratch, 1)?;
        let accounts = rpc.rpc("eth_accounts", json!([]))?;
        let actors = accounts
            .as_array()
            .ok_or("no Anvil actors")?
            .iter()
            .map(address)
            .collect::<Result<Vec<_>>>()?;
        require(actors.len() >= 9, "need nine private actors")?;
        let deploy = |name: &str| -> Result<Address> {
            let path = base.join("evm/artifacts");
            let init = fs::read(path.join(format!("{name}.init.bin")))?;
            let receipt = rpc.execute(&addr(&actors[0]), None, 0, &init)?;
            let to = address(&receipt["contractAddress"])?;
            let installed = raw(&rpc.rpc("eth_getCode", json!([addr(&to), "latest"]))?)?;
            require(
                installed == fs::read(path.join(format!("{name}.bin")))?,
                "Lean runtime differs",
            )?;
            Ok(to)
        };
        let vault = deploy("DreggFiVault")?;
        let bridge = deploy("DreggFiSpineBridge")?;
        let source = digest(&[
            b"DRGPOOL5/EVM/SCOPE/v1",
            &31337u64.to_be_bytes(),
            &vault,
            &word(123),
        ]);
        Ok(Self {
            rpc,
            actors,
            vault,
            bridge,
            source,
            wrapper: None,
            adapter: code,
            runtime: Vec::new(),
            liability: 0,
        })
    }
    fn view(&self, to: Address, signature: &str, arg: &[u8]) -> Result<Vec<u8>> {
        raw(&self.rpc.rpc(
            "eth_call",
            json!([{"to":addr(&to),"data":addr(&call(signature,&[arg]))},"latest"]),
        )?)
    }
    fn balance(&self, to: Address) -> Result<u128> {
        quantity(
            &self
                .rpc
                .rpc("eth_getBalance", json!([addr(&to), "latest"]))?,
        )
    }
    fn timestamp(&self) -> Result<u64> {
        Ok(quantity(
            &self
                .rpc
                .rpc("eth_getBlockByNumber", json!(["latest", false]))?["timestamp"],
        )?
        .try_into()?)
    }
    fn time(&self, t: u64) -> Result<()> {
        if self.timestamp()? < t {
            self.rpc.rpc("evm_setNextBlockTimestamp", json!([t]))?;
        }
        Ok(())
    }
    fn wrapper(&self) -> Result<Address> {
        self.wrapper.ok_or_else(|| "not deployed".into())
    }

    pub fn prepare(&mut self, name: &str, p: &Value) -> Result<Order> {
        require(p["op"] == "prepare" && p["name"] == name, "wrong prepare")?;
        let maker = match name {
            "fill" => 1,
            "expire" => 6,
            "second" => 8,
            _ => return Err("unknown order".into()),
        };
        let payee = if name == "fill" {
            self.actors[2]
        } else {
            [0; 20]
        };
        let payer = fixed(&p["payer"])?;
        let (program, genesis, scope, invoice, leaf): (Key, Key, Key, Key, Key) = (
            fixed(&p["program"])?,
            fixed(&p["genesis"])?,
            fixed(&p["scope"])?,
            fixed(&p["pin"])?,
            fixed(&p["leaf"])?,
        );
        let amount = number(&p["amount"])?;
        let expiry = number(&p["expiry"])?;
        let pool = delta::pda(program, &[b"JSP2SOL1", &genesis, &[1]])?;
        require(
            program == bank::program()
                && scope == digest(&[b"DRGPOOL5/SCOPE/v1", &program, &genesis, &pool])
                && amount == 13_000_000
                && expiry > 3600
                && expiry < u64::MAX - 100000
                && payer != [0; 32],
            "unsupported local request",
        )?;
        if self.wrapper.is_none() {
            self.time(expiry - 3600)?;
            let args = [
                pad(&self.vault),
                pad(&self.bridge),
                pad(&self.actors[3]),
                scope,
                program,
                genesis,
                word(123),
            ]
            .concat();
            let r = self.rpc.execute(
                &addr(&self.actors[0]),
                None,
                0,
                &[self.adapter.as_slice(), &args].concat(),
            )?;
            self.wrapper = Some(address(&r["contractAddress"])?);
            self.runtime = raw(&self
                .rpc
                .rpc("eth_getCode", json!([addr(&self.wrapper()?), "latest"]))?)?;
        }
        let wrapper = self.wrapper()?;
        require(
            !self.runtime.is_empty()
                && raw(&self
                    .rpc
                    .rpc("eth_getCode", json!([addr(&wrapper), "latest"]))?)?
                    == self.runtime,
            "adapter code changed",
        )?;
        for (to, sig, expected) in [
            (wrapper, "vault()", pad(&self.vault)),
            (wrapper, "spine()", pad(&self.bridge)),
            (wrapper, "target()", scope),
            (wrapper, "authority()", pad(&self.actors[3])),
            (wrapper, "program()", program),
            (wrapper, "genesis()", genesis),
            (self.vault, "poolScope()", self.source),
            (self.vault, "finalityGracePeriod()", word(10)),
            (self.vault, "spineBridge()", pad(&wrapper)),
            (self.vault, "proofVerifier()", pad(&wrapper)),
            (self.bridge, "proofVerifier()", pad(&wrapper)),
        ] {
            require(self.view(to, sig, &[])? == expected, sig)?;
        }

        let mut entropy = [0u8; 64];
        fs::File::open("/dev/urandom")?.read_exact(&mut entropy)?;
        let prefix = [self.source, scope, entropy[..32].try_into()?, [0; 32]].concat();
        let owner = pad(&self.actors[maker]);
        let owners = [invoice, owner, leaf].concat();
        let lo = digest(&[&program, &genesis, &scope]);
        let hi = [&invoice[..16], &[0; 16]].concat();
        let sell = word(PRINCIPAL);
        let buy = word(amount);
        let terms = [
            prefix.as_slice(),
            &sell[16..],
            &[0; 32],
            &buy[16..],
            &owners,
            &expiry.to_be_bytes(),
            &lo,
            &hi[..16],
            &entropy[32..],
        ]
        .concat();
        let abi = [
            prefix.as_slice(),
            &sell,
            &[0; 32],
            &buy,
            &owners,
            &word(expiry),
            &lo,
            &hi,
            &entropy[32..],
        ]
        .concat();
        require(terms.len() == 376 && abi.len() == 448, "terms layout")?;
        let intent = digest(&[b"DRGXC/TERMS/v1", &terms]);
        let marker = delta::pda(program, &[b"JSP2REV1", &intent])?;
        let pin = digest(&[&program, &genesis, &marker]);
        let key = digest(&[b"DRGXC/FILLKEY/v1", &intent, &scope]);
        let expected = [
            pad(&wrapper),
            [0; 32],
            sell,
            word(expiry),
            scope,
            key,
            owner,
            lo,
            hi.try_into().unwrap(),
        ]
        .concat();
        Ok(Order {
            name: name.into(),
            intent,
            terms,
            payer,
            payee,
            pin,
            program,
            genesis,
            marker,
            maker,
            expiry,
            abi,
            expected,
            costs: json!({}),
            rejected: vec![],
        })
    }
    fn escrow(&self, o: &Order) -> Result<Vec<u8>> {
        self.view(self.vault, "crossChainEscrows(bytes32)", &o.intent)
    }
    fn pin(&self, o: &Order) -> Result<Vec<u8>> {
        self.view(self.wrapper()?, "pin(bytes32)", &o.intent)
    }
    pub fn check(&self, o: &Order, status: u64) -> Result<()> {
        require(
            self.escrow(o)? == [o.expected.as_slice(), &word(status)].concat(),
            "escrow mismatch",
        )?;
        let pin = if matches!(status, 1 | 4) {
            o.pin
        } else {
            [0; 32]
        };
        require(self.pin(o)? == pin, "pin mismatch")?;
        require(
            self.view(self.vault, "vaultLiability(bytes32)", &[0; 32])? == word(self.liability)
                && self.balance(self.vault)? == self.liability as u128
                && self.balance(self.wrapper()?)? == 0,
            "liability mismatch",
        )
    }

    fn send(
        &self,
        o: &mut Order,
        label: &str,
        actor: usize,
        to: Address,
        value: u64,
        data: &[u8],
    ) -> Result<u128> {
        let r = self
            .rpc
            .execute(&addr(&self.actors[actor]), Some(&addr(&to)), value, data)
            .map_err(|e| format!("{label}: {e}"))?;
        let gas = quantity(&r["gasUsed"])?;
        let fee = gas * quantity(&r["effectiveGasPrice"])?;
        o.costs[label] =
            json!({"gas":gas,"fee_wei":fee,"calldata":data.len(),"tx":r["transactionHash"]});
        Ok(fee)
    }
    fn reject(
        &self,
        o: &mut Order,
        label: &str,
        actor: usize,
        to: Address,
        data: &[u8],
    ) -> Result<()> {
        self.rpc
            .execute_status(&addr(&self.actors[actor]), Some(&addr(&to)), 0, data, false)
            .map_err(|e| format!("{label}: {e}"))?;
        o.rejected.push(label.to_string());
        Ok(())
    }
    pub fn fund(&mut self, o: &mut Order, m: &Value) -> Result<()> {
        require(
            m["op"] == "marker"
                && m["name"] == o.name
                && fixed::<32>(&m["intent"])? == o.intent
                && fixed::<32>(&m["marker"])? == o.marker
                && fixed::<32>(&m["pin"])? == o.pin,
            "funding proposal changed",
        )?;
        let tx = call(&format!("fund({TERMS},bytes32)"), &[&o.abi, &o.marker]);
        let wrapper = self.wrapper()?;
        for (label, actor, value) in [
            ("wrong maker", 4, PRINCIPAL),
            ("underfunded", o.maker, PRINCIPAL - 1),
        ] {
            self.rpc.execute_status(
                &addr(&self.actors[actor]),
                Some(&addr(&wrapper)),
                value,
                &tx,
                false,
            )?;
            o.rejected.push(label.to_string());
        }
        let maker = self.actors[o.maker];
        let before = self.balance(maker)?;
        let fee = self.send(o, "fund", o.maker, wrapper, PRINCIPAL, &tx)?;
        let debit = before
            .checked_sub(self.balance(maker)?)
            .ok_or("maker balance increased")?;
        require(debit == PRINCIPAL as u128 + fee, "funding debit")?;
        o.costs["fund"]["debit_wei"] = json!(debit);
        self.liability += PRINCIPAL;
        self.rpc
            .execute_status(&addr(&maker), Some(&addr(&wrapper)), PRINCIPAL, &tx, false)?;
        o.rejected.push("duplicate funding".to_owned());
        self.check(o, 1)
    }

    pub fn finish(
        &mut self,
        o: &mut Order,
        r: &bank::Record,
        sibling: Option<&Order>,
    ) -> Result<Value> {
        self.check(o, 1)?;
        let filled = o.name == "fill";
        let when = u64::from_be_bytes(r[137..145].try_into()?);
        require(
            r[..32] == o.program
                && r[32..64] == o.genesis
                && r[64..96] == o.marker
                && r[96..104] == *b"JSP2REV1"
                && r[104..136] == o.intent
                && r[136] == if filled { 1 } else { 2 }
                && (when <= o.expiry) == filled
                && when < u64::MAX - 1
                && r[145..177] == o.payer
                && r[177..] == o.payee,
            "foreign payout record",
        )?;
        let root = digest(&[b"JSP2REV1/ACCOUNT/v1", r]);
        let wrapper = self.wrapper()?;
        let publish = call("publish(bytes32)", &[&root]);
        let relay = call(
            &format!("relay({TERMS},bytes,uint256,bytes32[])"),
            &[
                &o.abi,
                &word(544),
                &word(0),
                &word(800),
                &word(197),
                r,
                &[0; 27],
                &word(0),
            ],
        );
        let height = || -> Result<u64> {
            let data = self.view(self.bridge, "finalizedHeight()", &[])?;
            Ok(u64::from_be_bytes(
                data.get(24..).ok_or("missing height")?.try_into()?,
            ))
        };
        let old_height = height()?;
        let finalize = call(&format!("finalizeOriginRefund({TERMS})"), &[&o.abi]);
        let request = call(
            &format!("requestOriginRefund({TERMS},bytes)"),
            &[&o.abi, &word(480), &word(0)],
        );
        let collect = call(&format!("collect({TERMS})"), &[&o.abi]);
        self.reject(o, "untrusted publisher", 4, wrapper, &publish)?;
        self.reject(o, "missing checkpoint", 4, wrapper, &relay)?;
        self.time(when.max(o.expiry) + 1)?;
        self.send(o, "publish", 3, wrapper, 0, &publish)?;
        self.reject(o, "duplicate checkpoint", 3, wrapper, &publish)?;
        require(
            self.view(wrapper, "bank(bytes32)", &root)? == word(1),
            "unpublished root",
        )?;
        if !filled && self.timestamp()? < o.expiry + 10 {
            self.time(o.expiry + 10)?;
            self.reject(o, "request exactly at grace", 4, wrapper, &relay)?;
        }
        self.time(o.expiry + 86400)?;
        // Both expiry orders are still funded. Keep the published record
        // and its proof intact, changing only the funded intent in calldata.
        if let Some(other) = sibling {
            self.check(other, 1)?;
            require(
                !filled && other.intent != o.intent && other.expiry == o.expiry,
                "expected distinct sibling with the same deadline",
            )?;
            let mut crossed = relay.clone();
            crossed[4..4 + other.abi.len()].copy_from_slice(&other.abi);
            self.reject(
                o,
                "other funded expiry with valid opening",
                4,
                wrapper,
                &crossed,
            )?;
            self.check(other, 1)?;
        }
        self.reject(
            o,
            "maker timer without outcome",
            o.maker,
            self.vault,
            &request,
        )?;
        self.reject(o, "unrequested refund", 4, self.vault, &finalize)?;
        let spine = self.view(self.bridge, "spineScope()", &[])?;
        let key = &o.expected[160..192];
        let direct = call(
            &format!("settleOriginEscrowViaSpine({TERMS},{CLAIM},uint256,bytes32[])"),
            &[
                &o.abi,
                &root,
                &spine,
                &o.terms[32..64],
                &o.intent,
                key,
                &word(0),
                &pad(&self.actors[o.maker]),
                &word(0),
                key,
                &word(o.expiry),
                &o.abi[352..416],
                &word(0),
                &word(896),
                &word(0),
            ],
        );
        self.reject(
            o,
            "direct claim without authenticated outbox",
            4,
            self.vault,
            &direct,
        )?;
        for (label, offset) in [
            ("program", 0),
            ("genesis", 32),
            ("PDA", 64),
            ("intent", 104),
            ("kind", 136),
            ("timestamp", 144),
            ("payer", 145),
            ("payee", 196),
        ] {
            let mut changed = relay.clone();
            changed[4 + 544 + 32 + offset] ^= 1;
            self.reject(o, &format!("changed {label}"), 4, wrapper, &changed)?;
        }

        self.check(o, 1)?;
        let maker = self.actors[o.maker];
        let solver = if filled { o.payee } else { self.actors[7] };
        let (m, s) = (self.balance(maker)?, self.balance(solver)?);
        let mut result = json!({});
        self.send(
            o,
            if filled { "payout" } else { "request" },
            5,
            wrapper,
            0,
            &relay,
        )?;
        if !filled {
            self.check(o, 4)?;
            require(self.balance(maker)? == m, "early refund")?;
            let v = self.view(self.vault, "refundDeadlines(bytes32)", &o.intent)?;
            let deadline = u64::from_be_bytes(v.get(24..).ok_or("refund deadline")?.try_into()?);
            result["deadline"] = json!(deadline);
            result["requested"] = json!(hex::encode(self.escrow(o)?));
            result["requested_pin"] = json!(hex::encode(self.pin(o)?));
            self.time(deadline)?;
            self.reject(o, "finalize exactly at deadline", 4, self.vault, &finalize)?;
            self.check(o, 4)?;
            self.time(deadline + 1)?;
            self.send(o, "finalize", 4, self.vault, 0, &finalize)?;
            let escrow = self.escrow(o)?;
            let pin = self.pin(o)?;
            require(
                escrow == [o.expected.as_slice(), &word(3)].concat()
                    && pin == o.pin
                    && self.balance(wrapper)? == PRINCIPAL as u128
                    && self.balance(maker)? == m,
                "pending collection",
            )?;
            result["uncollected"] = json!(hex::encode(escrow));
            result["uncollected_pin"] = json!(hex::encode(pin));
            self.send(o, "refund", 5, wrapper, 0, &collect)?;
        }
        let maker_delta = self.balance(maker)?.checked_sub(m).ok_or("maker debit")?;
        let solver_delta = self.balance(solver)?.checked_sub(s).ok_or("solver debit")?;
        require(
            maker_delta == u128::from(!filled) * PRINCIPAL as u128
                && solver_delta == u128::from(filled) * PRINCIPAL as u128
                && height()? == old_height + u64::from(filled),
            "terminal balances or height",
        )?;
        self.liability -= PRINCIPAL;
        self.reject(o, "replayed outcome", 4, wrapper, &relay)?;
        self.reject(o, "duplicate collection", 4, wrapper, &collect)?;
        self.reject(o, "refund after terminal", 4, self.vault, &finalize)?;
        self.check(o, if filled { 2 } else { 3 })?;
        let facts = json!({"outcome":if filled{"paid"}else{"refunded"},"maker_delta":maker_delta,
            "solver_delta":solver_delta,"wei":PRINCIPAL,"payee":hex::encode(o.payee),
            "escrow":hex::encode(self.escrow(o)?),"terminal_pin":hex::encode(self.pin(o)?),
            "terms":hex::encode(&o.terms),"intent":hex::encode(o.intent),"checkpoint":hex::encode(r),
            "chain_id":31337,"pool_id":hex::encode(word(123)),"spine":hex::encode(spine),
            "vault":hex::encode(self.vault),"bridge":hex::encode(self.bridge),"wrapper":hex::encode(wrapper),
            "publisher":hex::encode(self.actors[3]),"root":hex::encode(root),"index":0,
            "siblings":[],"costs":o.costs,"rejected":o.rejected});
        result
            .as_object_mut()
            .unwrap()
            .extend(facts.as_object().unwrap().clone());
        Ok(result)
    }
}
