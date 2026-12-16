//! Only public policy and independently retained pins reach the cold reader.
use super::*;
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dsig_field::keccak::keccak256;
use panzk_zkvm::{
    captp_vat::{MlDsa44VatSigner as Key, WormholeSigner},
    lair::continuation::{Confirmed, Evidence, Pin, Plan, Policy},
    wire::{WireReader, WireWriter},
};
use std::{
    fs,
    io::{Read, Write},
    path::PathBuf,
    process::{Command, Stdio},
};
use CrossChainCoReceiptTerms as Terms;

fn key() -> Key {
    Key::from_seed(draw_os_bytes().unwrap())
}
pub(super) struct Keys {
    bank: Key,
    finalizer: Key,
    executor: Key,
}
pub(super) struct Request {
    keys: Keys,
    p: Policy,
    dir: PathBuf,
    approval: Vec<u8>,
    expected: Vec<u8>,
}
pub(super) struct Decision {
    dir: PathBuf,
    evidence: Evidence,
    plan: Plan,
    pin: Pin,
}

impl Keys {
    pub fn fresh() -> Self {
        Self {
            bank: key(),
            finalizer: key(),
            executor: key(),
        }
    }
    pub fn adapter(&self) -> Address {
        Address::from(keccak256(&self.finalizer.public_key()))
    }
    pub fn propose(
        &self,
        lane: SolanaFillLane,
        order: SolanaOpenOrder,
        terms: Terms,
        now: u64,
    ) -> (Policy, Key, Terms) {
        let owner = key();
        let p = Policy {
            lair_id: u64::from_le_bytes(terms.owner_root[..8].try_into().unwrap()),
            kernel: keccak256(b"LSOLEVM1/named-wallet"),
            lane,
            order,
            maker: terms.owner_root,
            code_hash: keccak256(
                &fs::read(
                    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                        .join("../../evm/artifacts/DreggFiVault.bin"),
                )
                .unwrap(),
            ),
            owner: owner.public_key(),
            bank: self.bank.public_key(),
            finalizer: self.finalizer.public_key(),
            executor: self.executor.public_key(),
            start: 10,
            expiry: 13,
            salt: std::array::from_fn(|_| u64::from_le_bytes(draw_os_bytes().unwrap())),
        };
        let proposed = p.propose(observer::home(&p), terms, now).unwrap();
        (p, owner, proposed)
    }
    pub fn approve(self, p: Policy, owner: Key, reviewed: Terms, now: u64) -> Request {
        let mut input = reviewed;
        input.drglink_bus_commit48 = [0; 48];
        let (approval, bound) = p.prepare(observer::home(&p), input, now, &owner).unwrap();
        assert_eq!(bound, reviewed);
        drop(owner);
        let dir = std::env::temp_dir().join(format!(
            "lair-forward-{}",
            origin_ipc::hex(&draw_os_bytes::<16>().unwrap())
        ));
        fs::create_dir(&dir).unwrap();
        let (terms, expected) = p
            .reserve_callback(&dir, observer::home(&p), &approval)
            .unwrap();
        assert_eq!(terms, bound);
        let mut changed = approval.clone();
        changed[343] ^= 1;
        assert!(p.opening(observer::home(&p), &changed).is_err());
        Request {
            keys: self,
            p,
            dir,
            approval,
            expected,
        }
    }
}
impl Request {
    pub fn check_open(&self, open: &[u8]) {
        assert_eq!(open, self.expected);
        let p = &self.p;
        p.fund(
            &self.dir,
            observer::home(p),
            &self.approval,
            open,
            &self.keys.bank,
        )
        .unwrap();
    }
    pub fn plan(&self, absence: bool, raw: &[u8], proof: &[u8], headers: &[Vec<u8>]) -> Decision {
        let p = &self.p;
        // Lose the funding reply. Each alternative has a separate bank and archive.
        let pin = p
            .find(&self.dir, observer::home(p), &self.approval)
            .unwrap();
        let dir = self.dir.join(if absence { "expired" } else { "delivered" });
        fs::create_dir(&dir).unwrap();
        for entry in fs::read_dir(&self.dir).unwrap() {
            let e = entry.unwrap();
            if e.file_type().unwrap().is_file() {
                fs::copy(e.path(), dir.join(e.file_name())).unwrap();
            }
        }
        let checkpoint = raw.try_into().unwrap();
        let mut evidence = Evidence {
            absence,
            checkpoint,
            witness: proof.to_vec(),
            certificate: p.certify_tip(&checkpoint, &self.keys.finalizer).unwrap(),
        };
        if !headers.is_empty() {
            assert!(p.plan(&dir, pin, observer::home(p), 15, &evidence).is_err());
            evidence = evidence.with_history(headers).unwrap();
            evidence.witness[24] ^= 1;
            assert!(p.plan(&dir, pin, observer::home(p), 15, &evidence).is_err());
            evidence.witness[24] ^= 1;
        }
        let plan = p.plan(&dir, pin, observer::home(p), 15, &evidence).unwrap();
        assert_eq!(plan.destination_root.is_none(), absence);
        assert!(p.recover(&dir, pin, observer::home(p)).is_err());
        Decision {
            dir,
            evidence,
            plan,
            pin,
        }
    }
    pub fn confirm(
        &self,
        d: Decision,
        terminal: &[u8],
        winner: Address,
        amount: u64,
        intent: [u8; 32],
    ) -> [u8; 32] {
        let p = &self.p;
        assert_eq!(d.plan.terminal, terminal);
        assert_eq!(d.plan.account, winner.to_bytes());
        assert_eq!(d.plan.amount, amount);
        let completed = Confirmed {
            proof: d.evidence,
            bank_receipt: p.acknowledge(d.pin, terminal, &self.keys.bank).unwrap(),
        };
        let id = p
            .settle(
                &d.dir,
                d.pin,
                observer::home(p),
                15,
                &completed,
                &self.keys.executor,
            )
            .unwrap();
        assert_eq!(
            id,
            p.settle(
                &d.dir,
                d.pin,
                observer::home(p),
                16,
                &completed,
                &self.keys.executor
            )
            .unwrap()
        );
        let mut w = WireWriter::new();
        w.raw(&d.pin.funding);
        w.raw(&d.pin.admission);
        w.raw(&id);
        w.raw(&p.kernel);
        w.u64(p.lair_id);
        let terms = Terms::decode(&self.approval[..376]).unwrap();
        assert_eq!(terms.intent_id(), intent);
        w.raw(&order_bytes(&p.lane, &p.order, &terms));
        w.raw(&p.code_hash);
        for k in [&p.owner, &p.bank, &p.finalizer, &p.executor] {
            w.raw(k);
        }
        w.u64(p.start);
        w.u64(p.expiry);
        for x in p.salt {
            w.u64(x);
        }
        let mut reader = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "origin_lair::cold_reader",
                "--ignored",
                "--nocapture",
            ])
            .env("DWW_COLD_AUTHORITY", &d.dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        reader.stdin.take().unwrap().write_all(&w.finish()).unwrap();
        let output = reader.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stdout)
        );
        let out = String::from_utf8(output.stdout).unwrap();
        let actual = out.lines().find_map(|s| s.strip_prefix("cold ")).unwrap();
        assert_eq!(origin_ipc::decode_hex(actual), terminal);
        eprintln!(
            "lair intent={} approval={} evidence={} terminal={} decision={} restored=true",
            origin_ipc::hex(&intent),
            self.approval.len(),
            completed.proof.witness.len(),
            terminal.len(),
            origin_ipc::hex(&id)
        );
        id
    }
}

#[test]
#[ignore = "subprocess of the signed named browser order"]
fn cold_reader() {
    let dir = PathBuf::from(std::env::var_os("DWW_COLD_AUTHORITY").unwrap());
    let mut bytes = Vec::new();
    std::io::stdin().take(8192).read_to_end(&mut bytes).unwrap();
    let mut r = WireReader::new(&bytes).unwrap();
    let pin = Pin {
        funding: r.arr().unwrap(),
        admission: r.arr().unwrap(),
    };
    let id = r.arr().unwrap();
    let kernel = r.arr().unwrap();
    let lair_id = r.u64().unwrap();
    let lane = SolanaFillLane {
        program: r.arr().unwrap(),
        genesis: r.arr().unwrap(),
        origin_pool: r.arr().unwrap(),
        chain_id: u64::from_be_bytes(r.arr().unwrap()),
        vault: r.arr().unwrap(),
        target_pool: r.arr().unwrap(),
        spine_scope: r.arr().unwrap(),
    };
    let order = SolanaOpenOrder {
        salt: r.arr().unwrap(),
    };
    let terms = Terms::decode(r.take(Terms::LEN).unwrap()).unwrap();
    let p = Policy {
        kernel,
        lair_id,
        lane,
        order,
        maker: terms.owner_root,
        code_hash: r.arr().unwrap(),
        owner: r.arr().unwrap(),
        bank: r.arr().unwrap(),
        finalizer: r.arr().unwrap(),
        executor: r.arr().unwrap(),
        start: r.u64().unwrap(),
        expiry: r.u64().unwrap(),
        salt: std::array::from_fn(|_| r.u64().unwrap()),
    };
    r.end().unwrap();
    let mut wrong = id;
    wrong[31] ^= 1;
    assert!(p
        .recover_at(&dir, pin, observer::home(&p), Some(wrong))
        .is_err());
    let out = p
        .recover_at(&dir, pin, observer::home(&p), Some(id))
        .unwrap();
    assert_eq!(out.intent, terms.intent_id());
    assert_eq!(
        out.original.request_port_commit48,
        terms.drglink_bus_commit48
    );
    assert_ne!(out.original.soon_id, out.confirmed.callback.soon_id);
    assert_eq!(out.receipt.eternal_burned, 1);
    println!("\ncold {}", origin_ipc::hex(&out.confirmed.terminal));
}
