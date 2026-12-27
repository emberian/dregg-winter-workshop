//! Reference settlement for a fixed four-step capability service. Each child
//! exits before the next starts. The host reconstructs both public boundaries
//! from the funded request. This checks two complete proofs, without recursion.
use super::*;
use crate::dag_pcd::{
    megacircuit_shard_settled_root, MegacircuitShardProof, MegacircuitSharder as Sharder,
    ShardBackendProof, ShardCapability, StitchedMegacircuitProof,
};
use crate::sem_vm::{SemOutcome, SemVmStatement, SemVmZkProof};
use dsig_binfield::BinZkProfile;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const MARK: &[u8] = b"DRGSHARD01";
const INPUT: ShardCapability = ShardCapability {
    cap_id: 43,
    state_val: 11,
};

fn environment(port: &Digest48, scope: &[u8; 32]) -> Digest48 {
    let mut root = [0; 48];
    turboshake256(
        &[b"DRG/test/four-step/v1".as_slice(), scope, port].concat(),
        DOMAIN_NFT_STATE,
        &mut root,
    );
    root
}

fn response(cap: ShardCapability, request: &Digest48) -> Digest48 {
    let mut out = [0; 48];
    turboshake256(
        &[
            b"DRG/test/result/v1".as_slice(),
            request,
            &cap.cap_id.to_le_bytes(),
            &cap.state_val.to_le_bytes(),
        ]
        .concat(),
        DOMAIN_NFT_STATE,
        &mut out,
    );
    out
}

fn word(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}

fn subprocess(role: &str) -> std::process::Child {
    let child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "anchor_powercall::stitched::funded_stitched_service",
            "--nocapture",
        ])
        .env("DRG_SHARD_TEST_WORKER", role)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
}

// Independent consumer of the host-selected environment and both worker
// outputs. EOF is part of the fixed two-shard frame.
fn verify_from_pipe() {
    use std::io::Read;
    let mut pipe = std::io::stdin().lock();
    let mut env = [0; 48];
    pipe.read_exact(&mut env).unwrap();
    let (plan, end) = Sharder::partition_continuations(env, &[INPUT], 4, 1).unwrap();
    let mut shards = vec![];
    for spec in plan {
        let mut wire = [0; 32];
        pipe.read_exact(&mut wire).unwrap();
        assert_eq!(word(&wire), spec.egress[0].state_val);
        let n = usize::try_from(word(&wire[24..])).unwrap();
        assert!(n <= 2 * 1024 * 1024);
        let mut body = vec![0; n];
        pipe.read_exact(&mut body).unwrap();
        let proof = SemVmZkProof::from_bytes(&body).unwrap();
        eprintln!("worker={} proof_bytes={n}", spec.shard_index);
        let statement = SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            fuel_limit: 1 << 24,
            pre_root: [0; 4],
            ret0: word(&wire[8..]),
            fuel_out: word(&wire[16..]),
            outcome: SemOutcome::Ok,
            settled_root: megacircuit_shard_settled_root(
                spec.shard_index,
                &spec.ingress,
                &spec.egress,
                &env,
            ),
            args: Vec::new(),
            outs: Vec::new(),
        };
        shards.push(MegacircuitShardProof {
            shard_index: spec.shard_index,
            env_root: env,
            ingress: spec.ingress,
            egress: spec.egress,
            statement,
            backend: ShardBackendProof::HidingZk {
                profile: PROFILE,
                proof,
            },
        });
    }
    assert_eq!(pipe.read(&mut [0]).unwrap(), 0);
    let stitched = StitchedMegacircuitProof {
        env_root: env,
        external_ingress: vec![INPUT],
        external_egress: end,
        shards,
        tree_fold_levels: vec![],
    };
    Sharder::verify_stitched_with_policy(&env, Some(PROFILE), None, &stitched).unwrap();
    std::io::stdout()
        .write_all(b"DRG-VERIFIED-SERVICE")
        .unwrap();
}

#[test]
fn funded_stitched_service() {
    if let Ok(worker) = std::env::var("DRG_SHARD_TEST_WORKER") {
        use std::io::Read;
        if worker == "verify" {
            return verify_from_pipe();
        }
        let index: usize = worker.parse().unwrap();
        let mut input = [0; 56];
        std::io::stdin().read_exact(&mut input).unwrap();
        let env: Digest48 = input[..48].try_into().unwrap();
        let start = ShardCapability {
            state_val: word(&input[48..]),
            ..INPUT
        };
        let (mut spec, end) = Sharder::partition_continuations(env, &[start], 2, 1).unwrap();
        assert_eq!(spec.len(), 1);
        spec[0].shard_index = index;
        let mut bundle = Sharder::prove_shards_hiding_zk(
            env,
            vec![start],
            end.clone(),
            &spec,
            PROFILE,
            [index as u8; 32],
        )
        .unwrap();
        let child = bundle.shards.pop().unwrap();
        let ShardBackendProof::HidingZk { proof, .. } = child.backend else {
            unreachable!()
        };
        let bytes = proof.to_bytes();
        let mut stdout = std::io::stdout().lock();
        stdout.write_all(MARK).unwrap();
        for v in [
            end[0].state_val,
            child.statement.ret0,
            child.statement.fuel_out,
            bytes.len() as u64,
        ] {
            stdout.write_all(&v.to_le_bytes()).unwrap();
        }
        stdout.write_all(&bytes).unwrap();
        return;
    }

    let scope = [0xbb; 32];
    let mut portal = AnchorPortalHost::new(scope, 10, 6, true).unwrap();
    let caller = [1; 32];
    let beneficiary = [2; 32];
    portal.credit_caller_balance(caller, 1, 800).unwrap();
    let request = AsyncPowercallRequest {
        caller,
        target_cell_or_class: beneficiary,
        method_tag: [3; 32],
        payload: b"cap43/start11/steps4".to_vec(),
        attached_asset: 1,
        attached_amount: 400,
        return_asset: 1,
        min_return_floor: 0,
        expiry_era: 25,
        callback_target: caller,
        bus_salt: [1, 2, 3, 4],
    };
    let job = portal.powercall_send_async(request.clone()).unwrap();
    let other = portal.powercall_send_async(request).unwrap();
    let env = environment(&job.request_port_commit48, &scope);
    let (plan, end) = Sharder::partition_continuations(env, &[INPUT], 4, 1).unwrap();
    assert_eq!(plan.len(), 2);
    let mut state = INPUT.state_val;
    let mut receipts = Vec::new();
    for spec in plan {
        let mut child = subprocess(&spec.shard_index.to_string());
        child
            .stdin
            .take()
            .unwrap()
            .write_all(&[env.as_slice(), &state.to_le_bytes()].concat())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success());
        let pos = output
            .stdout
            .windows(MARK.len())
            .position(|s| s == MARK)
            .unwrap()
            + MARK.len();
        let wire = &output.stdout[pos..];
        state = word(wire);
        assert_eq!(state, spec.egress[0].state_val);
        let n = word(&wire[24..]) as usize;
        receipts.extend_from_slice(&wire[..32 + n]);
    }
    let result = response(end[0], &job.request_port_commit48);
    let check = |_, req: &Digest48, resp: &Digest48, value| {
        let expected = environment(req, &scope);
        if expected != env || value != 0 || *resp != result {
            return false;
        }
        let mut verifier = subprocess("verify");
        {
            let mut pipe = verifier.stdin.take().unwrap();
            pipe.write_all(&expected).unwrap();
            pipe.write_all(&receipts).unwrap();
        }
        let output = verifier.wait_with_output().unwrap();
        let ack = b"DRG-VERIFIED-SERVICE";
        output.status.success() && output.stdout.windows(ack.len()).any(|w| w == ack)
    };
    assert!(portal
        .fulfill_powercall(other.soon_id, 0, result, check)
        .is_err());
    assert!(portal
        .fulfill_powercall(job.soon_id, 1, result, check)
        .is_err());
    assert!(portal
        .fulfill_powercall(job.soon_id, 0, [9; 48], check)
        .is_err());
    assert_eq!(portal.caller_balance(&beneficiary, 1), 0);
    portal
        .fulfill_powercall(job.soon_id, 0, result, check)
        .unwrap();
    assert!(portal
        .fulfill_powercall(job.soon_id, 0, result, check)
        .is_err());
    assert_eq!(portal.caller_balance(&beneficiary, 1), 400);
    assert_eq!(portal.advance_era(25).unwrap().len(), 1);
    assert_eq!(portal.caller_balance(&caller, 1), 400);
}
