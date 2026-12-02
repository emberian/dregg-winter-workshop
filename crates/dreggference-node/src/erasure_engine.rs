// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Real 3-custodian `B61Ext5` SPDZ MAC + additive zero-share refresh + custodian-attested `1,072 B`
//! [`ErasureReceipt`] generator (`688 B` algebraic core + `prev_commits` state chain + 3 custodian
//! Ed25519 pubkeys + 3 strict Ed25519 signatures over `hfhss/plastic-memory/erasure-attest/v3`),
//! byte-exact with `dreggference-wire::erasure` and `hfhss::verifiable_unlearn`.
//!
//! Security scope (honest accounting):
//! - Proves live-state unlearning consistency across the 3-custodian mesh (no lazy custodian can
//!   retain the deleted episode in live shared weights without breaking the `B61Ext5` SPDZ MACs).
//! - Under 3-of-3 additive secret sharing, if at least 1 custodian honestly deletes its share and
//!   refreshes `rho`, the deleted episode is information-theoretically unrecoverable even if the
//!   other 2 custodians snapshotted their RAM.

use std::collections::BTreeMap;

use dreggference_wire::erasure::{
    erasure_transcript_tag, settled_commits_root, ErasureReceipt, DS_COMMIT,
};
use dreggference_wire::fp::{reduce128, Ext5, Fp, P};
use dreggference_wire::keccak::{FieldStream, TurboShake256};
use solana_keypair::Keypair;

use crate::crypto::keypair_to_signing_key;

const DS_REFRESH: u8 = 0x24;
const DS_CHALLENGE: u8 = 0x25;

/// Fast-weight vector dimension (compact rank-1 custody).
pub const EPISODE_DIM: usize = 32;

/// Multiplication in `B61Ext5 = F_p61[X] / (X^5 - X - 5)`, matching `hfhss::field::Ext5::mul`.
pub fn ext5_mul(a: Ext5, b: Ext5) -> Ext5 {
    let mut c = [0u128; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] += (a.0[i] * b.0[j]).value() as u128;
        }
    }
    let f = [
        c[0] + 5 * c[5],
        c[1] + c[5] + 5 * c[6],
        c[2] + c[6] + 5 * c[7],
        c[3] + c[7] + 5 * c[8],
        c[4] + c[8],
    ];
    Ext5([
        Fp::from_canonical(reduce128(f[0])).unwrap(),
        Fp::from_canonical(reduce128(f[1])).unwrap(),
        Fp::from_canonical(reduce128(f[2])).unwrap(),
        Fp::from_canonical(reduce128(f[3])).unwrap(),
        Fp::from_canonical(reduce128(f[4])).unwrap(),
    ])
}

/// Scale `Ext5` by a scalar `Fp`.
pub fn ext5_scale(a: Ext5, s: Fp) -> Ext5 {
    Ext5([
        a.0[0] * s,
        a.0[1] * s,
        a.0[2] * s,
        a.0[3] * s,
        a.0[4] * s,
    ])
}

fn sample_fp(stream: &mut FieldStream) -> Fp {
    loop {
        let mut raw = [0u8; 8];
        for b in &mut raw {
            *b = stream.next_byte();
        }
        let v = u64::from_le_bytes(raw) & ((1u64 << 61) - 1);
        if v < P {
            return Fp::from_canonical(v).unwrap();
        }
    }
}

fn sample_ext5(stream: &mut FieldStream) -> Ext5 {
    Ext5([
        sample_fp(stream),
        sample_fp(stream),
        sample_fp(stream),
        sample_fp(stream),
        sample_fp(stream),
    ])
}

fn x_pow(j: usize) -> Ext5 {
    let mut arr = [Fp::ZERO; 5];
    arr[j] = Fp::ONE;
    Ext5(arr)
}

#[derive(Clone, Debug)]
struct AuthVec {
    v: Vec<Fp>,
    m: Vec<Ext5>,
}

impl AuthVec {
    fn zeros(n: usize) -> Self {
        Self {
            v: vec![Fp::ZERO; n],
            m: vec![Ext5::ZERO; n],
        }
    }

    fn add_assign(&mut self, other: &Self) {
        for k in 0..self.v.len() {
            self.v[k] += other.v[k];
            self.m[k] = self.m[k] + other.m[k];
        }
    }

    fn sub_assign(&mut self, other: &Self) {
        for k in 0..self.v.len() {
            self.v[k] -= other.v[k];
            self.m[k] = self.m[k] - other.m[k];
        }
    }

    fn sub(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.sub_assign(other);
        out
    }
}

#[derive(Clone, Debug)]
struct CustodianRealmShare {
    alpha_share: Ext5,
    agg_u: AuthVec,
    agg_v: AuthVec,
    table: BTreeMap<u64, (AuthVec, AuthVec)>,
}

impl CustodianRealmShare {
    fn state_commit(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(DS_COMMIT);
        h.absorb(b"dreggference/custody-state/v1")
            .absorb_u64(self.table.len() as u64);
        for v in &self.agg_u.v {
            h.absorb(&v.to_bytes());
        }
        for v in &self.agg_v.v {
            h.absorb(&v.to_bytes());
        }
        for (&eid, (u, v)) in &self.table {
            h.absorb_u64(eid);
            for x in &u.v {
                h.absorb(&x.to_bytes());
            }
            for x in &v.v {
                h.absorb(&x.to_bytes());
            }
        }
        h.digest32()
    }
}

/// Optional fault injection for adversarial erasure tests (never enabled in honest daemons).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErasureFault {
    Honest,
    /// Custodian `party` skips subtracting the erased episode from `(agg_u, agg_v)` (breaks delta relation).
    LazyRevocation(usize),
}

/// Deterministic 3-custodian secret-shared custody realm capable of ingesting episodes,
/// anchoring `settled_commits_root(prev_commits)` into `PromptJob::settled_root`, and
/// emitting genuine, SPDZ-MAC-checked, Ed25519-attested `1,072 B` [`ErasureReceipt`] proofs.
#[derive(Clone, Debug)]
pub struct ThreeCustodianRealm {
    pub realm: u64,
    alpha_total: Ext5,
    parties: [CustodianRealmShare; 3],
    rng_counter: u64,
    master_seed: [u8; 32],
}

impl ThreeCustodianRealm {
    pub fn new(realm: u64, committee: &[[u8; 32]; 3], seed: [u8; 32]) -> Self {
        let mut xof = TurboShake256::new(DS_CHALLENGE);
        xof.absorb(b"dreggference/realm-init/v1")
            .absorb_u64(realm)
            .absorb(&seed);
        for pk in committee {
            xof.absorb(pk);
        }
        let mut st = xof.reader();
        let a0 = sample_ext5(&mut st);
        let a1 = sample_ext5(&mut st);
        let a2 = sample_ext5(&mut st);
        let alpha_total = a0 + a1 + a2;
        let parties = [a0, a1, a2].map(|alpha_share| CustodianRealmShare {
            alpha_share,
            agg_u: AuthVec::zeros(EPISODE_DIM),
            agg_v: AuthVec::zeros(EPISODE_DIM),
            table: BTreeMap::new(),
        });
        Self {
            realm,
            alpha_total,
            parties,
            rng_counter: 0,
            master_seed: seed,
        }
    }

    fn next_stream(&mut self, tag: &[u8]) -> FieldStream {
        let ctr = self.rng_counter;
        self.rng_counter += 1;
        let mut h = TurboShake256::new(DS_CHALLENGE);
        h.absorb(tag)
            .absorb_u64(self.realm)
            .absorb_u64(ctr)
            .absorb(&self.master_seed);
        h.reader()
    }

    fn share_auth_vec(&mut self, plain: &[Fp]) -> [AuthVec; 3] {
        let mut st = self.next_stream(b"dreggference/share-vec/v1");
        let n = plain.len();
        let mut out = [AuthVec::zeros(n), AuthVec::zeros(n), AuthVec::zeros(n)];
        for k in 0..n {
            let v0 = sample_fp(&mut st);
            let v1 = sample_fp(&mut st);
            let v2 = plain[k] - v0 - v1;
            let mac_tot = ext5_scale(self.alpha_total, plain[k]);
            let m0 = sample_ext5(&mut st);
            let m1 = sample_ext5(&mut st);
            let m2 = mac_tot - m0 - m1;
            out[0].v[k] = v0;
            out[1].v[k] = v1;
            out[2].v[k] = v2;
            out[0].m[k] = m0;
            out[1].m[k] = m1;
            out[2].m[k] = m2;
        }
        out
    }

    /// Return the current 3 custodian state commitments prior to erasure (for `prev_commits` chaining).
    pub fn current_commits(&self) -> [[u8; 32]; 3] {
        [
            self.parties[0].state_commit(),
            self.parties[1].state_commit(),
            self.parties[2].state_commit(),
        ]
    }

    /// Canonical `settled_root` anchoring the current 3 custodian commitments on-chain.
    pub fn settled_root(&self) -> [u8; 32] {
        settled_commits_root(&self.current_commits())
    }

    /// Deterministically derive the pre-erasure 3-custodian custody realm for an `Optimistic` job,
    /// binding `(job_id, committee, prompt_bytes, worker_root)` and ingesting episode `job_id`
    /// plus a context episode `job_id + 1`.
    pub fn for_job(
        job_id: u64,
        committee: &[[u8; 32]; 3],
        prompt_bytes: &[u8],
        worker_root: &[u8; 32],
    ) -> Self {
        let mut h = TurboShake256::new(DS_COMMIT);
        h.absorb(b"dreggference/job-custody-realm/v1")
            .absorb_u64(job_id)
            .absorb(worker_root)
            .absorb(prompt_bytes);
        let mut realm = Self::new(0, committee, h.digest32());
        let mut ep_payload = Vec::with_capacity(32 + prompt_bytes.len());
        ep_payload.extend_from_slice(worker_root);
        ep_payload.extend_from_slice(prompt_bytes);
        realm.ingest_episode(job_id, &ep_payload);
        realm.ingest_episode(job_id.wrapping_add(1), worker_root);
        realm
    }

    /// Update the realm identifier used in Fiat-Shamir transcripts during [`Self::revoke_episode`]
    /// without altering the anchored pre-erasure `current_commits()`.
    pub fn set_realm_id(&mut self, realm_id: u64) {
        self.realm = realm_id;
    }

    /// Ingest an episode derived from prompt/response transcript bytes into 3-of-3 secret-shared custody.
    pub fn ingest_episode(&mut self, episode_id: u64, payload: &[u8]) {
        let mut h = TurboShake256::new(DS_COMMIT);
        h.absorb(b"dreggference/episode-factors/v1")
            .absorb_u64(self.realm)
            .absorb_u64(episode_id)
            .absorb(payload);
        let mut st = h.reader();
        let u_plain: Vec<Fp> = (0..EPISODE_DIM).map(|_| sample_fp(&mut st)).collect();
        let v_plain: Vec<Fp> = (0..EPISODE_DIM).map(|_| sample_fp(&mut st)).collect();
        let u_shares = self.share_auth_vec(&u_plain);
        let v_shares = self.share_auth_vec(&v_plain);
        for i in 0..3 {
            self.parties[i].agg_u.add_assign(&u_shares[i]);
            self.parties[i].agg_v.add_assign(&v_shares[i]);
            self.parties[i]
                .table
                .insert(episode_id, (u_shares[i].clone(), v_shares[i].clone()));
        }
    }

    /// Erase `target_episode` across the 3-custodian mesh, refresh all remaining shares with
    /// pairwise zero-sum masks `rho_i`, run the live-state `B61Ext5` SPDZ MAC check, and emit
    /// an [`ErasureReceipt`] (unattested core + `prev_commits` populated; call
    /// [`Self::revoke_episode_attested`] or [`ErasureReceipt::attest_with_signing_keys`] to
    /// attach all 3 strict Ed25519 custodian attestations).
    pub fn revoke_episode(
        &mut self,
        target_episode: u64,
        fault: ErasureFault,
    ) -> Result<ErasureReceipt, &'static str> {
        if !self.parties[0].table.contains_key(&target_episode) {
            return Err("unknown target episode");
        }
        let prev_commits = self.current_commits();

        let mut seed_st = self.next_stream(b"dreggference/revoke-seeds/v1");
        let mut own_seeds = [[0u8; 32]; 3];
        for s in &mut own_seeds {
            for b in s.iter_mut() {
                *b = seed_st.next_byte();
            }
        }

        let refresh_vec = |seed: &[u8; 32], label: u64| -> AuthVec {
            let mut h = TurboShake256::new(DS_REFRESH);
            h.absorb(seed)
                .absorb(b"hfhss/plastic-memory/refresh/v2")
                .absorb_u64(label);
            let mut st = h.reader();
            AuthVec {
                v: (0..EPISODE_DIM).map(|_| sample_fp(&mut st)).collect(),
                m: (0..EPISODE_DIM).map(|_| sample_ext5(&mut st)).collect(),
            }
        };

        let mut val_deltas: [Vec<Fp>; 3] = Default::default();
        let mut mac_deltas: [Vec<Ext5>; 3] = Default::default();
        let mut commits = [[0u8; 32]; 3];

        for i in 0..3 {
            let own = &own_seeds[i];
            let prev = &own_seeds[(i + 2) % 3];
            let zero_share = |label: u64| -> AuthVec { refresh_vec(own, label).sub(&refresh_vec(prev, label)) };

            let (tgt_u, tgt_v) = self.parties[i].table.remove(&target_episode).unwrap();
            let agg_u_old = self.parties[i].agg_u.clone();
            let agg_v_old = self.parties[i].agg_v.clone();
            let table_old = self.parties[i].table.clone();

            let rho_au = zero_share(u64::MAX);
            let rho_av = zero_share(u64::MAX - 1);

            let is_lazy = fault == ErasureFault::LazyRevocation(i);
            if !is_lazy {
                self.parties[i].agg_u.sub_assign(&tgt_u);
                self.parties[i].agg_v.sub_assign(&tgt_v);
            }
            self.parties[i].agg_u.add_assign(&rho_au);
            self.parties[i].agg_v.add_assign(&rho_av);

            for (&eid, (ep_u, ep_v)) in self.parties[i].table.iter_mut() {
                let ru = zero_share(2 * eid);
                let rv = zero_share(2 * eid + 1);
                ep_u.add_assign(&ru);
                ep_v.add_assign(&rv);
            }

            let mut vd = Vec::new();
            let mut md = Vec::new();
            for k in 0..EPISODE_DIM {
                vd.push(self.parties[i].agg_u.v[k] - agg_u_old.v[k] + tgt_u.v[k]);
                md.push(self.parties[i].agg_u.m[k] - agg_u_old.m[k] + tgt_u.m[k]);
            }
            for k in 0..EPISODE_DIM {
                vd.push(self.parties[i].agg_v.v[k] - agg_v_old.v[k] + tgt_v.v[k]);
                md.push(self.parties[i].agg_v.m[k] - agg_v_old.m[k] + tgt_v.m[k]);
            }
            for (eid, (cur_u, cur_v)) in &self.parties[i].table {
                let (old_u, old_v) = &table_old[eid];
                for k in 0..EPISODE_DIM {
                    vd.push(cur_u.v[k] - old_u.v[k]);
                    md.push(cur_u.m[k] - old_u.m[k]);
                }
                for k in 0..EPISODE_DIM {
                    vd.push(cur_v.v[k] - old_v.v[k]);
                    md.push(cur_v.m[k] - old_v.m[k]);
                }
            }
            val_deltas[i] = vd;
            mac_deltas[i] = md;
            commits[i] = self.parties[i].state_commit();
        }

        let mut mask_st = self.next_stream(b"dreggference/state-mask/v1");
        let mask_plain: Vec<Fp> = (0..5).map(|_| sample_fp(&mut mask_st)).collect();
        let mask_shares = self.share_auth_vec(&mask_plain);

        let mut pi = [[Ext5::ZERO; 4]; 3];
        let mut mac_acc = [Ext5::ZERO; 3];
        let mut y_total = Ext5::ZERO;

        for i in 0..3 {
            let mut tr = TurboShake256::new(DS_CHALLENGE);
            tr.absorb(b"hfhss/plastic-memory/erasure/v2")
                .absorb_u64(self.realm)
                .absorb_u64(target_episode);
            for c in &commits {
                tr.absorb(c);
            }
            let mut chi = tr.reader();
            let mut pi_val = Ext5::ZERO;
            let mut pi_mac = Ext5::ZERO;
            for (&dv, &dm) in val_deltas[i].iter().zip(&mac_deltas[i]) {
                let c = sample_ext5(&mut chi);
                pi_val = pi_val + ext5_scale(c, dv);
                pi_mac = pi_mac + ext5_mul(c, dm);
            }

            let mut ch_h = TurboShake256::new(DS_CHALLENGE);
            ch_h.absorb(b"hfhss/plastic-memory/erasure/v2")
                .absorb_u64(self.realm)
                .absorb_u64(target_episode);
            for c in &commits {
                ch_h.absorb(c);
            }
            ch_h.absorb_u64(0x5747);
            let mut ch = ch_h.reader();

            let mut y_i = Ext5([
                mask_shares[i].v[0],
                mask_shares[i].v[1],
                mask_shares[i].v[2],
                mask_shares[i].v[3],
                mask_shares[i].v[4],
            ]);
            let mut mac_i = Ext5::ZERO;
            for j in 0..5 {
                mac_i = mac_i + ext5_mul(x_pow(j), mask_shares[i].m[j]);
            }
            for vec in [&self.parties[i].agg_u, &self.parties[i].agg_v]
                .into_iter()
                .chain(self.parties[i].table.values().flat_map(|(u, v)| [u, v]))
            {
                for k in 0..vec.v.len() {
                    let c = sample_ext5(&mut ch);
                    y_i = y_i + ext5_scale(c, vec.v[k]);
                    mac_i = mac_i + ext5_mul(c, vec.m[k]);
                }
            }

            pi[i][0] = pi_val;
            pi[i][1] = pi_mac;
            pi[i][2] = y_i;
            mac_acc[i] = mac_i;
            y_total = y_total + y_i;
        }

        for i in 0..3 {
            pi[i][3] = mac_acc[i] - ext5_mul(self.parties[i].alpha_share, y_total);
        }

        let transcript_tags = [
            erasure_transcript_tag(0, self.realm, target_episode, &commits, &pi),
            erasure_transcript_tag(1, self.realm, target_episode, &commits, &pi),
            erasure_transcript_tag(2, self.realm, target_episode, &commits, &pi),
        ];

        Ok(ErasureReceipt {
            realm: self.realm,
            target: target_episode,
            prev_commits,
            commits,
            pi,
            transcript_tags,
            custodian_pks: [[0u8; 32]; 3],
            signatures: [[0u8; 64]; 3],
        })
    }

    /// Erase `target_episode` and produce a full `1,072 B` custodian-attested [`ErasureReceipt`]
    /// signed by all 3 committee Ed25519 keypairs over `ERASURE_ATTEST_DOMAIN`, chained to
    /// `prev_commits`.
    pub fn revoke_episode_attested(
        &mut self,
        target_episode: u64,
        custodian_keypairs: &[&Keypair; 3],
        fault: ErasureFault,
    ) -> Result<ErasureReceipt, &'static str> {
        let receipt = self.revoke_episode(target_episode, fault)?;
        let prev_commits = receipt.prev_commits;
        let sk0 = keypair_to_signing_key(custodian_keypairs[0]);
        let sk1 = keypair_to_signing_key(custodian_keypairs[1]);
        let sk2 = keypair_to_signing_key(custodian_keypairs[2]);
        Ok(receipt.attest_with_signing_keys(prev_commits, &[&sk0, &sk1, &sk2]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::erasure::{
        ErasureReject, ERASURE_RECEIPT_BYTES, ERASURE_RECEIPT_CORE_BYTES,
    };

    #[test]
    fn attested_1072b_erasure_receipt_verifies_and_rejects_lazy_or_forged() {
        let c0 = Keypair::new();
        let c1 = Keypair::new();
        let c2 = Keypair::new();
        let committee: [[u8; 32]; 3] = [
            c0.to_bytes()[32..64].try_into().unwrap(),
            c1.to_bytes()[32..64].try_into().unwrap(),
            c2.to_bytes()[32..64].try_into().unwrap(),
        ];
        let mut realm = ThreeCustodianRealm::new(42, &committee, [0x5A; 32]);
        realm.ingest_episode(1, b"episode-one-context");
        realm.ingest_episode(7, b"episode-seven-sensitive-secret");
        realm.ingest_episode(9, b"episode-nine-context");
        let prev_commits = realm.current_commits();

        let receipt = realm
            .revoke_episode_attested(7, &[&c0, &c1, &c2], ErasureFault::Honest)
            .unwrap();
        assert_eq!(receipt.to_core_bytes().len(), ERASURE_RECEIPT_CORE_BYTES);
        let bytes = receipt.to_bytes();
        assert_eq!(bytes.len(), ERASURE_RECEIPT_BYTES);
        assert_eq!(bytes.len(), 1_072);
        ErasureReceipt::verify_bytes(&bytes, &committee, &prev_commits)
            .expect("honest 1,072 B attested erasure receipt must verify");

        // Wrong prev_commits MUST fail!
        let mut wrong_prev = prev_commits;
        wrong_prev[0][0] ^= 0x01;
        assert_eq!(
            receipt.verify(&committee, &wrong_prev),
            Err(ErasureReject::PrevCommitMismatch)
        );

        // Rogue signature MUST fail!
        let rogue = Keypair::new();
        let mut forged = receipt.clone();
        let msg = forged.attestation_digest();
        let rogue_sk = keypair_to_signing_key(&rogue);
        use ed25519_dalek::Signer as _;
        forged.signatures[2] = rogue_sk.sign(&msg).to_bytes();
        assert_eq!(
            forged.verify(&committee, &prev_commits),
            Err(ErasureReject::InvalidSignature)
        );

        // Lazy custodian skips subtracting episode 9 -> MUST fail ValueRelation!
        let prev9 = realm.current_commits();
        let bad_receipt = realm
            .revoke_episode_attested(9, &[&c0, &c1, &c2], ErasureFault::LazyRevocation(1))
            .unwrap();
        assert_eq!(
            bad_receipt.verify(&committee, &prev9),
            Err(ErasureReject::ValueRelation)
        );
    }
}
