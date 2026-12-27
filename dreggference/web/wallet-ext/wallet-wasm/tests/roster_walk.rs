// SPDX-License-Identifier: AGPL-3.0-or-later
//! The handoffs and header in a light package each require their own roster's stake.
use dsig_binfield::zoda::{commit_zoda, open_zoda_mle};
use dsig_binfield::{BinTranscript, GF2_64, TensorZodaPlan, ZodaSecurityTarget};
use dsig_solana_wire::bridge_vault::{Handoff, Header, cert_message, two_thirds_rule};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use ed25519_dalek::{Signer as _, SigningKey};
use solana2_wallet::engine::operator::{Certificate, Step, roster_root};
use solana2_wallet::light::{Package, leads_to, verify};

struct Roster {
    keys: Vec<SigningKey>,
    stakes: Vec<u64>,
}

impl Roster {
    fn new(ids: impl Iterator<Item = u8>, leader: u64) -> Self {
        let keys: Vec<_> = ids.map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let mut stakes = vec![1; keys.len()];
        stakes[0] = leader;
        Self { keys, stakes }
    }

    fn members(&self) -> Vec<[u8; 32]> {
        self.keys.iter().map(|k| k.verifying_key().to_bytes()).collect()
    }

    fn entry(&self, epoch: u64, prev_entry: [u8; 32]) -> Handoff {
        let n = self.keys.len() as u32;
        let f = (n - 1) / 3;
        Handoff {
            instance: [8; 32], epoch, prev_entry, prev_closing_batch: [epoch as u8; 32],
            members_root: roster_root(&self.members(), &self.stakes),
            committee_size: n, fault_bound: f, quorum: two_thirds_rule(n, f),
        }
    }

    fn sign(&self, msg: &[u8]) -> Certificate {
        // Seat 1 stays in every roster and never comes online.
        let signatures = self.keys.iter().enumerate().filter(|(i, _)| *i != 1)
            .map(|(i, k)| (i as u32, k.sign(msg).to_bytes())).collect();
        Certificate { members: self.members(), stakes: self.stakes.clone(), signatures }
    }
}

#[test]
fn three_epochs_follow_outgoing_stake_across_seat_changes() {
    // 26 exits, 27 and 28 join. Later only stake changes.
    let sets = [Roster::new(0..27, 13), Roster::new((0..26).chain(27..29), 15), Roster::new((0..26).chain(27..29), 3)];
    let anchor = sets[0].entry(0, [0; 32]);
    let mut at = anchor;
    let mut walk = vec![];
    for i in 1..=2 {
        let next = sets[i].entry(i as u64, at.digest(&H));
        walk.push(Step { next, closing: next.prev_closing_batch, cert: sets[i - 1].sign(&next.to_bytes()) });
        at = next;
    }
    let plan = TensorZodaPlan::for_word_table(8, 2, ZodaSecurityTarget::Das128).unwrap();
    let words: Vec<_> = (0..256).map(GF2_64).collect();
    let (com, state) = commit_zoda(&plan, &words).unwrap();
    let header = Header {
        instance: anchor.instance, epoch: at.epoch, seq: 41, prev_state: [1; 50], post_state: [2; 50],
        zoda: com.to_bytes(), inbox: 3, inbox_chain: [4; 32], exits_root: [5; 32], exits_total: 6,
        tip: dsig_solana_wire::samasika::Tip::GENESIS, trail: [7; 32],
    };
    let published = [9; 50];
    let mut t = BinTranscript::new(b"solana-squared/availability/v1");
    t.absorb_header(b"header", &header.to_bytes());
    t.absorb_header(b"published", &published);
    let col: Vec<_> = (0..plan.col_vars).map(|_| t.challenge_ext()).collect();
    let row: Vec<_> = (0..plan.row_vars).map(|_| t.challenge_ext()).collect();
    let (sample, _) = open_zoda_mle(&state, &row, &col, &mut t).unwrap();
    let cert = sets[2].sign(&cert_message(&header.digest(&H)));
    let p = Package { walk, header, cert, word_vars: 8, published, plan, sample };
    let a = anchor.to_bytes();
    let bytes = p.to_bytes();
    let seen = verify(&a, &bytes).unwrap();
    assert_eq!((seen.epoch.0, seen.handoffs, seen.signers), (2, 2, 27));
    let end = bytes.len() + 1 - Package { walk: vec![], ..p.clone() }.to_bytes().len();
    assert_eq!(leads_to(&a, &bytes[..end]).unwrap(), at);
    assert!(leads_to(&a, &bytes[..=end]).is_err());
    let reject = |change: &dyn Fn(&mut Package)| {
        let mut wrong = p.clone();
        change(&mut wrong);
        assert!(verify(&a, &wrong.to_bytes()).is_err());
    };
    for i in 0..2 {
        reject(&|p| p.walk[i].closing[0] ^= 1);
        reject(&|p| p.walk[i].cert.stakes[0] += 1);
        reject(&|p| p.walk[i].cert = sets[i + 1].sign(&p.walk[i].next.to_bytes()));
    }
    // Even all 26 other signatures give only 26 of 39 on the first handoff.
    reject(&|p| {
        let msg = p.walk[0].next.to_bytes();
        p.walk[0].cert.signatures[0] = (1, sets[0].keys[1].sign(&msg).to_bytes());
    });
    reject(&|p| p.cert = sets[1].sign(&cert_message(&p.header.digest(&H))));
}

/// Light client `Package::walk` follows stake-weighted certificates across dynamic committee growth
/// (`4 -> 7 -> 16 -> 28`, crossing the 27-seat QAx boundary) and shrink (`7 -> 5`), where passive
/// keyless stake receives `0` active voting weight (never signs) and `<= 2/3` key-ready stake is rejected.
#[test]
fn stake_weighted_walk_grows_4_to_7_to_16_to_28_and_shrinks_7_to_5_with_passive_stake() {
    struct StakedStage {
        keys: Vec<SigningKey>,
        stakes: Vec<u64>,
        /// Last seat models passive keyless stake: included in total stake, never signs.
        passive_idx: usize,
    }

    impl StakedStage {
        fn new(from: u8, n: usize, passive_stake: u64) -> Self {
            let keys: Vec<_> = (0..n).map(|i| SigningKey::from_bytes(&[from.wrapping_add(i as u8); 32])).collect();
            let mut stakes: Vec<u64> = (0..n).map(|i| 10 + (i as u64 % 4) * 5).collect();
            stakes[n - 1] = passive_stake;
            Self { keys, stakes, passive_idx: n - 1 }
        }

        fn members(&self) -> Vec<[u8; 32]> {
            self.keys.iter().map(|k| k.verifying_key().to_bytes()).collect()
        }

        fn entry(&self, epoch: u64, prev_entry: [u8; 32]) -> Handoff {
            let n = self.keys.len() as u32;
            let f = (n - 1) / 3;
            Handoff {
                instance: [0x42; 32],
                epoch,
                prev_entry,
                prev_closing_batch: [epoch as u8 + 1; 32],
                members_root: roster_root(&self.members(), &self.stakes),
                committee_size: n,
                fault_bound: f,
                quorum: two_thirds_rule(n, f),
            }
        }

        fn sign_active(&self, msg: &[u8], skip_extra: usize) -> Certificate {
            let signatures = self
                .keys
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != self.passive_idx && *i >= skip_extra)
                .map(|(i, k)| (i as u32, k.sign(msg).to_bytes()))
                .collect();
            Certificate { members: self.members(), stakes: self.stakes.clone(), signatures }
        }
    }

    // Sizes: 4 -> 7 -> 16 -> 28 -> 7 -> 5 (each with passive keyless stake < 1/3 so active > 2/3).
    let stages = [
        StakedStage::new(1, 4, 15),
        StakedStage::new(10, 7, 20),
        StakedStage::new(30, 16, 40),
        StakedStage::new(70, 28, 80),
        StakedStage::new(120, 7, 15),
        StakedStage::new(150, 5, 10),
    ];
    let anchor = stages[0].entry(0, [0; 32]);
    let mut at = anchor;
    let mut walk = Vec::new();
    for i in 1..stages.len() {
        let next = stages[i].entry(i as u64, at.digest(&H));
        walk.push(Step { next, closing: next.prev_closing_batch, cert: stages[i - 1].sign_active(&next.to_bytes(), 0) });
        at = next;
    }

    let plan = TensorZodaPlan::for_word_table(8, 2, ZodaSecurityTarget::Das128).unwrap();
    let words: Vec<_> = (0..256).map(GF2_64).collect();
    let (com, state) = commit_zoda(&plan, &words).unwrap();
    let header = Header {
        instance: anchor.instance,
        epoch: at.epoch,
        seq: 99,
        prev_state: [1; 50],
        post_state: [2; 50],
        zoda: com.to_bytes(),
        inbox: 3,
        inbox_chain: [4; 32],
        exits_root: [5; 32],
        exits_total: 6,
        tip: dsig_solana_wire::samasika::Tip::GENESIS,
        trail: [7; 32],
    };
    let published = [9; 50];
    let mut t = BinTranscript::new(b"solana-squared/availability/v1");
    t.absorb_header(b"header", &header.to_bytes());
    t.absorb_header(b"published", &published);
    let col: Vec<_> = (0..plan.col_vars).map(|_| t.challenge_ext()).collect();
    let row: Vec<_> = (0..plan.row_vars).map(|_| t.challenge_ext()).collect();
    let (sample, _) = open_zoda_mle(&state, &row, &col, &mut t).unwrap();
    let cert = stages.last().unwrap().sign_active(&cert_message(&header.digest(&H)), 0);
    let p = Package { walk, header, cert, word_vars: 8, published, plan, sample };
    let a = anchor.to_bytes();
    let bytes = p.to_bytes();
    let seen = verify(&a, &bytes).unwrap();
    assert_eq!((seen.epoch.0, seen.handoffs, seen.signers), (5, 5, 4));
    let end = bytes.len() + 1 - Package { walk: vec![], ..p.clone() }.to_bytes().len();
    let final_roster = leads_to(&a, &bytes[..end]).unwrap();
    assert_eq!((final_roster.committee_size, final_roster.fault_bound, final_roster.quorum), (5, 1, 4));

    // When passive keyless stake leaves <= 2/3 active stake (exact 2/3 on the 28-seat step!), verify MUST reject!
    let mut too_passive = StakedStage::new(70, 28, 0);
    for s in &mut too_passive.stakes {
        *s *= 2;
    }
    let active_sum: u64 = too_passive.stakes[..27].iter().sum();
    too_passive.stakes[27] = active_sum / 2; // exact 2/3 active, 1/3 passive -> NOT > 2/3!
    assert_eq!(3 * active_sum, 2 * (active_sum + too_passive.stakes[27]));
    let bad_anchor = too_passive.entry(0, [0; 32]);
    let bad_next = stages[4].entry(1, bad_anchor.digest(&H));
    let bad_step = Step {
        next: bad_next,
        closing: bad_next.prev_closing_batch,
        cert: too_passive.sign_active(&bad_next.to_bytes(), 0),
    };
    let mut bad_pkg = p.clone();
    bad_pkg.walk = vec![bad_step];
    bad_pkg.header.epoch = 1;
    bad_pkg.cert = stages[4].sign_active(&cert_message(&bad_pkg.header.digest(&H)), 0);
    assert!(verify(&bad_anchor.to_bytes(), &bad_pkg.to_bytes()).is_err());
}
