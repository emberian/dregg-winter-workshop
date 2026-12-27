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
