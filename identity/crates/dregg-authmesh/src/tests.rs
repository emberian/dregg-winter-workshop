//! What the linked decisions answer through this crate's types, one argument position at a
//! time, and what the verifier makes of whole presentations.

#[allow(unused_imports)]
use crate::prelude::*;
use crate::*;

const ROOT: PrincipalId = 1;
const ALICE: PrincipalId = 2;
const BOB: PrincipalId = 3;
const NOTARY: PrincipalId = 9;
const VAULT: BushelId = 70;
const READ: u32 = 0;
const ROTATE: u32 = 1;
const UNSEAL: u32 = 5;
const HOST: HostId = [7; 32];

fn keys() -> MacKeyring {
    let mut k = MacKeyring::new();
    for p in [ROOT, ALICE, BOB, NOTARY] {
        k.enroll(p, [p as u8; 32]);
    }
    k
}

fn tag(k: &MacKeyring, p: PrincipalId, m: &Digest50) -> Vec<u8> {
    k.tag(p, &host_bound_message(&HOST, m)).unwrap()
}

fn grant(holder: PrincipalId) -> AuthGrant {
    AuthGrant { root: ROOT, holder, scope: GrantScope::Bushel(VAULT), ops_mask: 0b11, offset: 100, cap: 50, expiry_era: 40, caveats: vec![] }
}

fn link(k: &MacKeyring, parent: &AuthGrant, child: AuthGrant) -> DelegationLink {
    let tag = tag(k, parent.holder, &link_message(parent, &child));
    DelegationLink { grant: child, tag }
}

struct Call {
    caller: PrincipalId,
    target: Target,
    action: Digest50,
    authority: CallAuthority<core::convert::Infallible>,
    evidence: CallEvidence,
}

impl Call {
    fn authorize(&self, k: &MacKeyring, standing: &ConsumedDischarges, era: u64) -> Result<AuthCtx, AuthFailure> {
        let p =
            Presentation { caller: self.caller, root: ROOT, target: self.target, action: self.action, authority: &self.authority, evidence: &self.evidence };
        let m = p.message();
        Verifier { auth: k, host_id: &HOST }.authorize(standing, &p, &m, &tag(k, self.caller, &m), era)
    }
}

fn two_hops(k: &MacKeyring, leaf: AuthGrant) -> CallAuthority<core::convert::Infallible> {
    let own = AuthGrant::own(ROOT);
    let mid = grant(ALICE);
    CallAuthority::Chain(vec![link(k, &own, mid.clone()), link(k, &mid, leaf)])
}

#[test]
fn each_field_of_a_grant_is_compared_with_the_same_field_of_its_parent() {
    let parent = AuthGrant { caveats: vec![ThirdPartyCaveat { verifier: NOTARY, caveat_id: 4 }], ..grant(ALICE) };
    let child = AuthGrant { holder: BOB, scope: GrantScope::Object(VAULT, ObjectName::index(8)), ops_mask: 0b01, offset: 110, cap: 30, expiry_era: 30, ..parent.clone() };
    assert!(child.attenuates(&parent));
    assert!(parent.attenuates(&parent));
    let wider: [(&str, AuthGrant); 9] = [
        ("root", AuthGrant { root: 5, ..child.clone() }),
        ("bushel", AuthGrant { scope: GrantScope::Object(VAULT + 1, ObjectName::index(8)), ..child.clone() }),
        ("scope", AuthGrant { scope: GrantScope::Any, ..child.clone() }),
        ("mask", AuthGrant { ops_mask: 0b101, ..child.clone() }),
        ("offset below", AuthGrant { offset: 99, ..child.clone() }),
        ("end above", AuthGrant { cap: 41, ..child.clone() }),
        ("wraps", AuthGrant { offset: u64::MAX, cap: 2, ..child.clone() }),
        ("expiry", AuthGrant { expiry_era: 41, ..child.clone() }),
        ("caveat dropped", AuthGrant { caveats: vec![], ..child.clone() }),
    ];
    for (what, g) in wider {
        assert!(!g.attenuates(&parent), "{what}");
    }
    // The boundary cases that do attenuate: the whole slice, the same expiry.
    assert!(AuthGrant { offset: 100, cap: 50, expiry_era: 40, ..child.clone() }.attenuates(&parent));
    assert_eq!(AuthGrant { offset: u64::MAX, cap: 1, ..child.clone() }.slice_end(), None);
    assert_eq!(child.slice_end(), Some(140));
}

#[test]
fn scopes_cover_and_narrow_by_bushel_then_instance() {
    use GrantScope::*;
    let (t, o) = (Target::index, |b, i| Object(b, ObjectName::index(i)));
    assert!(Any.covers(t(1, 2)) && Bushel(1).covers(t(1, 2)) && o(1, 2).covers(t(1, 2)));
    assert!(!Bushel(2).covers(t(1, 2)) && !o(1, 3).covers(t(1, 2)) && !o(2, 2).covers(t(1, 2)));
    // Words in the other order would make `Object(2, 1)` cover `(1, 2)`.
    assert!(!o(2, 1).covers(t(1, 2)));
    assert!(o(1, 2).narrows(&Bushel(1)) && Bushel(1).narrows(&Any) && o(1, 2).narrows(&o(1, 2)));
    assert!(!Bushel(1).narrows(&o(1, 2)) && !Any.narrows(&Bushel(1)) && !o(1, 2).narrows(&Bushel(2)));
    assert!(!o(1, 2).narrows(&o(1, 3)) && !o(1, 2).narrows(&o(2, 2)));
}

#[test]
fn every_byte_of_an_object_name_is_compared() {
    let name = ObjectName::from_bytes(&[0xa5; OBJECT_NAME_LEN]).unwrap();
    let scope = GrantScope::Object(VAULT, name);
    assert!(scope.covers(Target::new(VAULT, name)));
    for k in 0..OBJECT_NAME_LEN {
        let mut other = name;
        other.0[k] ^= 1;
        assert!(!scope.covers(Target::new(VAULT, other)), "byte {k}");
        assert!(!GrantScope::Object(VAULT, other).narrows(&scope), "byte {k}");
    }
    let address = [7u8; 32];
    assert_eq!(ObjectName::from_bytes(&address).unwrap().as_bytes()[..32], address);
    assert_eq!(ObjectName::from_bytes(&[0; OBJECT_NAME_LEN + 1]), None);
    assert_eq!(ObjectName::index(9).as_index(), Some(9));
    assert_eq!(name.as_index(), None);
    for scope in [GrantScope::Any, GrantScope::Bushel(VAULT), scope] {
        assert_eq!(GrantScope::from_bytes(&scope.bytes()), Some(scope));
    }
}

#[test]
fn a_mask_permits_its_own_bits_and_no_bit_64() {
    let g = AuthGrant { ops_mask: (1 << 63) | 0b100, ..grant(ALICE) };
    assert!(g.permits(2) && g.permits(63));
    assert!(!g.permits(0) && !g.permits(64) && !g.permits(66));
}

#[test]
fn a_chain_confers_the_roots_authority_only_inside_what_every_hop_left() {
    let k = keys();
    let leaf = AuthGrant { holder: BOB, scope: GrantScope::Object(VAULT, ObjectName::index(8)), ops_mask: 1 << READ, offset: 110, cap: 5, ..grant(BOB) };
    let call = Call { caller: BOB, target: Target::index(VAULT, 8), action: [1; 50], authority: two_hops(&k, leaf.clone()), evidence: CallEvidence::default() };
    let none = ConsumedDischarges::default();
    let ctx = call.authorize(&k, &none, 40).unwrap();
    assert_eq!(ctx.grant(), &leaf);
    assert_eq!(ctx.acts_for(READ), ROOT);
    assert_eq!(ctx.acts_for(ROTATE), BOB);
    assert_eq!(ctx.acts_for_on(Target::index(VAULT, 9), READ), BOB);
    assert_eq!(ctx.acts_for_self(Target::index(VAULT, 9), READ), BOB);
    assert_eq!((ctx.grant().offset, ctx.slice_end()), (110, 115));
    // One era later the same presentation is expired.
    assert_eq!(call.authorize(&k, &none, 41), Err(AuthFailure::GrantExpired));
    // The same links presented by the middle holder are not its grant.
    let as_alice = Call { caller: ALICE, ..call };
    assert_eq!(as_alice.authorize(&k, &none, 40), Err(AuthFailure::BadLinkTag));
}

#[test]
fn a_hop_that_widens_or_that_its_predecessor_did_not_tag_is_refused() {
    let k = keys();
    let none = ConsumedDischarges::default();
    let call = |authority| Call { caller: BOB, target: Target::index(VAULT, 8), action: [1; 50], authority, evidence: CallEvidence::default() };
    let widened = AuthGrant { ops_mask: 0b111, ..grant(BOB) };
    assert_eq!(call(two_hops(&k, widened)).authorize(&k, &none, 1), Err(AuthFailure::NotAnAttenuation));
    // Bob writes himself a link from Alice's grant and tags it with his own key.
    let own = AuthGrant::own(ROOT);
    let mid = grant(ALICE);
    let self_issued = DelegationLink { tag: tag(&k, BOB, &link_message(&mid, &grant(BOB))), grant: grant(BOB) };
    let chain = CallAuthority::Chain(vec![link(&k, &own, mid), self_issued]);
    assert_eq!(call(chain).authorize(&k, &none, 1), Err(AuthFailure::BadLinkTag));
    // A tag made for another deployment is not a tag here.
    let c = call(two_hops(&k, grant(BOB)));
    let p = Presentation { caller: BOB, root: ROOT, target: c.target, action: c.action, authority: &c.authority, evidence: &c.evidence };
    let m = p.message();
    let elsewhere = k.tag(BOB, &host_bound_message(&[8; 32], &m)).unwrap();
    assert_eq!(Verifier { auth: &k, host_id: &HOST }.authorize(&none, &p, &m, &elsewhere, 1), Err(AuthFailure::BadCallTag));
}

fn discharge(k: &MacKeyring, token: DischargeToken) -> SignedDischarge {
    SignedDischarge { tag: tag(k, token.verifier, &discharge_message(&token)), token, transcript: None }
}

#[test]
fn a_caveat_holds_the_grant_until_its_verifier_discharges_it_for_this_call_once() {
    let k = keys();
    let caveat = ThirdPartyCaveat { verifier: NOTARY, caveat_id: 4 };
    let leaf = AuthGrant { caveats: vec![caveat], ..grant(ALICE) };
    let chain = || CallAuthority::Chain(vec![link(&k, &AuthGrant::own(ROOT), leaf.clone())]);
    let action = [3u8; 50];
    let token = DischargeToken {
        verifier: NOTARY,
        caveat_id: 4,
        subject: ALICE,
        target_scope: GrantScope::Object(VAULT, ObjectName::index(8)),
        discharge_nonce: 77,
        call_bind: Some(action),
        expiry_era: 10,
    };
    let call = |evidence: CallEvidence, target, action| Call { caller: ALICE, target, action, authority: chain(), evidence };
    let with = |t: DischargeToken| CallEvidence { amplifier: None, discharges: vec![discharge(&k, t)] };
    let mut consumed = ConsumedDischarges::default();
    let gate = PolicyGate { root: ROOT, scope: GrantScope::Bushel(VAULT), required_ops_mask: 1 << READ, max_era: 10 };

    let bare = call(CallEvidence::default(), Target::index(VAULT, 8), action).authorize(&k, &consumed, 5).unwrap();
    assert_eq!(bare.acts_for(READ), ALICE);
    assert!(!gate.admits(&bare, Target::index(VAULT, 8)));

    // Each field of the token that fails to match leaves the caveat unanswered.
    let unanswered: [(&str, DischargeToken); 5] = [
        ("verifier's other caveat", DischargeToken { caveat_id: 5, ..token }),
        ("another subject", DischargeToken { subject: BOB, ..token }),
        ("another object", DischargeToken { target_scope: GrantScope::Object(VAULT, ObjectName::index(9)), ..token }),
        ("another bushel", DischargeToken { target_scope: GrantScope::Bushel(VAULT + 1), ..token }),
        ("another call", DischargeToken { call_bind: Some([4; 50]), ..token }),
    ];
    for (what, t) in unanswered {
        let ctx = call(with(t), Target::index(VAULT, 8), action).authorize(&k, &consumed, 5).unwrap();
        assert_eq!(ctx.acts_for(READ), ALICE, "{what}");
        assert!(!ctx.all_discharges_used(Target::index(VAULT, 8)), "{what}");
        assert!(!consumed.admit(&gate, &ctx, Target::index(VAULT, 8)), "{what}");
    }
    let forged = SignedDischarge { tag: tag(&k, ALICE, &discharge_message(&token)), token, transcript: None };
    let by_alice = CallEvidence { amplifier: None, discharges: vec![forged] };
    assert_eq!(call(by_alice, Target::index(VAULT, 8), action).authorize(&k, &consumed, 5), Err(AuthFailure::BadDischargeTag));
    assert_eq!(call(with(token), Target::index(VAULT, 8), action).authorize(&k, &consumed, 11), Err(AuthFailure::DischargeExpired));
    let twice = CallEvidence { amplifier: None, discharges: vec![discharge(&k, token), discharge(&k, token)] };
    assert_eq!(call(twice, Target::index(VAULT, 8), action).authorize(&k, &consumed, 5), Err(AuthFailure::DischargeReplayed));

    let ctx = call(with(token), Target::index(VAULT, 8), action).authorize(&k, &consumed, 5).unwrap();
    assert_eq!(ctx.acts_for(READ), ROOT);
    assert_eq!(ctx.used_discharge_keys(Target::index(VAULT, 8)), vec![(NOTARY, 77)]);
    // The gate is about the object asked for and a deadline of its own.
    assert!(!gate.admits(&ctx, Target::index(VAULT, 9)));
    assert!(!PolicyGate { max_era: 4, ..gate }.admits(&ctx, Target::index(VAULT, 8)));
    assert!(!PolicyGate { scope: GrantScope::Object(VAULT, ObjectName::index(9)), ..gate }.admits(&ctx, Target::index(VAULT, 8)));
    assert!(!PolicyGate { required_ops_mask: 0b101, ..gate }.admits(&ctx, Target::index(VAULT, 8)));
    assert!(!PolicyGate { root: BOB, ..gate }.admits(&ctx, Target::index(VAULT, 8)));
    assert!(consumed.admit(&gate, &ctx, Target::index(VAULT, 8)));
    // Admitted once: the same context again, and the same token in a new presentation.
    assert!(!consumed.admit(&gate, &ctx, Target::index(VAULT, 8)));
    assert_eq!(call(with(token), Target::index(VAULT, 8), action).authorize(&k, &consumed, 5), Err(AuthFailure::DischargeReplayed));
}

#[test]
fn a_rule_yields_its_operation_only_with_both_grants_from_its_root() {
    let k = keys();
    let none = ConsumedDischarges::default();
    let own = AuthGrant::own(ROOT);
    let sealer = AuthGrant { ops_mask: 1 << READ, ..grant(ALICE) };
    let unsealer = AuthGrant { ops_mask: 1 << ROTATE, ..grant(ALICE) };
    let rule = AmplifyRule { root: ROOT, sealer: READ, unsealer: ROTATE, yields: UNSEAL };
    let amp = |rule: AmplifyRule, signer, companion: &AuthGrant| Amplification {
        rule,
        rule_tag: tag(&k, signer, &rule_message(&rule)),
        companion: vec![link(&k, &own, companion.clone())],
    };
    let call = |a: Option<Amplification>| Call {
        caller: ALICE,
        target: Target::index(VAULT, 8),
        action: [2; 50],
        authority: CallAuthority::Chain(vec![link(&k, &own, sealer.clone())]),
        evidence: CallEvidence { amplifier: a, discharges: vec![] },
    };
    assert_eq!(call(None).authorize(&k, &none, 1).unwrap().acts_for(UNSEAL), ALICE);
    let ctx = call(Some(amp(rule, ROOT, &unsealer))).authorize(&k, &none, 1).unwrap();
    assert_eq!(ctx.acts_for(UNSEAL), ROOT);
    assert_eq!(ctx.acts_for(UNSEAL + 1), ALICE);
    assert_eq!(ctx.acts_for_on(Target::index(VAULT + 1, 8), UNSEAL), ALICE);
    // The companion must hold the unsealer, the caller's own grant the sealer.
    let ctx = call(Some(amp(rule, ROOT, &sealer))).authorize(&k, &none, 1).unwrap();
    assert_eq!(ctx.acts_for(UNSEAL), ALICE);
    let swapped = AmplifyRule { sealer: ROTATE, unsealer: READ, ..rule };
    let ctx = call(Some(amp(swapped, ROOT, &unsealer))).authorize(&k, &none, 1).unwrap();
    assert_eq!(ctx.acts_for(UNSEAL), ALICE);
    // A rule the root did not tag is no rule.
    assert_eq!(call(Some(amp(rule, ALICE, &unsealer))).authorize(&k, &none, 1), Err(AuthFailure::BadRuleTag));
}

#[test]
fn a_meter_admits_positive_debits_up_to_the_slice_length_and_no_further() {
    let g = AuthGrant { cap: 12, ..grant(ALICE) };
    let mut m = Meter::default();
    assert!(!m.debit(&g, 0));
    assert!(!m.debit(&g, 13));
    assert!(m.debit(&g, 5) && m.debit(&g, 7));
    assert_eq!(m.spent(), 12);
    assert!(!m.debit(&g, 1));
    // Near the top of a word the sum would wrap: refused, meter unchanged.
    let wide = AuthGrant { cap: u64::MAX, ..grant(ALICE) };
    let mut m = Meter::at(u64::MAX - 1);
    assert!(!m.debit(&wide, 2));
    assert!(m.debit(&wide, 1));
    assert_eq!(m.spent(), u64::MAX);
    // A meter past its cap, as a restored record might claim, admits nothing.
    assert!(!Meter::at(13).debit(&g, 1));
    // A charge may be empty, and is otherwise the same rule.
    let mut m = Meter::at(12);
    assert!(m.charge(&g, 0) && !m.charge(&g, 1));
    assert!(!Meter::at(13).charge(&g, 0));
    let mut m = Meter::at(u64::MAX - 1);
    assert!(!m.charge(&wide, 2) && m.charge(&wide, 1));
    assert_eq!(m.spent(), u64::MAX);
}

#[test]
fn a_key_names_its_principal() {
    let mut ring = Mldsa44Keyring::new();
    let (a, b) = ([1u8; 1312], [2u8; 1312]);
    let pa = ring.enroll_key(a).unwrap();
    assert_eq!(pa, PrincipalGenesis::of_key(&a).id());
    assert_eq!(ring.enroll_key(a), Some(pa));
    assert_ne!(ring.enroll_key(b).unwrap(), pa);
    // An index already held by another key is not taken over.
    let mut ring = Mldsa44Keyring::new();
    ring.enroll(PrincipalGenesis::of_key(&a).id(), b);
    assert_eq!(ring.enroll_key(a), None);
    assert_eq!(ring.key(PrincipalGenesis::of_key(&a).id()), Some(&b));
}
