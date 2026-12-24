//! Presentations of an SD-JWT and an mDL (`panzk_zkvm::standard_vc`), end to end.
#![cfg(feature = "full")]

mod issuers;

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use issuers::{ADA, BEA, Key, Person, mdl, sd_jwt};
use panzk_zkvm::standard_vc::{Credential, Form, HolderMessage, Pending, Presentation, Profile, Request, StandardVcError, base64url, verify};

const TIER: BinZkProfile = BinZkProfile::Everyday80;

fn kb() -> HolderMessage {
    HolderMessage::KeyBindingJwt { aud: "https://venue.example".into(), iat: 1_766_500_000 }
}

fn present(p: &Profile, r: &Request, c: &Credential, key: &Key, m: HolderMessage, rng: &mut XofRng) -> Result<Presentation, StandardVcError> {
    let pending = Pending::new(p, r, c, rng)?;
    let sig = key.sign(&m.digest(&pending.challenge()).unwrap(), rng);
    pending.prove(m, &sig, TIER, rng)
}

/// An honest presentation verifies, and what the verifier asked cannot be changed after it.
fn accepts_and_binds((p, r, c, key): (Profile, Request, Credential, Key), m: HolderMessage, rng: &mut XofRng) {
    let pres = present(&p, &r, &c, &key, m, rng).unwrap();
    let out = verify(&p, &r, TIER, &pres).unwrap();
    println!("proof {} bytes", pres.proof_bytes());
    let mut cutoff = r.clone();
    cutoff.claims[0].num.hi -= 1;
    let mut context = r.clone();
    context.context.push(0);
    let mut scope = r.clone();
    scope.scope[0] ^= 1;
    for (what, other) in [("range", &cutoff), ("context", &context), ("scope", &scope)] {
        assert!(verify(&p, other, TIER, &pres).is_err(), "a presentation is accepted for another {what}");
    }
    let mut issuer = p.clone();
    issuer.issuer = (key.x, key.y);
    assert!(verify(&issuer, &r, TIER, &pres).is_err(), "accepted under another issuer key");
    let mut tag = pres.clone();
    tag.scope_tag[0] ^= 1;
    assert!(verify(&p, &r, TIER, &tag).is_err(), "accepted with another pseudonym");
    // The same credential, another showing: the same pseudonym in the scope, another bus port.
    let again = Pending::new(&p, &r, &c, rng).unwrap().outputs;
    assert_eq!(again.scope_tag, out.scope_tag);
    assert_ne!(again.bus_port_commit, out.bus_port_commit);
    assert_ne!(Pending::new(&p, &scope, &c, rng).unwrap().outputs.scope_tag, out.scope_tag);
}

#[test]
fn sd_jwt_presentation_verifies_and_binds() {
    let mut rng = XofRng::from_seed([1; 32]);
    let issuer = Key::new(&mut rng);
    accepts_and_binds(sd_jwt(&mut rng, &issuer, ADA), kb(), &mut rng);
}

#[test]
fn mdl_presentation_verifies_and_binds() {
    let mut rng = XofRng::from_seed([2; 32]);
    let m = HolderMessage::MdocDevice { doc_type: "org.iso.18013.5.1.mDL".into() };
    let issuer = Key::new(&mut rng);
    accepts_and_binds(mdl(&mut rng, &issuer, ADA), m, &mut rng);
}

/// Two people of one issuer, whose names are of different lengths, show what one request asks: the same profile and the same request take both. A proof's length
/// moves with the places it opens, which are drawn, and as much between two proofs of one person as between two people's.
fn one_request_takes_both(of: impl Fn(&mut XofRng, &Key, Person) -> (Profile, Request, Credential, Key), m: HolderMessage, rng: &mut XofRng) {
    let issuer = Key::new(rng);
    let ((p, r, ada, key), (p2, r2, bea, key2)) = (of(rng, &issuer, ADA), of(rng, &issuer, BEA));
    assert!(p == p2 && r == r2, "the profile and the request are the issuer's and the verifier's alone");
    assert_ne!(ada.disclosures[1].len(), bea.disclosures[1].len());
    let a = present(&p, &r, &ada, &key, m.clone(), rng).unwrap();
    let b = present(&p, &r, &bea, &key2, m, rng).unwrap();
    let (oa, ob) = (verify(&p, &r, TIER, &a).unwrap(), verify(&p, &r, TIER, &b).unwrap());
    assert_ne!(oa.scope_tag, ob.scope_tag);
    let again = present(&p, &r, &ada, &key, a.holder.clone(), rng).unwrap();
    println!("proofs of {} and {} bytes for one name, and of {} for a longer one", a.proof_bytes(), again.proof_bytes(), b.proof_bytes());
    assert_eq!(Presentation::from_bytes(&b.to_bytes(), b.scope_tag, b.bus_port_commit), Ok(b));
}

#[test]
fn an_sd_jwt_does_not_show_how_long_a_name_is() {
    one_request_takes_both(sd_jwt, kb(), &mut XofRng::from_seed([4; 32]));
}

#[test]
fn an_mdl_does_not_show_how_long_a_name_is() {
    one_request_takes_both(mdl, HolderMessage::MdocDevice { doc_type: "org.iso.18013.5.1.mDL".into() }, &mut XofRng::from_seed([5; 32]));
}

/// A form in which a value could end its string, or whose number nobody reads, is no request.
#[test]
fn a_form_whose_cells_are_not_inside_values_is_refused() {
    let mut rng = XofRng::from_seed([6; 32]);
    let issuer = Key::new(&mut rng);
    let (p, r, c, key) = sd_jwt(&mut rng, &issuer, ADA);
    let head = || Form::new().lit("[\"").text("salt", 22).lit("\",\"family_name\",");
    for (why, form) in [
        ("a string's cell that takes its own quote", head().text("name", 4).lit("]")),
        ("two cells that touch", head().lit("\"").text("a", 1).text("b", 1).lit("\"]")),
        ("a hidden length before no quote", head().lit("\"").text_up_to("a", 9).lit(" x\"]")),
        ("a number nobody reads", head().digits("n", 2).lit("]")),
    ] {
        let mut asked = r.clone();
        asked.claims[1].form = form;
        let pres = present(&p, &asked, &c, &key, kb(), &mut rng);
        assert!(pres.is_err(), "{why}");
    }
}

/// A credential that does not meet the request is refused before any proof, and a wrong device key when proving.
#[test]
fn a_credential_outside_the_request_is_refused() {
    let mut rng = XofRng::from_seed([3; 32]);
    let issuer = Key::new(&mut rng);
    let (p, r, c, _) = sd_jwt(&mut rng, &issuer, ADA);
    let mut young = r.clone();
    young.claims[0].num.hi = 1990_05_16;
    assert!(Pending::new(&p, &young, &c, &mut rng).is_err());
    let mut swapped = c.clone();
    swapped.disclosures[0] = base64url(br#"["AAAAAAAAAAAAAAAAAAAAAA","birthdate","1950-05-17"]"#).into_bytes();
    assert!(Pending::new(&p, &r, &swapped, &mut rng).is_err(), "a disclosure the issuer did not sign");
    let thief = Key::new(&mut rng);
    assert!(present(&p, &r, &c, &thief, kb(), &mut rng).is_err(), "another device's signature");
}
