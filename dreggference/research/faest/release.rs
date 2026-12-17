// Native realization of Release.lean's two different readers. The order
// is authenticated independently. A retained projection is usable only
// with a trusted checkpoint digest made after public verification.
use super::standard;
use aes_siv::{
    Aes128SivAead, Nonce,
    aead::{Aead, KeyInit, Payload},
};
use anyhow::{Context, Result, ensure};
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey};
use hkdf::Hkdf;
use sha2::{Digest, Sha256};
use std::{
    env,
    io::Write,
    process::{Command, Stdio},
};
use zeroize::Zeroizing;

const DOMAIN: &[u8] = b"DWW/personal/FAEST-128f-v2/release";
const FULL: usize = 11912;
const PRE: usize = 5940;
const CERT: usize = 114;
const ORDER: usize = 64; // request and independently retained payload digest
const CAPSULE: usize = 224;

fn custodian() -> Ed448SigningKey {
    use rand::RngCore;
    let mut seed = Zeroizing::new([0; 57]);
    rand::rngs::OsRng.fill_bytes(&mut *seed);
    Ed448SigningKey::from_seed(*seed)
}
pub(super) fn hash(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

fn invoke(command: &str, bytes: &[u8]) -> Result<Vec<u8>> {
    standard::run(command, bytes).context("FAEST refused")
}

fn role(command: &str, bytes: &[u8]) -> Result<Vec<u8>> {
    let mut child = Command::new(env::current_exe()?)
        .arg(command)
        .env_clear()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child.stdin.take().unwrap().write_all(bytes)?;
    let out = child.wait_with_output()?;
    ensure!(out.status.success(), "cold {command} refused");
    Ok(out.stdout)
}

fn crypt(
    order: &[u8],
    instance: &[u8],
    witness: &[u8],
    data: &[u8],
    seal: bool,
) -> Result<Vec<u8>> {
    ensure!(order.len() == ORDER && instance.len() == 32 && witness.len() == 16);
    let mut key = Zeroizing::new([0u8; 32]);
    let associated = [DOMAIN, order, instance].concat();
    Hkdf::<Sha256>::new(Some(order), witness)
        .expand(&associated, &mut *key)
        .unwrap();
    let aead = Aes128SivAead::new((&*key).into());
    let payload = Payload {
        msg: data,
        aad: &associated,
    };
    let nonce = Nonce::default(); // a fresh witness and order for every envelope
    if seal {
        aead.encrypt(&nonce, payload)
    } else {
        aead.decrypt(&nonce, payload)
    }
    .map_err(|_| anyhow::anyhow!("sealing key mismatch"))
}

fn statement(order: &[u8], y: &[u8], sealed: &[u8]) -> [u8; 32] {
    hash(&[DOMAIN, order, y, sealed].concat())
}

fn descriptor(m: &[u8], vk: &[u8], y: &[u8], sig: &[u8]) -> [u8; 32] {
    hash(&[DOMAIN, b"/issued", m, vk, y, sig].concat())
}

// Caller supplies order + independent custodian public key, then the
// signed descriptor, completion and AEAD ciphertext.
fn audit(input: &[u8]) -> Result<Vec<u8>> {
    ensure!(input.len() > ORDER + 57 + 32 + CERT + FULL + 16);
    let (order, rest) = input.split_at(ORDER);
    let (owner, rest) = rest.split_at(57);
    let (vk, rest) = rest.split_at(32);
    let (cert, rest) = rest.split_at(CERT);
    let (full, sealed) = rest.split_at(FULL);
    let y = &full[..32];
    let m = statement(order, y, sealed);
    let pin = descriptor(&m, vk, y, &full[32..32 + PRE - 16]);
    let public = Ed448VerifyingKey::from_bytes(owner.try_into()?)
        .map_err(|_| anyhow::anyhow!("bad owner"))?;
    public
        .verify_ctx_strict(DOMAIN, &pin, &Ed448Signature(cert.try_into()?))
        .map_err(|_| anyhow::anyhow!("unapproved completion"))?;
    let signed = [m.as_slice(), vk, full].concat();
    invoke("verify", &signed)?;
    Ok(signed)
}

fn compact(input: &[u8]) -> Result<Vec<u8>> {
    let signed = audit(input)?;
    let header = standard::project(&signed[64..]).context("malformed completion")?;
    Ok([header.as_slice(), &input[ORDER + 57 + 32 + CERT + FULL..]].concat())
}

fn open(input: &[u8], short: bool) -> Result<Vec<u8>> {
    ensure!(input.len() > 16 + ORDER + 32 + CAPSULE);
    let (seed, rest) = input.split_at(16);
    let order = &rest[..ORDER];
    let (instance, key, sealed) = if short {
        let (checkpoint, packet) = rest[ORDER..].split_at(32);
        ensure!(
            hash(&[order, packet].concat()) == checkpoint,
            "changed checkpoint"
        );
        let (head, sealed) = packet.split_at(CAPSULE);
        let key = standard::reopen(head, seed).context("wrong seed or witness")?;
        (&head[..32], key, sealed)
    } else {
        let signed = audit(rest)?;
        let payload = &rest[ORDER + 57 + 32 + CERT..];
        let key = invoke("recover", &[signed.as_slice(), seed].concat())?;
        (&payload[..32], key, &payload[FULL..])
    };
    let answer = crypt(order, instance, &key, sealed, false)?;
    ensure!(hash(&answer) == order[32..], "wrong payload for order");
    Ok(answer)
}

fn exercise(data: &[u8]) -> Result<Vec<u8>> {
    ensure!(!data.is_empty() && data.len() < 900_000);
    let order = [&rand::random::<[u8; 32]>()[..], &hash(data)].concat();
    let owner = custodian();
    let public = owner.verifying_key().0;
    let offer = Zeroizing::new(invoke("offer", &[])?);
    let (secret, y) = offer.split_at(32);
    let sealed = crypt(&order, y, &secret[16..], data, true)?;
    let m = statement(&order, y, &sealed);
    // A second presignature exists only for the substitution control.
    let pair = Zeroizing::new(role("two", &[&m[..], y].concat())?);
    let (vk, pre) = pair.split_at(32);
    let (selected, other) = pre.split_at(PRE);
    let pin = descriptor(&m, vk, y, &selected[..PRE - 16]);
    let certificate = owner
        .sign_ctx(DOMAIN, &pin)
        .map_err(|_| anyhow::anyhow!("certificate"))?;
    drop(owner);
    let complete = |p: &[u8]| role("complete", &[&m[..], vk, secret, p].concat());
    let alternate = complete(other)?;
    invoke("verify", &[&m[..], vk, &alternate].concat())?;
    let packet = |full: &[u8]| [&order[..], &public, vk, &certificate.0, full, &sealed].concat();
    ensure!(
        audit(&packet(&alternate)).is_err(),
        "accepted different valid completion"
    );
    let seed = Zeroizing::new(selected[PRE - 16..].to_vec());
    let archive = packet(&complete(selected)?);
    drop(pair);
    drop(offer);
    let capsule = role("compact", &archive)?;
    let mut bad = archive.clone();
    bad[ORDER + 57 + 32] ^= 1;
    ensure!(compact(&bad).is_err(), "damaged certificate was erased");
    let full = role("full", &[&seed[..], &archive].concat())?;
    ensure!(full == data);
    drop(archive);
    let checkpoint = hash(&[&order[..], &capsule].concat());
    let mut record = [&seed[..], &order, &checkpoint, &capsule].concat();
    let answer = role("reopen", &record)?;
    ensure!(answer == data);
    record[0] ^= 1;
    ensure!(open(&record, true).is_err(), "accepted different seed");
    record[0] ^= 1;
    record[16 + ORDER + 32] ^= 1;
    ensure!(
        open(&record, true).is_err(),
        "accepted different retained evidence"
    );
    eprintln!(
        "FAEST verified {FULL} B completion, retained {} B plus 32 B checkpoint and 16 B seed for {} B order payload",
        capsule.len(),
        data.len()
    );
    Ok(answer)
}

pub(super) fn command(cmd: &str, bytes: &[u8]) -> Option<Result<Vec<u8>>> {
    Some(match cmd {
        "exercise" => exercise(bytes),
        "compact" => compact(bytes),
        "reopen" => open(bytes, true),
        "full" => open(bytes, false),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn aes_proof_does_not_bind_the_seal() -> Result<()> {
        let order = [42; ORDER];
        let owner = custodian();
        let offer = invoke("offer", &[])?;
        let (secret, y) = offer.split_at(32);
        let sealed = crypt(&order, y, &rand::random::<[u8; 16]>(), b"answer", true)?;
        let m = statement(&order, y, &sealed);
        let issued = invoke("issue", &[&m[..], y].concat())?;
        let (vk, pre) = issued.split_at(32);
        let pin = descriptor(&m, vk, y, &pre[..PRE - 16]);
        let certificate = owner.sign_ctx(DOMAIN, &pin).unwrap();
        let full = invoke("complete", &[&m[..], vk, secret, pre].concat())?;
        let envelope = [
            &order[..],
            &owner.verifying_key().0,
            vk,
            &certificate.0,
            &full,
            &sealed,
        ]
        .concat();
        audit(&envelope)?;
        let err = open(&[&pre[PRE - 16..], &envelope].concat(), false).unwrap_err();
        assert_eq!(err.to_string(), "sealing key mismatch");
        Ok(())
    }
}
