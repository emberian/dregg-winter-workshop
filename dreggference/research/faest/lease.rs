// Private interoperability fixture for zama-ai/adaptor-faest at 98c53a75.
// Include the two pinned upstream modules, unchanged, for their private codecs.
#![allow(dead_code)]
use std::io::{self, IsTerminal, Read, Write};

mod onizk {
    include!("adaptor-faest/src/onizk.rs");
    pub fn restore<O: OWFParameters>(inner: SecretKey<O>) -> ONIZKSecretKey<O> {
        ONIZKSecretKey { inner }
    }
    pub fn masked<P: FAESTParameters>(off: &Poff<P>, on: &Pon<P>) -> Vec<u8> {
        let full = reassemble_signature::<P>(&off.c, &on.inner);
        slice_d::<P, P::OWF>(&full).to_vec()
    }
    pub fn opening<P: FAESTParameters>(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let mut iv = IV::default();
        faest_hash_iv::<P>(&mut iv);
        let (com, c, mask) = faest_volecommit_for_adaptor::<P>(GenericArray::from_slice(seed), &iv);
        ([com.as_slice(), &c].concat(), mask.as_slice().to_vec())
    }
}

mod standard {
    include!("adaptor-faest/src/standard.rs");
    use faest::{
        ByteEncoding,
        faest_internal::{FAEST128fParameters as P, faest_volecommit_c_size},
    };
    use std::time::Instant;

    type O = <P as FAESTParameters>::OWF;
    type Pre = AdaptorPreSigature<P>;
    type Full = AdaptorSignature<P>;
    const SIG: usize = 5924;
    const PRE: usize = SIG + 16;
    const FULL: usize = 32 + SIG + 32 + SIG;

    fn public(raw: &[u8]) -> Option<PublicKey<O>> {
        PublicKey::try_from(raw).ok()
    }

    fn encode(f: &Full) -> Vec<u8> {
        let mut buf = f.public_key.to_vec();
        buf.extend_from_slice(&f.signature);
        f.p_off.append_to(&mut buf);
        buf.extend_from_slice(&f.p_on.inner);
        assert_eq!(buf.len(), f.size());
        assert_eq!(buf.len(), FULL);
        buf
    }

    fn decode(raw: &[u8]) -> Option<Full> {
        if raw.len() != FULL {
            return None;
        }
        let pos = 32 + SIG;
        let middle = pos + 32 + faest_volecommit_c_size::<P>();
        let mut p_on = Pon::<P>::new();
        p_on.inner.copy_from_slice(&raw[middle..]);
        Some(Full {
            public_key: ONIZKPublicKey::from_public_key(public(&raw[..32])?),
            signature: GenericArray::from_slice(&raw[32..pos]).clone(),
            p_off: Poff {
                com: GenericArray::from_slice(&raw[pos..pos + 32]).clone(),
                c: raw[pos + 32..middle].to_vec(),
            },
            p_on,
        })
    }

    // The order pin and authenticated payload are checked by the caller.
    // Recompute the offline commitment first. The upstream extractor by
    // itself never checks that the supplied seed belongs to this signature.
    fn recover(f: &Full, seed: &[u8]) -> Option<Vec<u8>> {
        if seed.len() != 16 {
            return None;
        }
        let pre = Pre {
            signature: f.signature.clone(),
            r: GenericArray::from_slice(seed).clone(),
        };
        let expected = onizk_p_off::<P>(&pre.r);
        if expected.com != f.p_off.com || expected.c != f.p_off.c {
            return None;
        }
        let w = as_ext::<P>(&pre, f);
        verified_key(&f.public_key, &w)
    }

    fn verified_key(public: &PublicKey<O>, w: &[u8]) -> Option<Vec<u8>> {
        let mut bytes = public.owf_input().to_vec();
        bytes.extend_from_slice(w.get(..16)?);
        let check = SecretKey::<O>::try_from(bytes.as_slice()).ok()?;
        if check.as_public_key() != *public || O::witness(&check).as_slice() != w {
            return None;
        }
        Some(w[..16].to_vec())
    }

    /// Only called after the custodian certificate, order and signature
    /// have all checked. A checkpoint is protected by the retaining host.
    pub(super) fn project(full: &[u8]) -> Option<Vec<u8>> {
        let f = decode(full)?;
        let mut offline = Vec::new();
        f.p_off.append_to(&mut offline);
        let masked = crate::onizk::masked(&f.p_off, &f.p_on);
        if masked.len() != 160 {
            return None;
        }
        Some([&full[..32], &crate::release::hash(&offline), &masked].concat())
    }

    pub(super) fn reopen(header: &[u8], seed: &[u8]) -> Option<Vec<u8>> {
        if header.len() != 224 || seed.len() != 16 {
            return None;
        }
        let (off, mask) = crate::onizk::opening::<P>(seed);
        if header[32..64] != crate::release::hash(&off) {
            return None;
        }
        let w: Vec<_> = header[64..].iter().zip(mask).map(|(d, u)| d ^ u).collect();
        verified_key(&public(&header[..32])?, &w)
    }

    pub fn run(command: &str, input: &[u8]) -> Option<Vec<u8>> {
        let mut rng = rand::rngs::OsRng;
        match command {
            "offer" if input.is_empty() => {
                let w = Witness::<O>::random(&mut rng);
                let mut out = w.to_vec();
                out.extend_from_slice(&w.instance().inner.to_vec());
                Some(out)
            }
            "issue" | "two" if input.len() == 64 => {
                let sk = as_keygen::<O, _>(&mut rng);
                let mut out = sk.as_public_key().pk_regular.to_vec();
                let y = Instance {
                    inner: ONIZKPublicKey::from_public_key(public(&input[32..])?),
                };
                // "two" is a counterfactual control only. A real order gets one presignature.
                for _ in 0..if command == "two" { 2 } else { 1 } {
                    let pre = as_pre_sign::<P, _>(&sk, &y, &input[..32], &mut rng).ok()?;
                    out.extend_from_slice(&pre.signature);
                    out.extend_from_slice(&pre.r);
                }
                Some(out)
            }
            "complete" if input.len() == 96 + PRE => {
                let sk = SecretKey::<O>::try_from(&input[64..96]).ok()?;
                let w = Witness {
                    inner: crate::onizk::restore(sk),
                };
                let vk = AdaptorVerificationKey {
                    pk_regular: public(&input[32..64])?,
                };
                let pre = Pre {
                    signature: GenericArray::from_slice(&input[96..96 + SIG]).clone(),
                    r: GenericArray::from_slice(&input[96 + SIG..]).clone(),
                };
                as_pre_ver::<P>(&vk, &w.instance(), &pre, &input[..32]).ok()?;
                Some(encode(&as_adapt::<P>(&w, &pre, &input[..32]).ok()?))
            }
            "verify" | "recover"
                if input.len() == 64 + FULL + if command == "verify" { 0 } else { 16 } =>
            {
                let vk = AdaptorVerificationKey {
                    pk_regular: public(&input[32..64])?,
                };
                let f = decode(&input[64..64 + FULL])?;
                as_ver::<P>(&vk, &f, &input[..32]).ok()?;
                if command == "verify" {
                    Some(Vec::new())
                } else {
                    recover(&f, &input[64 + FULL..])
                }
            }
            "bench" if input.is_empty() => {
                let mut rows =
                    String::from("presign_us,preverify_us,adapt_us,verify_us,extract_us\n");
                for i in 0u32..55 {
                    let m = i.to_le_bytes();
                    let sk = as_keygen::<O, _>(&mut rng);
                    let pk = sk.as_public_key();
                    let w = Witness::<O>::random(&mut rng);
                    let y = w.instance();
                    let t0 = Instant::now();
                    let pre = as_pre_sign::<P, _>(&sk, &y, &m, &mut rng).ok()?;
                    let t1 = Instant::now();
                    as_pre_ver::<P>(&pk, &y, &pre, &m).ok()?;
                    let t2 = Instant::now();
                    let f = as_adapt::<P>(&w, &pre, &m).ok()?;
                    let t3 = Instant::now();
                    as_ver::<P>(&pk, &f, &m).ok()?;
                    let t4 = Instant::now();
                    let ext = as_ext::<P>(&pre, &f);
                    let t5 = Instant::now();
                    assert_eq!(O::witness(&w).as_slice(), ext);
                    if i >= 5 {
                        let times = [t0, t1, t2, t3, t4, t5];
                        rows.push_str(
                            &times
                                .windows(2)
                                .map(|p| (p[1] - p[0]).as_micros().to_string())
                                .collect::<Vec<_>>()
                                .join(","),
                        );
                        rows.push('\n');
                    }
                }
                Some(rows.into_bytes())
            }
            _ => None,
        }
    }
}

mod release;

fn main() {
    let command = std::env::args().nth(1).unwrap_or_default();
    if command != "bench" && io::stdout().is_terminal() {
        std::process::exit(2)
    }
    let mut input = Vec::new();
    io::stdin().take(1 << 20).read_to_end(&mut input).unwrap();
    if let Some(out) = release::command(&command, &input) {
        match out {
            Ok(bytes) => io::stdout().write_all(&bytes).unwrap(),
            Err(error) => {
                eprintln!("{error}");
                std::process::exit(1)
            }
        }
        return;
    }
    match standard::run(&command, &input) {
        Some(bytes) => io::stdout().write_all(&bytes).unwrap(),
        None => std::process::exit(1),
    }
}
