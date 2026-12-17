//! One operator-authorized use of retained proceeds. The CLI delegates
//! to an independent child over a bounded, single-use request pipe. A reader
//! needs only the authenticated operator key and expected order.
//!
//! The caller reconstructs the circulation digest from the actual D12
//! spend, checks the input and output openings against the order, and
//! compares change. The ordered host still checks the spend proof,
//! unspent nullifier and ticket before committing the transfer.
use super::{debit, grant, sha256, ReceiptPqKey, Result, Word, LIMIT};
use dreggference_sdk::dreggfi_router::{draw_os_bytes, ledger::onward_change};
use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use zeroize::Zeroizing;

// Fixed-width public key, three owner turns, agent award and drop,
// followed by the canonical SemVM debit proof.
const OWNER_BYTES: usize = 3 * MLDSA44_SIG_LEN;
const AGENT_BYTES: usize = 2 * MLDSA44_SIG_LEN;
const PREFIX: usize = MLDSA44_PK_LEN + OWNER_BYTES + AGENT_BYTES;

#[derive(Clone, Copy)]
pub(crate) struct Order {
    /// Independently computed circulation_digest for this exact transfer.
    pub effect: Word,
    pub channel: Word,
    pub recipient: Word,
    pub asset: Word,
    pub balance: u64,
    pub amount: u64,
    pub cap: u64,
}

impl Order {
    fn domain(&self, owner: &[u8; MLDSA44_PK_LEN]) -> Result<Word> {
        if [self.effect, self.channel, self.recipient, self.asset].contains(&[0; 32])
            || onward_change(self.balance, self.amount, self.cap).is_none()
        {
            return Err("invalid supplier order or debit outside allowance".into());
        }
        self.request().domain(owner)
    }
    fn request(&self) -> Request {
        Request {
            source: sha256(&[
                b"dreggference/market/private-source/v1",
                &self.channel,
                &self.effect,
                &self.balance.to_le_bytes(),
            ]),
            recipient: self.recipient,
            asset: self.asset,
            amount: self.amount,
            cap: self.cap,
        }
    }
}

// Only this private command, the two public keys, three owner signatures
// and the proof digest cross the runtime boundary. No note, PRF, voucher,
// ledger location, balance or D12 packet is passed to the agent.
#[derive(serde::Serialize, serde::Deserialize)]
struct Request {
    source: Word,
    recipient: Word,
    asset: Word,
    amount: u64,
    cap: u64,
}
impl Request {
    // The agent's own reading of its invoice. It never learns the balance,
    // so the split is the owner's to decide in Order::domain. The amount is one
    // positive debit of the cap (`debit64`, the meter starts empty: the grant is
    // single-use).
    fn domain(&self, owner: &[u8; MLDSA44_PK_LEN]) -> Result<Word> {
        if [self.source, self.recipient, self.asset].contains(&[0; 32])
            || !dregg_authmesh::Meter::at(0).debit_within(self.cap, self.amount)
            || self.cap >= 1 << 24
        {
            return Err("invalid agent invoice".into());
        }
        Ok(sha256(&[
            b"dreggference/market/circulation/mandate/v1",
            &debit::book_id()?,
            owner,
            &self.source,
            &self.recipient,
            &self.asset,
            &self.amount.to_le_bytes(),
            &self.cap.to_le_bytes(),
        ]))
    }
}

fn award(domain: Word, proof_digest: Word) -> Word {
    sha256(&[
        b"dreggference/market/circulation/award/v1",
        &domain,
        &proof_digest,
    ])
}
use std::io::{Read, Write};

const HELLO: &[u8; 8] = b"D12AGT01";
fn take<const N: usize>(r: &mut impl Read) -> Result<[u8; N]> {
    let mut out = [0u8; N];
    r.read_exact(&mut out)?;
    Ok(out)
}

fn answer(agent: &ReceiptPqKey, mut r: impl Read) -> Result<Vec<u8>> {
    let owner = take::<MLDSA44_PK_LEN>(&mut r)?;
    let request: Request = bincode::deserialize(&take::<112>(&mut r)?)?;
    let proof_digest = take::<32>(&mut r)?;
    let turns = take::<OWNER_BYTES>(&mut r)?;
    if r.read(&mut [0])? != 0 {
        return Err("unexpected agent data".into());
    }
    let domain = request.domain(&owner)?;
    let mut home = grant::open(domain, &owner, agent, request.cap, &turns)?;
    grant::consume(
        &mut home,
        agent,
        request.amount,
        award(domain, proof_digest),
        None,
    )
}

fn new_agent() -> Result<ReceiptPqKey> {
    let seed = Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "agent entropy unavailable")?);
    Ok(ReceiptPqKey::from_xi(&seed))
}

pub(crate) fn serve() -> Result<()> {
    let agent = new_agent()?;
    let mut out = std::io::stdout().lock();
    out.write_all(HELLO)?;
    out.write_all(agent.pk())?;
    out.flush()?;
    out.write_all(&answer(&agent, std::io::stdin().lock())?)?;
    Ok(())
}

fn authorize(
    order: &Order,
    owner: &ReceiptPqKey,
    pk: &[u8; MLDSA44_PK_LEN],
    respond: impl FnOnce(&[u8]) -> Result<Vec<u8>>,
) -> Result<Vec<u8>> {
    let domain = order.domain(owner.pk())?;
    let proof = debit::prove(domain, order.balance, order.cap, order.amount)?;
    if proof.len() > LIMIT - PREFIX {
        return Err("oversized debit proof".into());
    }
    let turns = grant::issue_public(domain, owner, pk, order.cap)?;
    let request = [
        owner.pk().as_slice(),
        &bincode::serialize(&order.request())?,
        &sha256(&[&proof]),
        &turns,
    ]
    .concat();
    let exercise = respond(&request)?;
    if exercise.len() != AGENT_BYTES {
        return Err("invalid agent exercise".into());
    }
    Ok([pk.as_slice(), &turns, &exercise, &proof].concat())
}

/// The CLI uses the shipped reference actor. Session launch is local and
/// single-shot. The owner must verify the returned exercise before signing.
pub(crate) fn issue(order: &Order, owner: &ReceiptPqKey) -> Result<Vec<u8>> {
    use std::process::{Command, Stdio};
    let mut child = Command::new(std::env::current_exe()?)
        .arg("note-agent")
        .env_clear()
        .env("DSIG_THREADS", "2")
        .env("RAYON_NUM_THREADS", "2")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let result = (|| {
        let mut output = child.stdout.take().ok_or("missing actor output")?;
        let mut input = child.stdin.take().ok_or("missing actor input")?;
        if &take::<8>(&mut output)? != HELLO {
            return Err("wrong actor protocol".into());
        }
        let pk = take(&mut output)?;
        authorize(order, owner, &pk, move |req| {
            input.write_all(req)?;
            drop(input);
            let mut bytes = vec![];
            output
                .take((AGENT_BYTES + 1) as u64)
                .read_to_end(&mut bytes)?;
            Ok(bytes)
        })
    })();
    if result.is_err() {
        let _ = child.kill();
    }
    let status = child.wait()?;
    let bytes = result?;
    if !status.success() {
        return Err("circulation agent stopped".into());
    }
    Ok(bytes)
}

/// The same reference actor without the process boundary, for controls
/// that run inside one test binary. It answers the identical request bytes
/// under a fresh key of its own.
#[cfg(test)]
pub(crate) fn issue_in_process(order: &Order, owner: &ReceiptPqKey) -> Result<Vec<u8>> {
    let agent = new_agent()?;
    authorize(order, owner, agent.pk(), |req| answer(&agent, req))
}

/// Replay the signed grant and verify the exact debit. Returns change.
/// Re-reading a receipt never gives the agent another live slot.
pub(crate) fn verify(order: &Order, owner_pk: &[u8; MLDSA44_PK_LEN], bytes: &[u8]) -> Result<u64> {
    if bytes.len() <= PREFIX || bytes.len() > LIMIT {
        return Err("invalid supplier authorization length".into());
    }
    let domain = order.domain(owner_pk)?;
    let (agent, rest) = bytes.split_at(MLDSA44_PK_LEN);
    let (turns, rest) = rest.split_at(OWNER_BYTES);
    let (exercise, proof) = rest.split_at(AGENT_BYTES);
    let mut home = grant::open_public(domain, owner_pk, agent.try_into()?, order.cap, turns)?;
    grant::exercise(
        &mut home,
        order.amount,
        award(domain, sha256(&[proof])),
        grant::Exercise::Replay(exercise),
    )?;
    Ok(debit::verify(
        domain,
        order.balance,
        order.cap,
        order.amount,
        proof,
    )?)
}

#[cfg(test)]
mod tests {
    use super::{issue_in_process as issue, *};

    #[test]
    fn supplier_authority_replays_only_the_approved_spend() -> Result<()> {
        let owner = ReceiptPqKey::from_xi(&[11; 32]);
        let pk = *owner.pk();
        let order = Order {
            effect: [1; 32],
            channel: [2; 32],
            recipient: [3; 32],
            asset: [9; 32],
            balance: 6,
            amount: 5,
            cap: 6,
        };
        for bad in [
            Order { amount: 0, ..order },
            Order { cap: 4, ..order },
            Order {
                balance: 4,
                ..order
            },
            Order {
                cap: 1 << 24,
                ..order
            },
        ] {
            assert!(issue(&bad, &owner).is_err());
        }
        let mut bytes = issue(&order, &owner)?;
        drop(owner);
        assert_eq!(verify(&order, &pk, &bytes)?, 1);
        for changed in [
            Order {
                effect: [4; 32],
                ..order
            },
            Order {
                channel: [4; 32],
                ..order
            },
            Order {
                recipient: [4; 32],
                ..order
            },
            Order {
                asset: [4; 32],
                ..order
            },
            Order {
                balance: 7,
                ..order
            },
            Order { amount: 4, ..order },
            Order { cap: 5, ..order },
        ] {
            assert!(verify(&changed, &pk, &bytes).is_err());
        }
        let other = ReceiptPqKey::from_xi(&[12; 32]);
        assert!(verify(&order, other.pk(), &bytes).is_err());
        assert!(verify(&order, &pk, &bytes[..PREFIX]).is_err());
        for i in [0, MLDSA44_PK_LEN, PREFIX - AGENT_BYTES, PREFIX - 1, PREFIX] {
            bytes[i] ^= 1;
            assert!(verify(&order, &pk, &bytes).is_err());
            bytes[i] ^= 1;
        }
        bytes.push(0);
        assert!(verify(&order, &pk, &bytes).is_err());
        Ok(())
    }
}
