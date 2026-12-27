//! Read-only agent tools on ordinary deployments. The owner authorizes
//! opening and suspension. A courier may submit signed evidence. Only
//! the owner authorizes delivery into the result cell. The journal
//! retains the complete form and evidence. This wire has no debit leg.
use super::*;
use crate::agent_continuation::{AgentPendingForm, ToolCallSpec, ToolEvidence, UmemBoundary};
use dreggference_wire::mldsa44::MLDSA44_SIG_LEN;

/// Missing pending state alone does not prove delivery. Compare the
/// boundary root to the expected post-state of the resumed form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentView {
    pub boundary: Digest50,
    pub spent: u64,
    pub pending: bool,
    pub parked_output: Option<Digest50>,
}

pub(super) enum Request {
    Open(PrincipalId, BushelId, InstanceId, UmemBoundary, Vec<u8>),
    Suspend(AgentPendingForm, Vec<u8>),
    Park(BushelId, InstanceId, Digest50, ToolEvidence),
    Resume(BushelId, InstanceId, Digest50, Vec<u8>),
}

fn malformed(_: String) -> SpinedError {
    SpinedError::Malformed("agent wire value")
}

impl Request {
    pub(super) fn parse(op: u8, d: &mut Dec<'_>) -> Result<Self, SpinedError> {
        if d.remaining() >= MAX_FRAME_BYTES {
            return Err(SpinedError::Malformed("oversized agent mutation"));
        }
        match op {
            OP_OPEN_AGENT => {
                let (owner, class, id) = (d.u64()?, d.u64()?, d.u64()?);
                let tag = d.take(MLDSA44_SIG_LEN)?.to_vec();
                let boundary =
                    UmemBoundary::from_wire_bytes(d.take(d.remaining())?).map_err(malformed)?;
                if boundary.spent != 0 {
                    return Err(SpinedError::Malformed("nonzero agent genesis debit"));
                }
                Ok(Self::Open(owner, class, id, boundary, tag))
            }
            OP_SUSPEND_AGENT => {
                let tag = d.take(MLDSA44_SIG_LEN)?.to_vec();
                let form =
                    AgentPendingForm::from_wire_bytes(d.take(d.remaining())?).map_err(malformed)?;
                if !matches!(form.spec, ToolCallSpec::CallTree(_))
                    || form.bounds.is_some()
                    || form.membrane_vk.is_some()
                {
                    return Err(SpinedError::Malformed(
                        "expected an observation-only call tree",
                    ));
                }
                Ok(Self::Suspend(form, tag))
            }
            OP_PARK_AGENT => {
                let (class, id, hole) = (d.u64()?, d.u64()?, d.arr()?);
                let evidence =
                    ToolEvidence::from_wire_bytes(d.take(d.remaining())?).map_err(malformed)?;
                if !matches!(evidence, ToolEvidence::CallTree(_)) {
                    return Err(SpinedError::Malformed("expected call tree evidence"));
                }
                Ok(Self::Park(class, id, hole, evidence))
            }
            OP_RESUME_AGENT => Ok(Self::Resume(
                d.u64()?,
                d.u64()?,
                d.arr()?,
                d.take(MLDSA44_SIG_LEN)?.to_vec(),
            )),
            _ => Err(SpinedError::Malformed("unknown agent mutation")),
        }
    }

    pub(super) fn apply(self, host: &mut DaemonHost) -> Result<MutationOutcome, SpinedError> {
        let h = host.bushel_host_mut();
        let refused = |e| SpinedError::Remote(format!("agent turn refused: {e:?}"));
        let digest = match self {
            Self::Open(owner, class, id, boundary, tag) => {
                h.open_agent_instance(owner, class, id, boundary, &tag)
                    .map_err(refused)?;
                None
            }
            Self::Suspend(form, tag) => Some(h.suspend_agent_turn(&form, &tag).map_err(refused)?),
            Self::Park(class, id, hole, evidence) => Some(
                h.park_agent_reply(class, id, &hole, &evidence)
                    .map_err(refused)?,
            ),
            Self::Resume(class, id, hole, tag) => {
                let accepted = h
                    .resume_parked_agent(class, id, &hole, None, &tag)
                    .map_err(refused)?;
                return Ok(MutationOutcome::Turn(TurnOutcome::of(
                    &accepted,
                    h.log_head(),
                )));
            }
        };
        Ok(MutationOutcome::Agent(digest))
    }
}

pub(super) fn query(
    host: &DaemonHost,
    d: &mut Dec<'_>,
    out: &mut Vec<u8>,
) -> Result<(), SpinedError> {
    let (class, id, hole) = (d.u64()?, d.u64()?, d.arr()?);
    d.end()?;
    let h = host.bushel_host();
    let Some(boundary) = h.agent_boundary(class, id) else {
        out.push(0);
        return Ok(());
    };
    out.push(1);
    out.extend_from_slice(&boundary.root());
    put_u64(out, boundary.spent);
    let status = h.agent_call_status(class, id, &hole);
    out.push(status.is_some() as u8);
    let parked = status.and_then(|s| s.parked_output);
    out.push(parked.is_some() as u8);
    if let Some(output) = parked {
        out.extend_from_slice(&output);
    }
    Ok(())
}

fn target(opcode: u8, class: BushelId, id: InstanceId, hole: &Digest50) -> Vec<u8> {
    let mut b = vec![opcode];
    put_u64(&mut b, class);
    put_u64(&mut b, id);
    b.extend_from_slice(hole);
    b
}

fn tag(out: &mut Vec<u8>, signature: &[u8]) -> Result<(), SpinedError> {
    if signature.len() != MLDSA44_SIG_LEN {
        return Err(SpinedError::Unencodable("agent owner signature length"));
    }
    out.extend_from_slice(signature);
    Ok(())
}

impl SpineRpcClient {
    /// Authenticate the initial boundary with the owner's tag on agent_open_message.
    pub fn open_agent_instance(
        &mut self,
        owner: PrincipalId,
        class: BushelId,
        id: InstanceId,
        boundary: &UmemBoundary,
        owner_tag: &[u8],
    ) -> Result<(), SpinedError> {
        let mut b = vec![OP_OPEN_AGENT];
        put_u64(&mut b, owner);
        put_u64(&mut b, class);
        put_u64(&mut b, id);
        tag(&mut b, owner_tag)?;
        b.extend(boundary.to_wire_bytes().map_err(SpinedError::Remote)?);
        Dec(&self.call(&b)?).end()
    }

    /// Suspend a read-only call tree. The owner signs the form digest.
    pub fn suspend_agent_turn(
        &mut self,
        form: &AgentPendingForm,
        owner_tag: &[u8],
    ) -> Result<Digest50, SpinedError> {
        let mut b = vec![OP_SUSPEND_AGENT];
        tag(&mut b, owner_tag)?;
        b.extend(form.to_wire_bytes().map_err(SpinedError::Remote)?);
        self.call(&b)?
            .try_into()
            .map_err(|_| SpinedError::Malformed("agent hole digest"))
    }

    /// The courier needs only the signed receipt.
    pub fn park_agent_reply(
        &mut self,
        class: BushelId,
        id: InstanceId,
        hole: &Digest50,
        evidence: &ToolEvidence,
    ) -> Result<Digest50, SpinedError> {
        let mut b = target(OP_PARK_AGENT, class, id, hole);
        b.extend(evidence.to_wire_bytes().map_err(SpinedError::Remote)?);
        self.call(&b)?
            .try_into()
            .map_err(|_| SpinedError::Malformed("agent output digest"))
    }

    /// Deliver the exact parked evidence with the owner's tag on resume_message.
    pub fn resume_parked_agent(
        &mut self,
        class: BushelId,
        id: InstanceId,
        hole: &Digest50,
        resume_tag: &[u8],
    ) -> Result<TurnOutcome, SpinedError> {
        let mut b = target(OP_RESUME_AGENT, class, id, hole);
        tag(&mut b, resume_tag)?;
        self.turn(&b)
    }

    /// Query the committed boundary and delivery status without disclosing evidence.
    pub fn query_agent(
        &mut self,
        class: BushelId,
        id: InstanceId,
        hole: &Digest50,
    ) -> Result<Option<AgentView>, SpinedError> {
        let result = self.call(&target(OP_QUERY_AGENT, class, id, hole))?;
        let mut d = Dec(&result);
        let view = if d.flag()? {
            Some(AgentView {
                boundary: d.arr()?,
                spent: d.u64()?,
                pending: d.flag()?,
                parked_output: if d.flag()? { Some(d.arr()?) } else { None },
            })
        } else {
            None
        };
        d.end()?;
        Ok(view)
    }
}
