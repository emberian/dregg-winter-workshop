//! One fixed public operation with two ways to learn its value. The type
//! names the pinned 10-bit group delta. No caller-provided kernel or port
//! map can manufacture this fact. Context and authority live elsewhere.
use dsig_field::{keccak::digest50_framed, rng::XofRng};
use dsig_hypergraph::{
    kernel_receipt::{HypergraphComputeReceipt, ReceiptError, pinned},
    pancake_catena_weld::Val,
    umem_ports::{PortError, UmemProgram, group_delta},
};
use panzk_zkvm::{
    agent_continuation::{
        AgentPendingForm, ToolCallSpec, ToolEvidence, ToolKernels, verify_tool_evidence,
    },
    bushel_host::Digest50,
    catena_umem::{
        CatenaMount, CatenaUmemError, PageState, StepReceipt, prove_frame_step, verify_frame_step,
    },
    prefix_umem::{BitPrefix, PrefixRadixUmem},
};
use std::time::Instant;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Debug, PartialEq)]
pub(super) struct GroupDelta {
    inputs: [u64; 18],
    outputs: [u64; 4],
}

// Opaque, process-local result of an exact proof check. There is no decoder
// for this type. A public digest alone cannot be used for registration.
pub(super) struct CheckedReply {
    hole: Digest50,
    payload: [u8; 32],
}

pub(super) fn payload(receipt: &HypergraphComputeReceipt, output: Digest50) -> [u8; 32] {
    digest50_framed(
        b"powercall.actor.answer.v1",
        &[&receipt.statement_digest(), &output],
    )[..32]
        .try_into()
        .unwrap()
}

fn arguments(spec: &ToolCallSpec, book: &[u8; 32]) -> Result<[u64; 18]> {
    let ToolCallSpec::Kernel { kernel, args } = spec else {
        return Err("not a kernel call".into());
    };
    if kernel != book
        || args
            .iter()
            .any(|&w| w >= 1 << pinned::CATENA_GROUP_DELTA_INPUT_BITS)
    {
        return Err("wrong kernel or input width".into());
    }
    Ok(args.as_slice().try_into()?)
}

fn output(words: &[Val]) -> Result<[u64; 4]> {
    let [Val::W(a), Val::W(b), Val::W(c), Val::W(d)] = words else {
        return Err("expected four word outputs".into());
    };
    Ok([*a, *b, *c, *d])
}

impl CheckedReply {
    pub(super) fn verify(
        form: &AgentPendingForm,
        evidence: &ToolEvidence,
    ) -> Result<(GroupDelta, Self)> {
        let mut registry = ToolKernels::new();
        let book = registry.register_region(pinned::catena_group_delta()?);
        let inputs = arguments(&form.spec, &book)?;
        let ToolEvidence::Kernel(receipt) = evidence else {
            return Err("wrong evidence".into());
        };
        let hole = form.digest();
        let verified = verify_tool_evidence(&form.spec, evidence, &hole, &registry)?;
        let fact = GroupDelta {
            inputs,
            outputs: output(&receipt.outputs)?,
        };
        Ok((
            fact,
            Self {
                hole,
                payload: payload(receipt, verified),
            },
        ))
    }

    pub(super) fn for_form(&self, form: &AgentPendingForm) -> Option<[u8; 32]> {
        (form.digest() == self.hole).then_some(self.payload)
    }
}

impl GroupDelta {
    // Public calculation, without an actor proof or a claim about provenance.
    pub(super) fn evaluate(spec: &ToolCallSpec) -> Result<Self> {
        let kernel = pinned::catena_group_delta()?;
        let inputs = arguments(spec, &kernel.digest())?;
        let words = kernel
            .region
            .eval_honest(&inputs.map(Val::W))
            .map_err(|e| format!("Catena evaluation: {e:?}"))?;
        Ok(Self {
            inputs,
            outputs: output(&words)?,
        })
    }

    // The caller's pages can differ outside the read set. Preserve those
    // cells and let the existing typed port map project the candidate writes.
    fn predict(&self, mount: &CatenaMount, pages: &[Vec<u64>]) -> Result<Vec<Vec<u64>>> {
        if mount.program.gather(pages)? != self.inputs.map(Val::W) {
            return Err("another group delta".into());
        }
        Ok(mount.program.apply(pages, &self.outputs.map(Val::W))?)
    }
}

// A different consumer. The page owner checks the entire mounted transition
// before advancing its root. Reusing a predicted output alone cannot do so.
pub(super) fn mounted_replay(
    spec: &ToolCallSpec,
    fact: &GroupDelta,
    actor: &HypergraphComputeReceipt,
) -> Result<()> {
    use PrefixRadixUmem::Empty;
    let branch = PrefixRadixUmem::branch;
    let kernel = pinned::catena_group_delta()?;
    let args = arguments(spec, &kernel.digest())?;
    let mount = CatenaMount::new(
        UmemProgram::new(kernel, group_delta::ports())?,
        (0..4)
            .map(|i| BitPrefix::from_bits([i & 2 != 0, i & 1 != 0]))
            .collect(),
    )?;
    let images = group_delta::pages(&args);
    let tree = branch(branch(Empty, Empty), branch(Empty, Empty));
    let open = |images: &[Vec<u64>]| {
        images
            .iter()
            .cloned()
            .map(PageState::Open)
            .collect::<Vec<_>>()
    };
    let pre = mount.install(&tree, &open(&images))?;
    let start = Instant::now();
    let candidate = fact.predict(&mount, &images)?;
    assert_eq!(candidate[group_delta::INBOX as usize], [0, 0]);
    let predicted = mount.install(&tree, &open(&candidate))?.root();
    let preview = start.elapsed();
    let context = b"powercall.example.page-owner.v1";
    let mut rng = XofRng::from_os().unwrap();
    let start = Instant::now();
    let (post, _, mut step) = prove_frame_step(&mount, &pre, open(&images), context, &mut rng)?;
    let proving = start.elapsed();
    let start = Instant::now();
    let (current, _) = verify_frame_step(&mount, &pre.root(), &step, context)?;
    let verifying = start.elapsed();
    assert_eq!(current, predicted);
    assert_eq!(current, post.root());
    assert_ne!(current, pre.root());
    assert!(verify_frame_step(&mount, &current, &step, context).is_err());

    let mut spliced = step.clone();
    let StepReceipt::Ported(r) = &mut spliced.receipt else {
        unreachable!()
    };
    assert_eq!(r.compute.statement_digest(), actor.statement_digest());
    r.compute = actor.clone();
    assert!(matches!(
        verify_frame_step(&mount, &pre.root(), &spliced, context),
        Err(CatenaUmemError::Port(PortError::Receipt(
            ReceiptError::Region(_)
        )))
    ));

    let mut changed = images.clone();
    changed[group_delta::WEIGHTS as usize][0] ^= 1;
    assert!(fact.predict(&mount, &changed).is_err());
    let mut spare = images;
    spare[group_delta::SENSORY as usize][7] ^= 1;
    let second = fact.predict(&mount, &spare)?;
    assert_eq!(
        candidate[group_delta::STATE as usize],
        second[group_delta::STATE as usize]
    );
    assert_ne!(predicted, mount.install(&tree, &open(&second))?.root());
    let fork = mount.install(&tree, &open(&spare))?;
    // Supply a valid view and the correct post-root for the changed page.
    // Even the same inputs and outputs cannot transplant its proof.
    let fork_root = fork.root();
    step.pre_root = fork_root;
    step.view = fork;
    step.post_root = mount.install(&tree, &open(&second))?.root();
    step.pages[group_delta::SENSORY as usize] =
        panzk_zkvm::catena_umem::PageOpening::Image(spare[group_delta::SENSORY as usize].clone());
    assert!(matches!(
        verify_frame_step(&mount, &fork_root, &step, context),
        Err(CatenaUmemError::Port(PortError::Receipt(
            ReceiptError::Region(_)
        )))
    ));
    let (_, _, fresh) = prove_frame_step(&mount, &step.view, open(&spare), context, &mut rng)?;
    assert_eq!(
        verify_frame_step(&mount, &fork_root, &fresh, context)?.0,
        step.post_root
    );
    // The public frame we tested was otherwise identical to the valid one.
    step.receipt = fresh.receipt.clone();
    assert_eq!(step, fresh);

    println!(
        "page prediction {preview:?}, frame prove {proving:?}, verify {verifying:?}, replay and splices refused"
    );
    Ok(())
}
