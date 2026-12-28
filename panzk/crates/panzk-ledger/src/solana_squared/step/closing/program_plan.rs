// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capacity for one program and the actual child beside it. No proof,
//! transcript, claim or account data is included in a plan. A successful
//! measurement does not authorize a claim or select a new placement.

use super::{
    CLOSING_KEY, Descriptor, Keys, LEFT, ProgramCall, ProvenKey, ROOMS, SemTileCounts,
    credential_door::DoorWork, program_call, room,
};
use super::super::fold::{FIRST_ROOM, FOLD_KEY, root_room};

/// Which child the existing closing order puts beside the program.
/// Raw means the selected batch room in the deployed fold keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Companion { Raw, Closing, Fold }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource { Lane(usize), ArenaWords, WireBytes, FirstPositions }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope { Program, Pair, Batch }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Excess {
    pub resource: Resource,
    pub required: usize,
    pub limit: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProgramRefusal {
    RawRoom,
    Descriptor,
    Registry,
    Verification,
    /// Placement is checked even if spare lanes would allow this pairing.
    Placement { first: bool, companion: Companion, pair_excess: Option<Excess> },
    Limit(Scope, Excess),
}

impl std::fmt::Display for ProgramRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::RawRoom => f.write_str("no such recursive batch room"),
            Self::Descriptor => f.write_str("missing or invalid verifier descriptor"),
            Self::Registry => f.write_str("program outside its installed registry"),
            Self::Verification => f.write_str("program verifier refused"),
            Self::Placement { first, companion, pair_excess } =>
                write!(f, "wrong program companion {companion:?} (requires first {first}, pair excess {pair_excess:?})"),
            Self::Limit(scope, e) => write!(f, "{scope:?} {:?} needs {}, limit {}", e.resource, e.required, e.limit),
        }
    }
}

/// TransparentMachine regions 0 through 8, then the main block in words.
/// For a pair the arena also includes the closing's reserved overhead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FixedDemand {
    pub lanes: [usize; 9],
    pub arena_words: usize,
}

impl FixedDemand {
    pub(in crate::solana_squared::step) fn of(desc: &Descriptor) -> Option<Self> {
        let arena_words = usize::try_from(*desc.words().get(17)?).ok()?.checked_mul(2)?;
        Some(Self { lanes: program_call::lanes(desc)?, arena_words })
    }

    fn capacity(cap: &SemTileCounts) -> Self {
        Self { lanes: cap.activations[..9].try_into().unwrap(), arena_words: cap.arena_words }
    }

    pub(super) fn excess(self, cap: &SemTileCounts) -> Option<Excess> {
        for (i, (required, &limit)) in self.lanes.into_iter().zip(&cap.activations[..9]).enumerate() {
            if required > limit {
                return Some(Excess { resource: Resource::Lane(i), required, limit });
            }
        }
        (self.arena_words > cap.arena_words).then_some(Excess {
            resource: Resource::ArenaWords, required: self.arena_words, limit: cap.arena_words,
        })
    }

    pub(super) fn pair(self, child: Self, cap: &SemTileCounts) -> Self {
        // Both rooms have finite limits far below usize::MAX. Overflow
        // therefore exceeds the limit, even for a corrupt local descriptor.
        Self {
            lanes: std::array::from_fn(|i| self.lanes[i].saturating_add(child.lanes[i])),
            arena_words: self.arena_words.saturating_add(child.arena_words).saturating_add(overhead(cap)),
        }
    }
}

// Same reservation as action_fits: all possible Left records and the
// fixed header, names, leg record, terminal, alignment and output space.
fn overhead(cap: &SemTileCounts) -> usize {
    8 * cap.activations[LEFT as usize] + 512
}

/// What one program may take of a closing. One that is not first can come after another closing, whose proof takes a root's room at most.
pub(super) fn program_room(first: bool) -> SemTileCounts {
    let mut all = room();
    if !first {
        let before = root_room();
        all.activations.iter_mut().zip(&before.activations[..9]).for_each(|(n, b)| *n -= b);
        all.arena_words -= before.arena_words + overhead(&all);
    }
    all
}

/// Includes the codec tag and any SSQREG01 prefix. Before a proof exists,
/// the SSQPRG03 masks after the descriptor can depend on its streams.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WireBytes {
    pub min: usize,
    pub max: usize,
}

impl WireBytes {
    pub(super) fn exact(n: usize) -> Self {
        Self { min: n, max: n }
    }
}

/// Limits left to the actual closing. Entry 0 of this list is region 9.
/// A wire limit remains here only if the masks could cross it in either
/// direction. No estimate bypasses the decoder or the combined execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnvalidatedLimits {
    pub lanes_from_9: Vec<usize>,
    pub hash_ops: usize,
    pub wire_bytes: Option<usize>,
}

/// Resources only. The pair includes an arena reservation, not a measurement
/// of allocations. Claim binding and proof checks remain with the caller.
/// Check Left separately when the number of remaining claims is known.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramDemand {
    pub first: bool,
    pub companion: Companion,
    pub program: FixedDemand,
    pub program_limits: FixedDemand,
    pub child: FixedDemand,
    pub overhead_words: usize,
    pub pair: FixedDemand,
    pub limits: FixedDemand,
    pub wire: WireBytes,
    pub unvalidated: UnvalidatedLimits,
}

impl ProgramDemand {
    /// Number of claims left over when this one program is consumed.
    pub fn check_left(&self, left: usize) -> Result<(), ProgramRefusal> {
        let limit = room().activations[LEFT as usize];
        if left > limit {
            return Err(ProgramRefusal::Limit(Scope::Pair, Excess { resource: Resource::Lane(LEFT as usize), required: left, limit }));
        }
        Ok(())
    }
}

/// Measure the runtime's existing placements against its own tree keys.
/// The caller supplies the count across both deferred and transmitted legs.
pub struct ProgramPlan<'a> {
    keys: &'a Keys,
    raw: usize,
    reserved: bool,
}

impl<'a> ProgramPlan<'a> {
    pub fn new(keys: &'a Keys, raw_room: &str, first_count: usize) -> Result<Self, ProgramRefusal> {
        if first_count > 1 {
            return Err(ProgramRefusal::Limit(Scope::Batch, Excess {
                resource: Resource::FirstPositions, required: first_count, limit: 1,
            }));
        }
        let index = ROOMS.iter().position(|&r| r == raw_room).ok_or(ProgramRefusal::RawRoom)?;
        Ok(Self { keys, raw: FIRST_ROOM + index, reserved: first_count == 1 })
    }

    /// Use only the counts from the actual transmitted verifier run.
    /// check_node still has to match the instance and claim.
    pub fn program(&self, call: &ProgramCall, companion: Companion) -> Result<ProgramDemand, ProgramRefusal> {
        let (demand, bytes) = call.measured().map_err(|_| ProgramRefusal::Verification)?;
        self.place(demand, Some(bytes), call.requires_first(), companion)
    }

    /// Deferred door work uses the local installed shapes, including the
    /// existing registered_action guard for the stream-only encoding.
    pub fn door(&self, work: &DoorWork, companion: Companion) -> Result<ProgramDemand, ProgramRefusal> {
        let first = work.requires_first();
        let desc = if first {
            program_call::registered_action(&work.shapes)
        } else {
            program_call::installed(&work.shapes, work.which)
        }.map_err(|_| ProgramRefusal::Registry)?;
        self.deferred(desc, work.shapes.len(), first, companion)
    }

    /// Ordinary deferred proof under a deployed bound key, such as a
    /// directory seal. Never promote a large descriptor to a first leg.
    pub fn bound(&self, desc: &Descriptor, key: &ProvenKey, companion: Companion) -> Result<ProgramDemand, ProgramRefusal> {
        let name = desc.digest();
        let count = if key.shapes == [name] { 0 } else if program_call::shared(&key.shapes, &name) {
            key.shapes.len()
        } else {
            return Err(ProgramRefusal::Registry);
        };
        self.deferred(desc, count, false, companion)
    }

    /// The same for a proof that no other machine is sent, as a directory's are: whoever closes makes it from its heap.
    pub fn local(&self, desc: &Descriptor, key: &ProvenKey, companion: Companion) -> Result<ProgramDemand, ProgramRefusal> {
        if !program_call::shared(&key.shapes, &desc.digest()) {
            return Err(ProgramRefusal::Registry);
        }
        self.place(FixedDemand::of(desc).ok_or(ProgramRefusal::Descriptor)?, Some(WireBytes::exact(0)), false, companion)
    }

    fn deferred(&self, desc: &Descriptor, names: usize, first: bool, companion: Companion) -> Result<ProgramDemand, ProgramRefusal> {
        let demand = FixedDemand::of(desc).ok_or(ProgramRefusal::Descriptor)?;
        let wire = program_call::wire_bounds(desc, names, first);
        self.place(demand, wire, first, companion)
    }

    fn place(&self, program: FixedDemand, wire: Option<WireBytes>, first: bool, companion: Companion) -> Result<ProgramDemand, ProgramRefusal> {
        let single = program_room(first);
        if let Some(e) = program.excess(&single) {
            return Err(ProgramRefusal::Limit(Scope::Program, e));
        }
        // A pair that would fit in a closing still needs its own
        // authorized codec, expansion and single-verifier budget.
        let wire = wire.ok_or(ProgramRefusal::Descriptor)?;
        if wire.min > ProgramCall::MAX_BYTES {
            return Err(ProgramRefusal::Limit(Scope::Program, Excess {
                resource: Resource::WireBytes, required: wire.min, limit: ProgramCall::MAX_BYTES,
            }));
        }
        let key = match companion {
            Companion::Raw => self.raw,
            Companion::Closing => CLOSING_KEY,
            Companion::Fold => FOLD_KEY,
        };
        let child = self.keys.get(key).and_then(FixedDemand::of).ok_or(ProgramRefusal::Descriptor)?;
        let cap = room();
        let pair = program.pair(child, &cap);
        let pair_excess = pair.excess(&cap);
        if first && (!self.reserved || companion != Companion::Raw)
            || !first && self.reserved && companion == Companion::Raw
        {
            return Err(ProgramRefusal::Placement { first, companion, pair_excess });
        }
        if let Some(e) = pair_excess {
            return Err(ProgramRefusal::Limit(Scope::Pair, e));
        }
        Ok(ProgramDemand {
            first, companion, program, program_limits: FixedDemand::capacity(&single), child,
            overhead_words: overhead(&cap), pair, limits: FixedDemand::capacity(&cap), wire,
            unvalidated: UnvalidatedLimits {
                lanes_from_9: cap.activations[9..].to_vec(),
                hash_ops: cap.hash_ops,
                wire_bytes: (wire.max > ProgramCall::MAX_BYTES).then_some(ProgramCall::MAX_BYTES),
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{credential_door::{ACT_SHAPE, PASS_SHAPE, WORD_SHAPE}, directory::BOUND_SHAPE_NAMES};
    use crate::solana_squared::step::last_wire::tests::descriptor;

    #[test]
    fn the_first_blocking_limit_is_inclusive() {
        let cap = room();
        let equal = FixedDemand::capacity(&cap);
        assert_eq!(equal.excess(&cap), None);
        for i in 0..9 {
            let mut over = equal;
            over.lanes[i] += 1;
            over.arena_words += 1;
            assert_eq!(over.excess(&cap), Some(Excess {
                resource: Resource::Lane(i), required: equal.lanes[i] + 1, limit: equal.lanes[i],
            }));
        }
        assert_eq!(FixedDemand { arena_words: equal.arena_words + 1, ..equal }.excess(&cap), Some(Excess {
            resource: Resource::ArenaWords, required: cap.arena_words + 1, limit: cap.arena_words,
        }));
    }

    /// A batch may have several names, each after a tick of the directory's clock. One that fits neither beside the batch and that clock
    /// nor after another closing would leave a certified batch without a proof.
    #[test]
    fn a_name_fits_after_its_clock_and_after_a_closing() {
        use super::super::directory::clock::{NAME_SHAPE, NAME_WIDE_SHAPE, SHAPE};
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
        let keys = Keys::read(&dir).unwrap();
        let cap = room();
        let of = |name: &str| FixedDemand::of(&descriptor(name)).unwrap();
        for name in [NAME_SHAPE, NAME_WIDE_SHAPE] {
            let desc = descriptor(name);
            let key = ProvenKey { shapes: vec![descriptor(SHAPE).digest(), desc.digest()], asset: 0, terms: [0; 4] };
            for raw in ROOMS {
                let plan = ProgramPlan::new(&keys, raw, 0).unwrap();
                for companion in [Companion::Raw, Companion::Closing] {
                    let demand = plan.local(&desc, &key, companion).unwrap();
                    eprintln!("{name} beside {companion:?} of {raw}: {:?}", demand.pair);
                }
                assert_eq!(of(name).pair(of(SHAPE), &cap).pair(of(raw), &cap).excess(&cap), None, "{name}, its clock and {raw}");
            }
        }
    }

    #[test]
    fn only_the_installed_action_takes_the_first_position() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
        let keys = Keys::read(&dir).unwrap();
        let shapes = [WORD_SHAPE, ACT_SHAPE, PASS_SHAPE].map(|name| descriptor(name).digest());
        let act = program_call::registered_action(&shapes).unwrap();
        let key = ProvenKey { shapes: shapes.to_vec(), asset: 0, terms: [0; 4] };
        assert!(matches!(ProgramPlan::new(&keys, "small", 2), Err(ProgramRefusal::Limit(Scope::Batch,
            Excess { resource: Resource::FirstPositions, required: 2, limit: 1 }))));
        assert!(matches!(ProgramPlan::new(&keys, "closing", 0), Err(ProgramRefusal::RawRoom)));
        for raw in ROOMS {
            let plan = ProgramPlan::new(&keys, raw, 1).unwrap();
            let action = plan.deferred(act, shapes.len(), true, Companion::Raw).unwrap();
            eprintln!("credential action + {raw} {action:?}");
            let left = room().activations[LEFT as usize];
            action.check_left(left).unwrap();
            assert_eq!(action.check_left(left + 1), Err(ProgramRefusal::Limit(Scope::Pair,
                Excess { resource: Resource::Lane(LEFT as usize), required: left + 1, limit: left })));
            for wrong in [Companion::Fold, Companion::Closing] {
                let refusal = plan.deferred(act, shapes.len(), true, wrong).unwrap_err();
                eprintln!("credential action + {wrong:?} {refusal:?}");
                assert!(matches!(refusal, ProgramRefusal::Placement { first: true, .. }));
            }
            // Space by the raw batch does not authorize ordinary transport.
            let ordinary = ProgramPlan::new(&keys, raw, 0).unwrap();
            assert!(matches!(ordinary.bound(act, &key, Companion::Raw),
                Err(ProgramRefusal::Limit(Scope::Program, _) | ProgramRefusal::Descriptor)));
            let word = descriptor(WORD_SHAPE);
            assert!(matches!(plan.bound(&word, &key, Companion::Raw),
                Err(ProgramRefusal::Placement { first: false, pair_excess: None, .. })));
            let second = plan.bound(&word, &key, Companion::Closing).unwrap();
            assert_eq!(second.child, FixedDemand::of(&descriptor("closing")).unwrap());
            assert_eq!(second.pair.arena_words, word.block_words() + second.child.arena_words + second.overhead_words);
            let at_limit = WireBytes::exact(ProgramCall::MAX_BYTES);
            ordinary.place(second.program, Some(at_limit), false, Companion::Raw).unwrap();
            let one_more = WireBytes::exact(ProgramCall::MAX_BYTES + 1);
            let unknown = WireBytes { min: at_limit.min, max: one_more.max };
            let partial = ordinary.place(second.program, Some(unknown), false, Companion::Raw).unwrap();
            assert_eq!(partial.unvalidated.wire_bytes, Some(ProgramCall::MAX_BYTES));
            assert_eq!(partial.unvalidated.hash_ops, room().hash_ops);
            assert_eq!(partial.unvalidated.lanes_from_9, room().activations[9..]);
            assert_eq!(ordinary.place(second.program, Some(one_more), false, Companion::Raw),
                Err(ProgramRefusal::Limit(Scope::Program, Excess {
                    resource: Resource::WireBytes, required: one_more.min, limit: ProgramCall::MAX_BYTES,
                })));
        }
        let directory = BOUND_SHAPE_NAMES.map(descriptor);
        let registry = ProvenKey { shapes: directory.iter().map(Descriptor::digest).collect(), asset: 0, terms: [0; 4] };
        let plan = ProgramPlan::new(&keys, "open", 0).unwrap();
        assert_eq!(plan.bound(act, &registry, Companion::Raw), Err(ProgramRefusal::Registry));
        for (name, d) in BOUND_SHAPE_NAMES.into_iter().zip(&directory) {
            for companion in [Companion::Raw, Companion::Closing] {
                let predicted = plan.bound(d, &registry, companion).unwrap();
                eprintln!("{name} + {companion:?} {predicted:?}");
                assert!(!predicted.first);
                assert_eq!(predicted.program.arena_words, d.block_words());
            }
        }
    }
}
