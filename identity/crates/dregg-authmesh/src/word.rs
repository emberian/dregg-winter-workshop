//! The Authmesh decisions on machine words, as `PanZk.Authmesh.Decision` compiles them, with
//! the types they speak about. This module needs neither `std` nor an allocator: an on-chain
//! program links it with `default-features = false`, and the build compiles the same Lean file
//! for its target (`build.rs`). Each function here passes its words to the linked export and
//! holds no rule of its own; `PanZk.Authmesh.DecisionSound` proves each export equal to the
//! kernel's definition.

pub type PrincipalId = u64;
pub type BushelId = u64;
pub type InstanceId = u64;

/// The object a call is on (`PanZk.Bushel.Target`).
pub type Target = (BushelId, InstanceId);

/// The objects a grant is about (`PanZk.Bushel.GrantScope`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrantScope {
    /// Every object: the scope of the grant a principal holds on itself.
    Any,
    /// Every instance of one bushel.
    Bushel(BushelId),
    /// One instance of one bushel.
    Object(BushelId, InstanceId),
}

impl GrantScope {
    /// The three words of a scope (`scopeTag`, `scopeB`, `scopeI`).
    pub fn words(&self) -> [u64; 3] {
        match *self {
            GrantScope::Any => [0, 0, 0],
            GrantScope::Bushel(b) => [1, b, 0],
            GrantScope::Object(b, i) => [2, b, i],
        }
    }

    /// `GrantScope.covers` (`covers64_eq`).
    pub fn covers(&self, target: Target) -> bool {
        let [tag, b, i] = self.words();
        dww_authmesh_covers(tag, b, i, target.0, target.1) != 0
    }

    /// `GrantScope.narrows`: this scope contains no target `parent` does not (`narrows64_eq`).
    pub fn narrows(&self, parent: &GrantScope) -> bool {
        let [ctag, cb, ci] = self.words();
        let [ptag, pb, pi] = parent.words();
        dww_authmesh_narrows(ctag, cb, ci, ptag, pb, pi) != 0
    }

    /// The 17 bytes of a scope in every tagged message: its tag, then its two words.
    pub fn bytes(&self) -> [u8; 17] {
        let [tag, b, i] = self.words();
        let mut out = [tag as u8; 17];
        out[1..9].copy_from_slice(&b.to_le_bytes());
        out[9..].copy_from_slice(&i.to_le_bytes());
        out
    }
}

unsafe extern "C" {
    safe fn dww_authmesh_covers(tag: u64, b: u64, i: u64, tb: u64, ti: u64) -> u8;
    safe fn dww_authmesh_narrows(ctag: u64, cb: u64, ci: u64, ptag: u64, pb: u64, pi: u64) -> u8;
    safe fn dww_authmesh_permits(mask: u64, bit: u64) -> u8;
    safe fn dww_authmesh_live(era: u64, expiry: u64) -> u8;
    safe fn dww_authmesh_slice_fits(offset: u64, cap: u64) -> u8;
    safe fn dww_authmesh_attenuates(
        croot: u64,
        ctag: u64,
        cb: u64,
        ci: u64,
        cmask: u64,
        coff: u64,
        ccap: u64,
        cexp: u64,
        proot: u64,
        ptag: u64,
        pb: u64,
        pi: u64,
        pmask: u64,
        poff: u64,
        pcap: u64,
        pexp: u64,
    ) -> u8;
    safe fn dww_authmesh_discharges(
        dver: u64,
        dcav: u64,
        dsubj: u64,
        dtag: u64,
        db: u64,
        di: u64,
        cver: u64,
        ccav: u64,
        holder: u64,
        tb: u64,
        ti: u64,
        bind: u8,
    ) -> u8;
    safe fn dww_authmesh_acts_for(
        caller: u64,
        root: u64,
        mask: u64,
        bit: u64,
        applies: u8,
        amp: u8,
        rule_root: u64,
        sealer: u64,
        unsealer: u64,
        yields: u64,
        comp_root: u64,
        comp_mask: u64,
        comp_applies: u8,
    ) -> u64;
    safe fn dww_authmesh_acts_for_self(
        ctb: u64,
        cti: u64,
        tb: u64,
        ti: u64,
        caller: u64,
        root: u64,
        mask: u64,
        bit: u64,
        applies: u8,
        amp: u8,
        rule_root: u64,
        sealer: u64,
        unsealer: u64,
        yields: u64,
        comp_root: u64,
        comp_mask: u64,
        comp_applies: u8,
    ) -> u64;
    safe fn dww_authmesh_gate_frame(
        gtag: u64,
        gb: u64,
        gi: u64,
        tb: u64,
        ti: u64,
        ctb: u64,
        cti: u64,
        era: u64,
        max_era: u64,
    ) -> u8;
    safe fn dww_authmesh_gate_requires_ops(mask: u64) -> u8;
    safe fn dww_authmesh_debit(cap: u64, spent: u64, amount: u64) -> u64;
    safe fn dww_authmesh_charge_fits(cap: u64, spent: u64, amount: u64) -> u8;
    safe fn dww_authmesh_spend_admits(
        era: u64,
        expiry: u64,
        tag: u64,
        b: u64,
        i: u64,
        tb: u64,
        ti: u64,
        mask: u64,
        bit: u64,
        cap: u64,
        spent: u64,
        amount: u64,
    ) -> u8;
    safe fn dww_authmesh_spend_clause(
        era: u64,
        expiry: u64,
        tag: u64,
        b: u64,
        i: u64,
        tb: u64,
        ti: u64,
        mask: u64,
        bit: u64,
        cap: u64,
        spent: u64,
        amount: u64,
    ) -> u8;
    safe fn dww_authmesh_delegate_slot(
        attenuates: u8,
        cap_holder: u64,
        actor: u64,
        child_holder: u64,
        via_root: u64,
        dst_slot: u64,
        slots: u64,
        dst_empty: u8,
    ) -> u8;
    safe fn dww_authmesh_invoke_slot(
        holder: u64,
        actor: u64,
        mask: u64,
        bit: u64,
        tag: u64,
        b: u64,
        i: u64,
        tb: u64,
        ti: u64,
    ) -> u8;
}

/// `permits64`: operation `bit` is in `mask`. No word has a bit 64.
pub fn permits(mask: u64, bit: u64) -> bool {
    dww_authmesh_permits(mask, bit) != 0
}

/// `live64`: something good until `expiry` is still good at `era`.
pub fn live(era: u64, expiry: u64) -> bool {
    dww_authmesh_live(era, expiry) != 0
}

/// `sliceFits64`: the slice `[offset, offset + cap)` ends within a word.
pub fn slice_fits(offset: u64, cap: u64) -> bool {
    dww_authmesh_slice_fits(offset, cap) != 0
}

/// The words of a grant that attenuation compares (everything but its caveats).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GrantWords {
    pub root: PrincipalId,
    pub scope: GrantScope,
    pub ops_mask: u64,
    pub offset: u64,
    pub cap: u64,
    pub expiry_era: u64,
}

/// `attenuates64` (`attenuatesWords_iff`): every clause of `Attenuates child parent` but the
/// inclusion of the parent's caveats in the child's, with both slices inside a word.
pub fn attenuates(child: &GrantWords, parent: &GrantWords) -> bool {
    let [ctag, cb, ci] = child.scope.words();
    let [ptag, pb, pi] = parent.scope.words();
    dww_authmesh_attenuates(
        child.root,
        ctag,
        cb,
        ci,
        child.ops_mask,
        child.offset,
        child.cap,
        child.expiry_era,
        parent.root,
        ptag,
        pb,
        pi,
        parent.ops_mask,
        parent.offset,
        parent.cap,
        parent.expiry_era,
    ) != 0
}

/// A discharge token's words (`DischargeToken` without its nonce, expiry and binding).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DischargeWords {
    pub verifier: PrincipalId,
    pub caveat_id: u64,
    pub subject: PrincipalId,
    pub target_scope: GrantScope,
}

/// `discharges64` (`dischargesWords_eq`): the token answers the caveat `(verifier, caveat_id)`
/// for `holder` on `target`. `bind` is `bindOf`: `0` the token is bound to no call, `1` to the
/// call being decided, `2` to another call.
pub fn discharges(d: &DischargeWords, verifier: PrincipalId, caveat_id: u64, holder: PrincipalId, target: Target, bind: u8) -> bool {
    let [dtag, db, di] = d.target_scope.words();
    dww_authmesh_discharges(d.verifier, d.caveat_id, d.subject, dtag, db, di, verifier, caveat_id, holder, target.0, target.1, bind) != 0
}

/// What a caller presented besides its grant, as `actsFor64` takes it: a rule
/// `(rule_root, sealer, unsealer, yields)` and a companion grant `(comp_root, comp_mask)` that
/// applies (`comp_applies`) or not. `Default` is "presented none".
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AmpWords {
    pub amp: bool,
    pub rule_root: u64,
    pub sealer: u64,
    pub unsealer: u64,
    pub yields: u64,
    pub comp_root: u64,
    pub comp_mask: u64,
    pub comp_applies: bool,
}

/// `actsFor64` (`actsFor64_eq_of_none`, `actsFor64_eq_of_some`): the principal operation `bit`
/// is done for, `root` when the grant (which `applies`) confers it directly or by the rule, the
/// caller otherwise.
pub fn acts_for(caller: u64, root: u64, mask: u64, bit: u64, applies: bool, a: AmpWords) -> u64 {
    dww_authmesh_acts_for(
        caller,
        root,
        mask,
        bit,
        applies as u8,
        a.amp as u8,
        a.rule_root,
        a.sealer,
        a.unsealer,
        a.yields,
        a.comp_root,
        a.comp_mask,
        a.comp_applies as u8,
    )
}

/// `actsForSelf64` (`actsForSelf64_eq_of_none`, `actsForSelf64_eq_of_some`): `acts_for` asked
/// about the object `asked` by a context on the object `on`; the caller when they differ.
pub fn acts_for_self(on: Target, asked: Target, caller: u64, root: u64, mask: u64, bit: u64, applies: bool, a: AmpWords) -> u64 {
    dww_authmesh_acts_for_self(
        on.0,
        on.1,
        asked.0,
        asked.1,
        caller,
        root,
        mask,
        bit,
        applies as u8,
        a.amp as u8,
        a.rule_root,
        a.sealer,
        a.unsealer,
        a.yields,
        a.comp_root,
        a.comp_mask,
        a.comp_applies as u8,
    )
}

/// `gateFrame64` (`gateFrame64_iff`): a context on `on`, verified at `era`, is asked about
/// `asked`, which the gate's `scope` covers, no later than `max_era`.
pub fn gate_frame(scope: &GrantScope, asked: Target, on: Target, era: u64, max_era: u64) -> bool {
    let [gtag, gb, gi] = scope.words();
    dww_authmesh_gate_frame(gtag, gb, gi, asked.0, asked.1, on.0, on.1, era, max_era) != 0
}

/// `gateRequiresOps64` (`gateRequiresOps64_iff`): a gate whose required-operations mask is
/// `mask` requires an operation (`AuthmeshPolicyGate.RequiresOps`), so only a context acting
/// for its root satisfies it (`satisfiedBy_actsFor_root`).
pub fn gate_requires_ops(mask: u64) -> bool {
    dww_authmesh_gate_requires_ops(mask) != 0
}

/// The words of a grant a spend is decided on: its scope, operations, slice length and expiry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpendWords {
    pub scope: GrantScope,
    pub ops_mask: u64,
    pub cap: u64,
    pub expiry_era: u64,
}

/// `spendAdmits64` (`spendAdmits64_iff`): a grant with words `g` admits a charge of `amount`
/// units, `spent` of its slice being used, on `target` for operation `bit` at `era`: it is still
/// good at `era`, its scope covers `target`, its mask has `bit`, and the charge fits its slice.
pub fn spend_admits(g: &SpendWords, era: u64, target: Target, bit: u64, spent: u64, amount: u64) -> bool {
    let [tag, b, i] = g.scope.words();
    dww_authmesh_spend_admits(era, g.expiry_era, tag, b, i, target.0, target.1, g.ops_mask, bit, g.cap, spent, amount) != 0
}

/// The clause of [`spend_admits`] a charge fails first, so that a refusal names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpendClause {
    /// The grant expired before the era.
    Expired,
    /// Its scope does not contain the object.
    Scope,
    /// Its mask lacks the operation.
    Operation,
    /// The charge does not fit what is left of its slice.
    Budget,
}

/// `spendClause64` (`spendClause64_eq`): `Ok` exactly when [`spend_admits`] admits the charge
/// (`spendClause64_eq_zero_iff`), otherwise the first clause that fails, in the order expiry,
/// scope, operation, slice.
pub fn spend_clause(g: &SpendWords, era: u64, target: Target, bit: u64, spent: u64, amount: u64) -> Result<(), SpendClause> {
    let [tag, b, i] = g.scope.words();
    match dww_authmesh_spend_clause(era, g.expiry_era, tag, b, i, target.0, target.1, g.ops_mask, bit, g.cap, spent, amount) {
        0 => Ok(()),
        1 => Err(SpendClause::Expired),
        2 => Err(SpendClause::Scope),
        3 => Err(SpendClause::Operation),
        _ => Err(SpendClause::Budget),
    }
}

/// Why a turn on a capability table is refused: the first clause of `delegateSlot64` or
/// `invokeSlot64` that fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlotRefusal {
    /// The child does not attenuate the capability it is cut from.
    NotAnAttenuation,
    /// The capability in the slot is not the actor's.
    NotHolder,
    /// The child names a holder other than the object the `via` capability points to.
    WrongRecipient,
    SlotOutOfRange,
    SlotTaken,
    NotPermitted,
    OutOfScope,
}

/// `delegateSlot64` (`delegateSlot_isSome_iff`): the guard of a delegation turn of a capability
/// table. `attenuates` is whether the child attenuates the capability in the actor's cap slot,
/// `cap_holder` that capability's holder, `child_holder` the child's holder, `via_root` the root
/// of the capability in the actor's via slot, `dst_slot` the recipient's slot of `slots`, and
/// `dst_empty` whether it is empty.
#[allow(clippy::too_many_arguments)]
pub fn delegate_slot(
    attenuates: bool,
    cap_holder: PrincipalId,
    actor: PrincipalId,
    child_holder: PrincipalId,
    via_root: PrincipalId,
    dst_slot: u64,
    slots: u64,
    dst_empty: bool,
) -> Result<(), SlotRefusal> {
    match dww_authmesh_delegate_slot(attenuates as u8, cap_holder, actor, child_holder, via_root, dst_slot, slots, dst_empty as u8) {
        0 => Ok(()),
        1 => Err(SlotRefusal::NotAnAttenuation),
        2 => Err(SlotRefusal::NotHolder),
        3 => Err(SlotRefusal::WrongRecipient),
        4 => Err(SlotRefusal::SlotOutOfRange),
        _ => Err(SlotRefusal::SlotTaken),
    }
}

/// `invokeSlot64` (`invokeViaSlot_isSome_iff`): the guard of an invocation through a slot whose
/// grant has holder `holder`, mask `mask` and `scope`, by `actor`, of operation `bit` on `target`.
pub fn invoke_slot(holder: PrincipalId, actor: PrincipalId, mask: u64, bit: u64, scope: &GrantScope, target: Target) -> Result<(), SlotRefusal> {
    let [tag, b, i] = scope.words();
    match dww_authmesh_invoke_slot(holder, actor, mask, bit, tag, b, i, target.0, target.1) {
        0 => Ok(()),
        1 => Err(SlotRefusal::NotHolder),
        2 => Err(SlotRefusal::NotPermitted),
        _ => Err(SlotRefusal::OutOfScope),
    }
}

/// The used prefix of a grant's budget slice (`Decision.meter`): `spent` units of its `cap`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Meter {
    spent: u64,
}

impl Meter {
    /// A meter with `spent` units already used.
    pub fn at(spent: u64) -> Self {
        Self { spent }
    }

    pub fn spent(&self) -> u64 {
        self.spent
    }

    /// Debit `amount` units of a slice of length `cap` (`debit64`): admitted when the amount is
    /// positive and the used prefix stays inside the slice. However many debits a meter admits,
    /// they sum to at most `cap` (`meter_sum`).
    pub fn debit_within(&mut self, cap: u64, amount: u64) -> bool {
        let next = dww_authmesh_debit(cap, self.spent, amount);
        if next == 0 {
            return false;
        }
        self.spent = next;
        true
    }

    /// Charge `amount` units, possibly none, of a slice of length `cap` (`chargeFits64_iff`):
    /// admitted when the used prefix with the charge added stays inside the slice. A meter
    /// already past the slice admits no charge, not even an empty one.
    pub fn charge_within(&mut self, cap: u64, amount: u64) -> bool {
        if dww_authmesh_charge_fits(cap, self.spent, amount) == 0 {
            return false;
        }
        self.spent += amount;
        true
    }
}
