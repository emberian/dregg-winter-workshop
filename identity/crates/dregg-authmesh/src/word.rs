//! The Authmesh decisions on machine words, as `PanZk.Authmesh.Decision` compiles them, with
//! the types they speak about. This module needs neither `std` nor an allocator: an on-chain
//! program links it with `default-features = false`, and the build compiles the same Lean file
//! for its target (`build.rs`). Each function here passes its words to the linked export and
//! holds no rule of its own; `PanZk.Authmesh.DecisionSound` proves each export equal to the
//! kernel's definition.

pub type PrincipalId = u64;
pub type BushelId = u64;

/// Bytes in an [`ObjectName`]: the width of an application digest.
pub const OBJECT_NAME_LEN: usize = 50;

/// The name of an object among the instances of its bushel (`PanZk.Bushel.ObjectName`): 50
/// bytes. A host names its own cells by their compact index ([`ObjectName::index`]); a verifier
/// that keeps no registry names an object by its digest or address, whole
/// ([`ObjectName::from_bytes`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObjectName(pub [u8; OBJECT_NAME_LEN]);

impl ObjectName {
    /// A host's compact instance index as a name, zero-extended (`ObjectName.index`).
    pub const fn index(i: u64) -> Self {
        let le = i.to_le_bytes();
        let mut b = [0u8; OBJECT_NAME_LEN];
        let mut k = 0;
        while k < 8 {
            b[k] = le[k];
            k += 1;
        }
        Self(b)
    }

    /// The name of up to 50 bytes, zero-padded; `None` for a longer one.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut b = [0u8; OBJECT_NAME_LEN];
        b.get_mut(..bytes.len())?.copy_from_slice(bytes);
        Some(Self(b))
    }

    /// The compact index this name is, when it is one: every byte past the eighth is zero.
    pub fn as_index(&self) -> Option<u64> {
        self.0[8..].iter().all(|&x| x == 0).then(|| u64::from_le_bytes(self.0[..8].try_into().expect("eight bytes")))
    }

    pub const fn as_bytes(&self) -> &[u8; OBJECT_NAME_LEN] {
        &self.0
    }

    /// The 7 words a name travels as in the compiled decisions (`nw`): bytes `8k .. 8k + 8`,
    /// little-endian, zero past the 50th byte.
    pub fn words(&self) -> [u64; 7] {
        let mut padded = [0u8; 56];
        padded[..OBJECT_NAME_LEN].copy_from_slice(&self.0);
        core::array::from_fn(|k| u64::from_le_bytes(padded[8 * k..8 * k + 8].try_into().expect("eight bytes")))
    }
}

/// The object a call is on (`PanZk.Bushel.Target`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Target {
    pub bushel: BushelId,
    pub instance: ObjectName,
}

impl Target {
    pub const fn new(bushel: BushelId, instance: ObjectName) -> Self {
        Self { bushel, instance }
    }

    /// The object with compact index `instance` among the instances of `bushel`.
    pub const fn index(bushel: BushelId, instance: u64) -> Self {
        Self { bushel, instance: ObjectName::index(instance) }
    }

    /// The 58 bytes of an object in every tagged message: its bushel word, then its name.
    pub fn bytes(&self) -> [u8; 8 + OBJECT_NAME_LEN] {
        let mut out = [0u8; 8 + OBJECT_NAME_LEN];
        out[..8].copy_from_slice(&self.bushel.to_le_bytes());
        out[8..].copy_from_slice(&self.instance.0);
        out
    }
}

/// The objects a grant is about (`PanZk.Bushel.GrantScope`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GrantScope {
    /// Every object: the scope of the grant a principal holds on itself.
    Any,
    /// Every instance of one bushel.
    Bushel(BushelId),
    /// One object of one bushel.
    Object(BushelId, ObjectName),
}

/// Bytes of a [`GrantScope`] in every tagged message.
pub const SCOPE_BYTES: usize = 1 + 8 + OBJECT_NAME_LEN;

impl GrantScope {
    /// The scope of the one object `target`.
    pub const fn on(target: Target) -> Self {
        GrantScope::Object(target.bushel, target.instance)
    }

    /// The tag and bushel word of a scope (`scopeTag`, `scopeB`), and the 7 words of the name it
    /// names (`scopeI`, all `0` unless it names one object).
    fn words(&self) -> (u64, u64, [u64; 7]) {
        match *self {
            GrantScope::Any => (0, 0, [0; 7]),
            GrantScope::Bushel(b) => (1, b, [0; 7]),
            GrantScope::Object(b, i) => (2, b, i.words()),
        }
    }

    /// `GrantScope.covers` (`covers64_eq`).
    pub fn covers(&self, target: Target) -> bool {
        let (tag, b, [i0, i1, i2, i3, i4, i5, i6]) = self.words();
        let [t0, t1, t2, t3, t4, t5, t6] = target.instance.words();
        dww_authmesh_covers(tag, b, i0, i1, i2, i3, i4, i5, i6, target.bushel, t0, t1, t2, t3, t4, t5, t6) != 0
    }

    /// `GrantScope.narrows`: this scope contains no target `parent` does not (`narrows64_eq`).
    pub fn narrows(&self, parent: &GrantScope) -> bool {
        let (ctag, cb, [c0, c1, c2, c3, c4, c5, c6]) = self.words();
        let (ptag, pb, [p0, p1, p2, p3, p4, p5, p6]) = parent.words();
        dww_authmesh_narrows(ctag, cb, c0, c1, c2, c3, c4, c5, c6, ptag, pb, p0, p1, p2, p3, p4, p5, p6) != 0
    }

    /// The 59 bytes of a scope in every tagged message: its tag, its bushel word and its name,
    /// zero where the scope has none.
    pub fn bytes(&self) -> [u8; SCOPE_BYTES] {
        let mut out = [0u8; SCOPE_BYTES];
        match *self {
            GrantScope::Any => {}
            GrantScope::Bushel(b) => {
                out[0] = 1;
                out[1..9].copy_from_slice(&b.to_le_bytes());
            }
            GrantScope::Object(b, i) => {
                out[0] = 2;
                out[1..9].copy_from_slice(&b.to_le_bytes());
                out[9..].copy_from_slice(&i.0);
            }
        }
        out
    }

    /// Read the bytes of [`GrantScope::bytes`]; `None` for any other bytes.
    pub fn from_bytes(b: &[u8; SCOPE_BYTES]) -> Option<Self> {
        let bushel = u64::from_le_bytes(b[1..9].try_into().expect("eight bytes"));
        let scope = match b[0] {
            0 => GrantScope::Any,
            1 => GrantScope::Bushel(bushel),
            2 => GrantScope::Object(bushel, ObjectName(b[9..].try_into().expect("fifty bytes"))),
            _ => return None,
        };
        (scope.bytes() == *b).then_some(scope)
    }
}

unsafe extern "C" {
    safe fn dww_authmesh_covers(
        tag: u64, b: u64, i0: u64, i1: u64, i2: u64, i3: u64, i4: u64, i5: u64, i6: u64, tb: u64, t0: u64, t1: u64, t2: u64,
        t3: u64, t4: u64, t5: u64, t6: u64,
    ) -> u8;
    safe fn dww_authmesh_narrows(
        ctag: u64, cb: u64, c0: u64, c1: u64, c2: u64, c3: u64, c4: u64, c5: u64, c6: u64, ptag: u64, pb: u64, p0: u64,
        p1: u64, p2: u64, p3: u64, p4: u64, p5: u64, p6: u64,
    ) -> u8;
    safe fn dww_authmesh_permits(mask: u64, bit: u64) -> u8;
    safe fn dww_authmesh_live(era: u64, expiry: u64) -> u8;
    safe fn dww_authmesh_slice_fits(offset: u64, cap: u64) -> u8;
    safe fn dww_authmesh_attenuates(
        croot: u64, ctag: u64, cb: u64, c0: u64, c1: u64, c2: u64, c3: u64, c4: u64, c5: u64, c6: u64, cmask: u64, coff: u64,
        ccap: u64, cexp: u64, proot: u64, ptag: u64, pb: u64, p0: u64, p1: u64, p2: u64, p3: u64, p4: u64, p5: u64, p6: u64,
        pmask: u64, poff: u64, pcap: u64, pexp: u64,
    ) -> u8;
    safe fn dww_authmesh_discharges(
        dver: u64, dcav: u64, dsubj: u64, dtag: u64, db: u64, d0: u64, d1: u64, d2: u64, d3: u64, d4: u64, d5: u64, d6: u64,
        cver: u64, ccav: u64, holder: u64, tb: u64, t0: u64, t1: u64, t2: u64, t3: u64, t4: u64, t5: u64, t6: u64, bind: u8,
    ) -> u8;
    safe fn dww_authmesh_acts_for(
        caller: u64, root: u64, mask: u64, bit: u64, applies: u8, amp: u8, rule_root: u64, sealer: u64, unsealer: u64,
        yields: u64, comp_root: u64, comp_mask: u64, comp_applies: u8,
    ) -> u64;
    safe fn dww_authmesh_acts_for_self(
        ctb: u64, c0: u64, c1: u64, c2: u64, c3: u64, c4: u64, c5: u64, c6: u64, tb: u64, t0: u64, t1: u64, t2: u64, t3: u64,
        t4: u64, t5: u64, t6: u64, caller: u64, root: u64, mask: u64, bit: u64, applies: u8, amp: u8, rule_root: u64,
        sealer: u64, unsealer: u64, yields: u64, comp_root: u64, comp_mask: u64, comp_applies: u8,
    ) -> u64;
    safe fn dww_authmesh_gate_frame(
        gtag: u64, gb: u64, g0: u64, g1: u64, g2: u64, g3: u64, g4: u64, g5: u64, g6: u64, tb: u64, t0: u64, t1: u64, t2: u64,
        t3: u64, t4: u64, t5: u64, t6: u64, ctb: u64, c0: u64, c1: u64, c2: u64, c3: u64, c4: u64, c5: u64, c6: u64, era: u64,
        max_era: u64,
    ) -> u8;
    safe fn dww_authmesh_gate_requires_ops(mask: u64) -> u8;
    safe fn dww_authmesh_debit(cap: u64, spent: u64, amount: u64) -> u64;
    safe fn dww_authmesh_charge_fits(cap: u64, spent: u64, amount: u64) -> u8;
    safe fn dww_authmesh_spend_admits(
        era: u64, expiry: u64, tag: u64, b: u64, i0: u64, i1: u64, i2: u64, i3: u64, i4: u64, i5: u64, i6: u64, tb: u64,
        t0: u64, t1: u64, t2: u64, t3: u64, t4: u64, t5: u64, t6: u64, mask: u64, bit: u64, cap: u64, spent: u64, amount: u64,
    ) -> u8;
    safe fn dww_authmesh_spend_clause(
        era: u64, expiry: u64, tag: u64, b: u64, i0: u64, i1: u64, i2: u64, i3: u64, i4: u64, i5: u64, i6: u64, tb: u64,
        t0: u64, t1: u64, t2: u64, t3: u64, t4: u64, t5: u64, t6: u64, mask: u64, bit: u64, cap: u64, spent: u64, amount: u64,
    ) -> u8;
    safe fn dww_authmesh_delegate_slot(
        attenuates: u8, cap_holder: u64, actor: u64, child_holder: u64, via_root: u64, dst_slot: u64, slots: u64,
        dst_empty: u8,
    ) -> u8;
    safe fn dww_authmesh_invoke_slot(
        holder: u64, actor: u64, mask: u64, bit: u64, tag: u64, b: u64, i0: u64, i1: u64, i2: u64, i3: u64, i4: u64, i5: u64,
        i6: u64, tb: u64, t0: u64, t1: u64, t2: u64, t3: u64, t4: u64, t5: u64, t6: u64,
    ) -> u8;
    safe fn dww_authmesh_mount(
        auth: u64, mask: u64, c0: u64, c1: u64, c2: u64, c3: u64, o0: u64, o1: u64, o2: u64, o3: u64,
    ) -> u64;
    safe fn dww_authmesh_route(auth: u64, kind: u64, ops: u64) -> u64;
}

/// `permits64`: operation `bit` is in `mask`. No word has a bit 64.
pub fn permits(mask: u64, bit: u64) -> bool {
    dww_authmesh_permits(mask, bit) != 0
}

/// The kinds of slot of a name's record, and the right that an authority over a path has to each: bit `63 - kind`.
/// Bits `0..58` of an authority are the operations of an agent's port (`PanZk.Authmesh.Decision`, `routeRight`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum Route {
    Pay = 0,
    Custody = 1,
    Chain = 2,
    Agent = 3,
    Guard = 4,
    Mount = 5,
}

impl Route {
    /// The authority that has this right alone.
    pub const fn right(self) -> u64 {
        1 << (63 - self as u64)
    }
}

fn pin_words(p: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|k| u64::from_le_bytes(p[8 * k..8 * k + 8].try_into().expect("eight bytes")))
}

/// `mount64` (`PanZk.Zkvm.DirectoryTree`): the authority under a mount with mask `mask` of the principal `child`, for the
/// record owned by `owner`, reached with the authority `auth`; `0` allows nothing.
pub fn mount(auth: u64, mask: u64, child: &[u8; 32], owner: &[u8; 32]) -> u64 {
    let ([c0, c1, c2, c3], [o0, o1, o2, o3]) = (pin_words(child), pin_words(owner));
    dww_authmesh_mount(auth, mask, c0, c1, c2, c3, o0, o1, o2, o3)
}

/// `route64`: what `auth` allows at a slot of kind `route`, whose own mask is `ops` if it is an agent's port.
pub fn route(auth: u64, route: Route, ops: u64) -> u64 {
    dww_authmesh_route(auth, route as u64, ops)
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
    let (ctag, cb, [c0, c1, c2, c3, c4, c5, c6]) = child.scope.words();
    let (ptag, pb, [p0, p1, p2, p3, p4, p5, p6]) = parent.scope.words();
    dww_authmesh_attenuates(
        child.root,
        ctag,
        cb,
        c0,
        c1,
        c2,
        c3,
        c4,
        c5,
        c6,
        child.ops_mask,
        child.offset,
        child.cap,
        child.expiry_era,
        parent.root,
        ptag,
        pb,
        p0,
        p1,
        p2,
        p3,
        p4,
        p5,
        p6,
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
    let (dtag, db, [d0, d1, d2, d3, d4, d5, d6]) = d.target_scope.words();
    let [t0, t1, t2, t3, t4, t5, t6] = target.instance.words();
    dww_authmesh_discharges(
        d.verifier,
        d.caveat_id,
        d.subject,
        dtag,
        db,
        d0,
        d1,
        d2,
        d3,
        d4,
        d5,
        d6,
        verifier,
        caveat_id,
        holder,
        target.bushel,
        t0,
        t1,
        t2,
        t3,
        t4,
        t5,
        t6,
        bind,
    ) != 0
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
    let [c0, c1, c2, c3, c4, c5, c6] = on.instance.words();
    let [t0, t1, t2, t3, t4, t5, t6] = asked.instance.words();
    dww_authmesh_acts_for_self(
        on.bushel,
        c0,
        c1,
        c2,
        c3,
        c4,
        c5,
        c6,
        asked.bushel,
        t0,
        t1,
        t2,
        t3,
        t4,
        t5,
        t6,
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
    let (gtag, gb, [g0, g1, g2, g3, g4, g5, g6]) = scope.words();
    let [t0, t1, t2, t3, t4, t5, t6] = asked.instance.words();
    let [c0, c1, c2, c3, c4, c5, c6] = on.instance.words();
    dww_authmesh_gate_frame(
        gtag,
        gb,
        g0,
        g1,
        g2,
        g3,
        g4,
        g5,
        g6,
        asked.bushel,
        t0,
        t1,
        t2,
        t3,
        t4,
        t5,
        t6,
        on.bushel,
        c0,
        c1,
        c2,
        c3,
        c4,
        c5,
        c6,
        era,
        max_era,
    ) != 0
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
    let (tag, b, [i0, i1, i2, i3, i4, i5, i6]) = g.scope.words();
    let [t0, t1, t2, t3, t4, t5, t6] = target.instance.words();
    dww_authmesh_spend_admits(
        era,
        g.expiry_era,
        tag,
        b,
        i0,
        i1,
        i2,
        i3,
        i4,
        i5,
        i6,
        target.bushel,
        t0,
        t1,
        t2,
        t3,
        t4,
        t5,
        t6,
        g.ops_mask,
        bit,
        g.cap,
        spent,
        amount,
    ) != 0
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
    let (tag, b, [i0, i1, i2, i3, i4, i5, i6]) = g.scope.words();
    let [t0, t1, t2, t3, t4, t5, t6] = target.instance.words();
    let clause = dww_authmesh_spend_clause(
        era,
        g.expiry_era,
        tag,
        b,
        i0,
        i1,
        i2,
        i3,
        i4,
        i5,
        i6,
        target.bushel,
        t0,
        t1,
        t2,
        t3,
        t4,
        t5,
        t6,
        g.ops_mask,
        bit,
        g.cap,
        spent,
        amount,
    );
    match clause {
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
    let (tag, b, [i0, i1, i2, i3, i4, i5, i6]) = scope.words();
    let [t0, t1, t2, t3, t4, t5, t6] = target.instance.words();
    let refusal = dww_authmesh_invoke_slot(
        holder,
        actor,
        mask,
        bit,
        tag,
        b,
        i0,
        i1,
        i2,
        i3,
        i4,
        i5,
        i6,
        target.bushel,
        t0,
        t1,
        t2,
        t3,
        t4,
        t5,
        t6,
    );
    match refusal {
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
