//! The linked decisions of `PanZk.Authmesh.Decision`. This module is the only place the crate
//! calls them, and holds no rule of its own: each wrapper passes the words of its arguments.

use crate::grant::{AuthGrant, DischargeToken, GrantScope, Target, ThirdPartyCaveat};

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
    safe fn dww_authmesh_debit(cap: u64, spent: u64, amount: u64) -> u64;
    safe fn dww_authmesh_charge_fits(cap: u64, spent: u64, amount: u64) -> u8;
}

/// The three words of a scope (`scopeTag`, `scopeB`, `scopeI`).
pub(crate) fn scope_words(scope: &GrantScope) -> [u64; 3] {
    match *scope {
        GrantScope::Any => [0, 0, 0],
        GrantScope::Bushel(b) => [1, b, 0],
        GrantScope::Object(b, i) => [2, b, i],
    }
}

pub(crate) fn covers(scope: &GrantScope, target: Target) -> bool {
    let [tag, b, i] = scope_words(scope);
    dww_authmesh_covers(tag, b, i, target.0, target.1) != 0
}

pub(crate) fn narrows(child: &GrantScope, parent: &GrantScope) -> bool {
    let [ctag, cb, ci] = scope_words(child);
    let [ptag, pb, pi] = scope_words(parent);
    dww_authmesh_narrows(ctag, cb, ci, ptag, pb, pi) != 0
}

pub(crate) fn permits(mask: u64, bit: u64) -> bool {
    dww_authmesh_permits(mask, bit) != 0
}

pub(crate) fn live(era: u64, expiry: u64) -> bool {
    dww_authmesh_live(era, expiry) != 0
}

pub(crate) fn slice_fits(offset: u64, cap: u64) -> bool {
    dww_authmesh_slice_fits(offset, cap) != 0
}

/// `attenuatesWords child parent`: everything of attenuation but the caveat inclusion.
pub(crate) fn attenuates_words(child: &AuthGrant, parent: &AuthGrant) -> bool {
    let [ctag, cb, ci] = scope_words(&child.scope);
    let [ptag, pb, pi] = scope_words(&parent.scope);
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

/// `dischargesWords`. `bind` is `bindOf`: `0` unbound, `1` bound to this call, `2` to another.
pub(crate) fn discharges(d: &DischargeToken, caveat: &ThirdPartyCaveat, holder: u64, target: Target, bind: u8) -> bool {
    let [dtag, db, di] = scope_words(&d.target_scope);
    dww_authmesh_discharges(
        d.verifier,
        d.caveat_id,
        d.subject,
        dtag,
        db,
        di,
        caveat.verifier,
        caveat.caveat_id,
        holder,
        target.0,
        target.1,
        bind,
    ) != 0
}

/// What a caller presented besides its grant, as `actsFor64` takes it.
#[derive(Clone, Copy, Default)]
pub(crate) struct AmpWords {
    pub amp: bool,
    pub rule_root: u64,
    pub sealer: u64,
    pub unsealer: u64,
    pub yields: u64,
    pub comp_root: u64,
    pub comp_mask: u64,
    pub comp_applies: bool,
}

pub(crate) fn acts_for(caller: u64, root: u64, mask: u64, bit: u64, applies: bool, a: AmpWords) -> u64 {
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

pub(crate) fn acts_for_self(on: Target, asked: Target, caller: u64, root: u64, mask: u64, bit: u64, applies: bool, a: AmpWords) -> u64 {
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

pub(crate) fn gate_frame(scope: &GrantScope, asked: Target, on: Target, era: u64, max_era: u64) -> bool {
    let [gtag, gb, gi] = scope_words(scope);
    dww_authmesh_gate_frame(gtag, gb, gi, asked.0, asked.1, on.0, on.1, era, max_era) != 0
}

/// `debit64`: the meter after the debit, or `0` when it is refused.
pub(crate) fn debit(cap: u64, spent: u64, amount: u64) -> u64 {
    dww_authmesh_debit(cap, spent, amount)
}

/// `chargeFits64`: a charge of `amount`, possibly none, keeps the used prefix inside the slice.
pub(crate) fn charge_fits(cap: u64, spent: u64, amount: u64) -> bool {
    dww_authmesh_charge_fits(cap, spent, amount) != 0
}
