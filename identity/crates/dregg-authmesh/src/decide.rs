//! The typed side of the linked decisions: each wrapper reads the words of this crate's grant
//! types and calls [`crate::word`].

#[allow(unused_imports)]
use crate::prelude::*;
use crate::grant::{AuthGrant, DischargeToken, ThirdPartyCaveat};
use crate::word::{self, DischargeWords, GrantWords, Target};

fn grant_words(g: &AuthGrant) -> GrantWords {
    GrantWords { root: g.root, scope: g.scope, ops_mask: g.ops_mask, offset: g.offset, cap: g.cap, expiry_era: g.expiry_era }
}

/// `attenuatesWords child parent`: everything of attenuation but the caveat inclusion.
pub(crate) fn attenuates_words(child: &AuthGrant, parent: &AuthGrant) -> bool {
    word::attenuates(&grant_words(child), &grant_words(parent))
}

/// `dischargesWords`. `bind` is `bindOf`: `0` unbound, `1` bound to this call, `2` to another.
pub(crate) fn discharges(d: &DischargeToken, caveat: &ThirdPartyCaveat, holder: u64, target: Target, bind: u8) -> bool {
    let words = DischargeWords { verifier: d.verifier, caveat_id: d.caveat_id, subject: d.subject, target_scope: d.target_scope };
    word::discharges(&words, caveat.verifier, caveat.caveat_id, holder, target, bind)
}
