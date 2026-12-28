// SPDX-License-Identifier: AGPL-3.0-or-later
//! Web accounts: what the directory's proofs know one by, and where its owner publishes a challenge.
//!
//! This file can also be included in a wallet without depending on the rest of the directory.

use dsig_field::keccak::turboshake256;

fn identity_under(scope: &[&[u8]], handle: &[u8]) -> [u8; 32] {
    let len: usize = scope.iter().map(|p| p.len()).sum();
    let mut input = b"DRGNAME/WEB/IDENTITY/v1".to_vec();
    input.extend_from_slice(&(len as u64).to_le_bytes());
    for p in scope {
        input.extend_from_slice(p);
    }
    input.extend_from_slice(handle);
    let mut out = [0; 32];
    turboshake256(&input, 0x1f, &mut out);
    out
}

/// The account `handle` in the committee's scope `WEB:<origin>`.
pub fn identity(scope: &[u8], handle: &[u8]) -> [u8; 32] {
    identity_under(&[scope], handle)
}

/// The web account `handle` of `origin`, as the directory's proofs and the policy of a gift name it.
pub fn identity_of(origin: &str, handle: &str) -> [u8; 32] {
    identity_under(&[b"WEB:", origin.as_bytes()], handle.as_bytes())
}

/// Where the owner of a web account publishes a challenge. The notaries witness one GET of `path` at `host`, and the text at `field`
/// of the JSON that it answers has to be the challenge and nothing else.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Profile {
    pub host: String,
    pub path: String,
    pub field: &'static str,
    /// What the owner is asked to do, in a sentence that the challenge follows.
    pub publish: String,
    /// Why nobody can witness this site now. Then no gift is sent there, for nobody could claim it.
    pub closed: Option<&'static str>,
}

/// The one place that says so, for the ledger's check, the notaries' request and the page. The caller has checked the origin and the handle.
pub fn profile(origin: &str, handle: &str) -> Profile {
    match origin {
        "github.com" => Profile {
            host: "api.github.com".into(),
            path: format!("/users/{handle}"),
            field: "bio",
            publish: "Make this text your whole GitHub bio. You can change it back afterwards.".into(),
            closed: Some("GitHub accounts cannot be checked yet, so nobody could claim a gift or a name with one."),
        },
        "bsky.network" => Profile {
            host: "public.api.bsky.app".into(),
            path: format!("/xrpc/app.bsky.actor.getProfile?actor={handle}"),
            field: "description",
            publish: "Make this text your whole Bluesky description. You can change it back afterwards.".into(),
            closed: None,
        },
        _ => {
            let path = format!("/.well-known/dregg/{handle}.json");
            Profile {
                host: origin.into(),
                publish: format!("Publish a file at https://{origin}{path} that is JSON, with this text in its field \"challenge\"."),
                path,
                field: "challenge",
                closed: None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_scope_and_an_origin_are_one_identity() {
        assert_eq!(identity(b"WEB:bsky.network", b"bob.bsky.social"), identity_of("bsky.network", "bob.bsky.social"));
        assert_ne!(identity_of("a.example", "bbob"), identity_of("a.exampleb", "bob"));
    }

    #[test]
    fn the_sentence_names_the_file_that_the_notaries_ask_for() {
        let p = profile("bob.example", "bob");
        assert_eq!((p.host.as_str(), p.path.as_str(), p.field, p.closed), ("bob.example", "/.well-known/dregg/bob.json", "challenge", None));
        assert!(p.publish.contains(&format!("https://{}{}", p.host, p.path)));
        let blue = profile("bsky.network", "bob.bsky.social");
        assert_eq!((blue.host.as_str(), blue.path.as_str(), blue.field, blue.closed),
            ("public.api.bsky.app", "/xrpc/app.bsky.actor.getProfile?actor=bob.bsky.social", "description", None));
        assert!(profile("github.com", "octocat").closed.is_some());
    }
}
