use dsig_calltree::{PublicAction, TranscriptSigner};

pub(super) fn issue(
    signer: &mut TranscriptSigner,
    form: &[u8; 50],
    action: &PublicAction,
    manifest: &[u8],
) -> Vec<u8> {
    dreggference_sdk::calltree_delivery::issuer::issue(signer, form, action, manifest)
        .expect("issue the approved local action")
}
