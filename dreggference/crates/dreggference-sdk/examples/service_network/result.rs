//! Private token delivery, separate from the shareable aggregate accounting.
//! The caller supplies audited tokens and an independently retained digest.
use super::{bill::save_new, Result};
use dreggference_wire::receipt::sha256;
use std::{env, fs, path::{Path, PathBuf}};

pub(super) fn token_digest(tokens: &[u32]) -> [u8; 32] {
    let mut bytes = Vec::with_capacity(8 + tokens.len() * 4);
    bytes.extend_from_slice(&(tokens.len() as u64).to_le_bytes());
    for token in tokens { bytes.extend_from_slice(&token.to_le_bytes()); }
    sha256(&[b"dregg.service.result.v1/tokens", &bytes])
}
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
fn destination(path: &Path) -> Result<PathBuf> {
    if !cfg!(unix) || !path.is_absolute() { return Err("private result requires an absolute Unix path".into()); }
    let parent = path.parent().ok_or("missing result parent")?.canonicalize()?;
    let name = path.file_name().ok_or("missing result filename")?;
    if !parent.is_dir() || !path.as_os_str().as_encoded_bytes().ends_with(name.as_encoded_bytes()) {
        return Err("expected result filename in existing directory".into());
    }
    Ok(parent.join(name))
}
pub(super) struct Output(Option<PathBuf>);
impl Output {
    pub(super) fn preflight() -> Result<Self> {
        let Some(path) = env::var_os("DREGG_RESULT") else { return Ok(Self(None)); };
        let path = destination(Path::new(&path))?;
        for key in ["DREGG_BILL", "DREGG_ORDER_PIN", "DREGG_SYNTHETIC_ARCHIVE"] {
            if let Some(other) = env::var_os(key) {
                if destination(Path::new(&other))? == path { return Err("result requires a separate private file".into()); }
            }
        }
        if !matches!(fs::symlink_metadata(&path), Err(e) if e.kind() == std::io::ErrorKind::NotFound) {
            return Err("result requires a new file".into());
        }
        Ok(Self(Some(path)))
    }
    pub(super) fn finish(&self, purchase_id: [u8; 32], tokens: &[u32], expected_digest: [u8; 32]) -> Result<()> {
        let bytes = document(purchase_id, tokens, expected_digest)?;
        if let Some(path) = &self.0 { save_new(path, bytes.as_bytes())?; }
        Ok(())
    }
}
fn document(purchase_id: [u8; 32], tokens: &[u32], expected_digest: [u8; 32]) -> Result<String> {
    if tokens.len() != 4 || token_digest(tokens) != expected_digest {
        return Err("audited result differs from purchased token sequence".into());
    }
    let id = hex(&purchase_id);
    let digest = hex(&expected_digest);
    let tokens = tokens.iter().map(u32::to_string).collect::<Vec<_>>().join(",");
    Ok(format!("{{\n  \"schema\":\"dregg.service.result.v1\",\n  \"mode\":\"local_fixture\",\n  \"purchase_id\":\"{id}\",\n  \"token_digest\":\"{digest}\",\n  \"tokens\":[{tokens}]\n}}\n"))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn result_rejects_changed_reordered_and_incomplete_tokens() {
        let tokens = [7, 9, 11, 13];
        let digest = token_digest(&tokens);
        let valid = document([1;32], &tokens, digest).unwrap();
        assert!(valid.contains("\"tokens\":[7,9,11,13]"));
        for changed in [[9,7,11,13], [7,9,11,14]] {
            assert!(document([1;32], &changed, digest).is_err());
        }
        assert!(document([1;32], &tokens[..3], token_digest(&tokens[..3])).is_err());
        assert!(document([1;32], &tokens, [0;32]).is_err());
        assert_ne!(valid, document([2;32], &tokens, digest).unwrap());
    }
    #[cfg(unix)]
    #[test]
    fn result_publication_is_private_and_never_replaces() {
        use std::os::unix::fs::PermissionsExt;
        let dir = super::super::Scratch::new().unwrap();
        let path = dir.0.join("result.json");
        save_new(&path, b"first").unwrap();
        assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o600);
        assert!(save_new(&path, b"second").is_err());
        assert_eq!(fs::read(&path).unwrap(), b"first");
        let link = dir.0.join("link");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        assert!(save_new(&link, b"third").is_err());
        assert_eq!(fs::read(&path).unwrap(), b"first");
        assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 2);
    }
}
