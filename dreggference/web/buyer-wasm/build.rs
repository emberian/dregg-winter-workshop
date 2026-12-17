//! Build one client from the native engine, without shipping the node daemon.
//! Rust item names delimit the shared computations. Only the host boundary
//! changes here: a private WASI volume, the browser stream and its wallet.
#[path = "builder/client.rs"]
mod client;
#[path = "builder/engine.rs"]
mod engine;

use std::{
    env, fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, Item};

fn main() {
    let src = Path::new("../../crates/dreggference-node/src")
        .canonicalize()
        .unwrap();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    println!("cargo:rerun-if-changed=builder");
    println!("cargo:rerun-if-changed=build.rs");
    let build = Build { src, out };
    engine::generate(&build);
    client::generate(&build);
    // ML-DSA, model state and packed sketches exceed wasm-ld's default stack.
    println!("cargo:rustc-link-arg=-zstack-size=16777216");
}

struct Build {
    src: PathBuf,
    out: PathBuf,
}
impl Build {
    fn read(&self, name: &str) -> String {
        let path = self.src.join(name).with_extension("rs");
        println!("cargo:rerun-if-changed={}", path.display());
        let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        // include! is nested in an existing module. Demote the file's
        // opening inner docs, without changing string or byte literals.
        let prelude: usize = src
            .split_inclusive('\n')
            .take_while(|s| s.trim().is_empty() || s.starts_with("//"))
            .map(str::len)
            .sum();
        let mut out = src[..prelude].replace("//!", "// ");
        out.push_str(&src[prelude..]);
        out
    }
    fn emit(&self, name: &str, source: &str) {
        let path = self.out.join(name).with_extension("rs");
        fs::write(path, source).unwrap();
    }
    fn parse(&self, name: &str) -> Module {
        let text = self.read(name);
        let items = syn::parse_file(&text)
            .unwrap_or_else(|e| panic!("{name}: {e}"))
            .items;
        Module {
            name: name.into(),
            text,
            items,
        }
    }
}

// Preserve original tokens and line breaks. Don't derive item boundaries
// from indentation, strings, comment text or the number of nested braces.
struct Module {
    name: String,
    text: String,
    items: Vec<Item>,
}
impl Module {
    fn index(&self, name: &str) -> usize {
        let mut hits = self.items.iter().enumerate().filter_map(|(i, item)| {
            let id = match item {
                Item::Const(v) => &v.ident,
                Item::Enum(v) => &v.ident,
                Item::Static(v) => &v.ident,
                Item::Fn(v) => &v.sig.ident,
                Item::Struct(v) => &v.ident,
                Item::Trait(v) => &v.ident,
                Item::Mod(v) => &v.ident,
                _ => return None,
            };
            (id == name).then_some(i)
        });
        let i = hits
            .next()
            .unwrap_or_else(|| panic!("{}: missing {name}", self.name));
        assert!(hits.next().is_none(), "{}: ambiguous {name}", self.name);
        i
    }
    fn range(&self, first: usize, last: usize) -> &str {
        assert!(first <= last, "{}: native items reordered", self.name);
        let left = self.items[first].span().byte_range().start;
        let right = self.items[last].span().byte_range().end;
        &self.text[left..right]
    }
    fn item(&self, name: &str) -> &str {
        let i = self.index(name);
        self.range(i, i)
    }
    fn through(&self, first: &str, last: &str) -> &str {
        self.range(self.index(first), self.index(last))
    }
    fn before(&self, end: &str) -> &str {
        self.range(0, self.index(end) - 1)
    }
    fn method(&self, ty: &str, name: &str) -> &str {
        let mut methods = self
            .items
            .iter()
            .filter_map(|item| {
                let Item::Impl(block) = item else { return None };
                let syn::Type::Path(path) = &*block.self_ty else {
                    return None;
                };
                (block.trait_.is_none() && path.path.is_ident(ty)).then_some(&block.items)
            })
            .flatten()
            .filter_map(|item| match item {
                syn::ImplItem::Fn(f) if f.sig.ident == name => Some(f.span().byte_range()),
                _ => None,
            });
        let span = methods
            .next()
            .unwrap_or_else(|| panic!("{}: missing {ty}::{name}", self.name));
        assert!(
            methods.next().is_none(),
            "{}: ambiguous {ty}::{name}",
            self.name
        );
        &self.text[span]
    }
    fn imports(&self, crate_name: &str) -> String {
        self.items
            .iter()
            .filter_map(|item| {
                let Item::Use(u) = item else { return None };
                let syn::UseTree::Path(path) = &u.tree else {
                    return None;
                };
                (path.ident == crate_name).then(|| &self.text[u.span().byte_range()])
            })
            .collect::<Vec<_>>()
            .join("\n")
    }
}

// ABI adaptations inside items must match exactly once, including on a
// change of native payment or transport code. A mismatch stops the build.
fn locate(src: &str, needle: &str) -> usize {
    let mut it = src.match_indices(needle);
    let i = it
        .next()
        .unwrap_or_else(|| panic!("missing adapter site {needle:?}"))
        .0;
    assert!(it.next().is_none(), "ambiguous adapter site {needle:?}");
    i
}
fn splice(src: &mut String, first: &str, past: &str, replacement: &str) {
    let a = locate(src, first);
    let b = locate(src, past);
    assert!(a < b, "reordered adapter sites {first:?} and {past:?}");
    src.replace_range(a..b, replacement);
}
fn replace(src: &mut String, old: &str, new: &str) {
    let i = locate(src, old);
    src.replace_range(i..i + old.len(), new);
}
fn omit(src: &mut String, text: &str) {
    replace(src, text, "")
}
