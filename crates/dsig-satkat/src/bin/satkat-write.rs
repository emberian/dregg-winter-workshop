//! `satkat-write OUT_DIR [NAME ...]`: render every case of the named descriptors (all of them
//! without names; `--light` / `--heavy` select by weight) to `OUT_DIR/NAME/CASE.cols`, and write
//! `OUT_DIR/manifest` for `lake exe dsig-satcheck OUT_DIR/manifest OUT`, and `OUT_DIR/descriptors`
//! (`desc NAME PATH`) for `dsig-satcheck weak OUT_DIR/descriptors KAT_IN KAT_OUT`. With
//! `--descriptors-only` no case is rendered.

use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((out, rest)) = args.split_first() else {
        eprintln!("usage: satkat-write OUT_DIR [--light|--heavy] [NAME ...]");
        std::process::exit(2);
    };
    let out = PathBuf::from(out);
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().expect("workspace root");
    let (light, heavy) = (rest.iter().any(|a| a == "--light"), rest.iter().any(|a| a == "--heavy"));
    let descriptors_only = rest.iter().any(|a| a == "--descriptors-only");
    let mut descriptors = String::new();
    let names: Vec<&String> = rest.iter().filter(|a| !a.starts_with("--")).collect();
    let mut manifest = String::new();
    for e in dsig_satkat::registry() {
        let wanted = if names.is_empty() { (!light || !e.heavy) && (!heavy || e.heavy) } else { names.iter().any(|n| *n == e.name) };
        if !wanted {
            continue;
        }
        let dir = out.join(e.name);
        std::fs::create_dir_all(&dir).expect("create case dir");
        let cbor = root.join(e.path);
        assert_eq!(std::fs::read(&cbor).expect("read descriptor"), e.cbor, "{}: bytes on disk differ from the compiled-in bytes", e.name);
        writeln!(descriptors, "desc {} {}", e.name, cbor.display()).unwrap();
        if descriptors_only {
            continue;
        }
        let t0 = Instant::now();
        let cases = (e.cases)();
        for c in &cases {
            let path = dir.join(format!("{}.cols", c.name));
            let text = c.cols.render();
            std::fs::write(&path, &text).expect("write column file");
            writeln!(manifest, "case {} {} {} {}", e.name, c.name, cbor.display(), path.canonicalize().unwrap().display()).unwrap();
            eprintln!("{} {} {} bytes", e.name, c.name, text.len());
        }
        eprintln!("time {} fill_ms={}", e.name, t0.elapsed().as_millis());
    }
    std::fs::write(out.join("manifest"), manifest).expect("write manifest");
    std::fs::write(out.join("descriptors"), descriptors).expect("write descriptor list");
}
