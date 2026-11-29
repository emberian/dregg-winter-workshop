//! Print the runtime graph (`unpacked_products`) of a compiled definition: one line per node
//! type and per operation, for reading what lowering receives.
//!
//! `cargo run -p dsig-catena --example dump_graph -- <definition> [more definitions to print]`
//! compiles the group-delta kernel sources with `<definition>` as root.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, sources};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = args
        .first()
        .expect("usage: dump_graph <definition> [definitions...]");
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[
            sources::MEMORY_HEX,
            sources::NUMERIC_HEX,
            sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX,
        ]),
        &[root.as_str()],
        GpuDialect::Hip,
    )
    .expect("compile");
    println!("definitions: {:?}", prog.definition_names());
    for def in &args {
        let Some(t) = prog.runtime_term(def).expect("lookup") else {
            println!("{def}: not a compiled definition");
            continue;
        };
        let g = &t.hypergraph;
        println!("== {def}: sources {:?} targets {:?}", t.sources, t.targets);
        for (i, n) in g.nodes.iter().enumerate() {
            println!("  node {i}: {}", show(n));
        }
        for (e, adj) in g.adjacency.iter().enumerate() {
            let op = &g.edges[e];
            println!(
                "  edge {e}: {} sizes {:?}/{:?} {:?} -> {:?}",
                op.operation.as_str(),
                op.source_sizes,
                op.target_sizes,
                adj.sources.iter().map(|n| n.0).collect::<Vec<_>>(),
                adj.targets.iter().map(|n| n.0).collect::<Vec<_>>()
            );
        }
    }
}

/// Compact s-expression of an object type.
fn show(t: &dsig_catena::lower::Obj) -> String {
    use metacat::tree::Tree;
    match t {
        Tree::Node(op, _, args) if args.is_empty() => op.as_str().to_owned(),
        Tree::Node(op, _, args) => format!(
            "({} {})",
            op.as_str(),
            args.iter().map(show).collect::<Vec<_>>().join(" ")
        ),
        other => format!("{other:?}"),
    }
}
