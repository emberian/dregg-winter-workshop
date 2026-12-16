// Compile only the trusted local Hex source and the pinned upstream adapters.
use catena_lang::{
    codegen::CodegenKind,
    compile::compile,
    report::CompileReport,
    runtime::{GpuDialect, ValueKind},
    stdlib,
};
use metacat::theory::RawTheorySet;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut body = None;
    let sources =
        stdlib::sources().chain([include_str!("memory.hex"), include_str!("projection.hex")]);
    let module = RawTheorySet::from_texts(sources)?;
    for dialect in [GpuDialect::Cuda, GpuDialect::Hip] {
        let mut report = CompileReport::new(module.clone());
        let code = compile(&mut report, CodegenKind::Default, dialect)?;
        let mut funcs = String::new();
        for key in ["exact", "interval"] {
            let f = code
                .functions
                .iter()
                .find(|f| f.source_name == key)
                .expect("missing exported function");
            assert_eq!(f.inputs, [ValueKind::U64; 5]);
            assert_eq!(f.outputs, [ValueKind::U64]);
            assert_eq!(f.symbol, format!("catena_fn_{key}"));
            // These integer-only entry points have no nested blocks or calls
            // into GPU code. Preserve the emitted body and numeric assertions.
            let signature = format!("extern \"C\" __host__ void {}(", f.symbol);
            let start = code.source.find(&signature).expect("function definition");
            let text = &code.source[start..];
            let end = text.find("\n}").expect("end of definition");
            let f = &text[..end + 2];
            assert_eq!(f.matches('{').count(), 1);
            assert!(!f.contains("__device__"));
            funcs.push_str(f);
            funcs.push('\n');
        }
        if let Some(first) = &body {
            assert_eq!(first, &funcs, "different scalar code across dialects");
        }
        body = Some(funcs);
    }
    print!("{}", body.unwrap());
    Ok(())
}
