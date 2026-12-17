//! Export inputs for the Lean projection after fully checking both Run10 banks.
//! The receiver loads enrollment separately from its own policy file.
use super::*;
use checkpoint_relay::delta::Image;

fn write(d: &Path, name: &str, b: impl AsRef<[u8]>) -> Check<()> {
    fs::write(d.join(name), b).map_err(|e| e.to_string())
}

fn image(k: &[u8; 32], a: &Image) -> Vec<u8> {
    let mut b = Vec::with_capacity(73 + a.data.len());
    b.extend(a.lamports.to_le_bytes());
    b.extend(&a.data);
    b.push(u8::from(a.executable));
    b.extend(a.owner);
    b.extend(k);
    b
}

pub(super) fn run(cert: &Path, dir: &Path) -> Check<()> {
    let root = Path::new(ROOT);
    let pins = read(root.join("research/deployment/pins.json"))?;
    let archive = bytes(root.join("agave/code-opening.json.gz"))?;
    let packet = deployment::pack(&archive, false, false)?;
    let restored = deployment::restore(&packet, &pins, None)?;
    let records = receive(cert, &pins, &restored, false)?;
    controls::compare(&pins, &deployment::decode(&archive)?["results"], &records)?;

    fs::create_dir(dir).map_err(|e| e.to_string())?;
    let a = &pins["anchor"];
    for name in ["credit", "expire"] {
        let w = &restored[name];
        let (hash, last, nanos) = bank::certified_headers(cert, a, w)?;
        let opened = checkpoint_relay::delta::open_bank(w, hash, last, Some(nanos))?;
        bank::deployment(a, &opened)?;
        let code = &opened
            .live(&bank::program_data()?)
            .ok_or("missing code")?
            .data;
        if name == "credit" {
            write(dir, "approved.so", &code[45..])?;
        } else if bytes(dir.join("approved.so"))? != code[45..] {
            return Err("code differs".into());
        }
        let mut pre = vec![];
        let mut post = vec![];
        for (i, row) in opened.rows.iter().enumerate() {
            for (side, dest, a) in [("pre", &mut pre, &row.old), ("post", &mut post, &row.new)] {
                if let Some(a) = a {
                    let file = format!("{name}-{side}-{i}.bin");
                    write(dir, &file, image(&row.key, a))?;
                    dest.push(file);
                }
            }
        }
        let edge = json!({"slot":w["slot"],"block":w["block"],"parent_raw":w["parent_raw"],"parent_inner":w["parent_inner"],"signatures":w["signatures"],"bank":hex::encode(hash),"last":hex::encode(last),"nanos":nanos,"pre":pre,"post":post});
        write(dir, &format!("{name}.json"), edge.to_string())?;
    }
    write(dir, "expected.json", records.to_string())
}
