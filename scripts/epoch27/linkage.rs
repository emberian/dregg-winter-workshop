// Source tail for the private issuer (see linkage.py). Files stay local.
use std::{fs, io::Write};
fn write_tensor(path: &Path, x: &[f32]) -> Result<(), Box<dyn std::error::Error>> {
    let mut f = std::io::BufWriter::new(fs::File::create_new(path)?);
    for v in x {
        f.write_all(&v.to_bits().to_le_bytes())?;
    }
    f.flush()?;
    Ok(())
}

fn archive(
    m: &BonsaiGgufModel,
    ids: &[u32],
    serial: &[Slot],
    answers: &[u32],
    pin: [u8; 32],
) -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::path::PathBuf::from(std::env::args().nth(3).ok_or("missing archive")?);
    fs::create_dir(&dir)?;
    let mut x = m.embed(ids)?;
    write_tensor(&dir.join("0"), &x)?;
    for i in 0..64 {
        for w in [4 * i + 1, 4 * i + 3] {
            assert_eq!(serial[w].y.len(), x.len());
            for (a, &b) in x.iter_mut().zip(&serial[w].y) {
                *a += b;
            }
        }
        write_tensor(&dir.join((i + 1).to_string()), &x)?;
    }
    write_tensor(&dir.join("logits"), &serial[256].y)?;
    fs::write(dir.join("plan"), pin)?;
    fs::write(
        dir.join("tokens"),
        answers
            .iter()
            .flat_map(|id| id.to_le_bytes())
            .collect::<Vec<_>>(),
    )?;
    Ok(())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    issue()
}
