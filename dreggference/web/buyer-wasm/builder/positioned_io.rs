// A synchronous WASI guest owns each file handle. Stable Rust lacks FileExt
// here, so seek explicitly for each positioned operation.
trait PositionedIo {
    fn read_exact_at(&self, buf: &mut [u8], off: u64) -> std::io::Result<()>;
    fn write_all_at(&self, buf: &[u8], off: u64) -> std::io::Result<()>;
}

impl PositionedIo for File {
    fn read_exact_at(mut self: &Self, buf: &mut [u8], off: u64) -> std::io::Result<()> {
        self.seek(SeekFrom::Start(off))?;
        self.read_exact(buf)
    }
    fn write_all_at(mut self: &Self, buf: &[u8], off: u64) -> std::io::Result<()> {
        self.seek(SeekFrom::Start(off))?;
        self.write_all(buf)
    }
}

#[test]
fn retirement_follows_the_authenticated_file_across_renames() -> Result<(), DsketchError> {
    let dir = tempfile::tempdir_in("/tmp")?;
    let live = dir.path().join("packed");
    let previous = dir.path().join("previous");
    let key = SketchMacKey::from_secret(&[7; SKETCH_SECRET_LEN]);
    let install = |value| -> Result<(), DsketchError> {
        let mut writer = DsketchWriter::create(&live, &key, &[1; 32])?;
        writer.append("layer", DsketchKind::Packed, &[value; 96])?;
        writer.finish()?;
        Ok(())
    };
    install(3)?;
    let original = DsketchReader::open(&live, &key)?;
    let offset = original.entry("layer").unwrap().offset;
    std::fs::rename(&live, &previous)?;
    install(5)?;
    original.retire_packed(&live, "layer")?;
    let mut retired = [1; 96];
    File::open(previous)?.read_exact_at(&mut retired, offset)?;
    assert_eq!(retired, [0; 96]);
    let mut fresh = DsketchReader::open(&live, &key)?;
    assert_eq!(fresh.read_entry("layer")?.1, [5; 96]);
    Ok(())
}
