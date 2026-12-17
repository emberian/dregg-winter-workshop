use super::*;
use crate::delta::Change;
use serde_json::json;

#[test]
fn lookup_checks_the_entire_window_including_rows_after_the_hit() {
    let mut image = Image {
        owner: address("Sysvar1111111111111111111111111111111111111"),
        data: vec![0; 8 + 512 * 40],
        lamports: 1,
        executable: false,
    };
    image.data[..8].copy_from_slice(&2u64.to_le_bytes());
    image.data[8..16].copy_from_slice(&11u64.to_le_bytes());
    image.data[16..48].fill(42);
    image.data[48..56].copy_from_slice(&9u64.to_le_bytes());
    assert_eq!(lookup(&image, 12, 11), Ok([42; 32]));
    // A skipped slot is not the next physical index.
    assert_eq!(
        lookup(&image, 12, 10).unwrap_err(),
        "missing historical bank"
    );
    image.data[48..56].copy_from_slice(&11u64.to_le_bytes());
    assert_eq!(lookup(&image, 12, 11).unwrap_err(), "SlotHashes order");
    image.data[..8].copy_from_slice(&513u64.to_le_bytes());
    assert_eq!(lookup(&image, 12, 11).unwrap_err(), "SlotHashes size");
    image.owner = [0; 32];
    assert_eq!(lookup(&image, 12, 11).unwrap_err(), "SlotHashes image");
}

#[test]
fn same_elf_different_deployment_is_not_enrolled() {
    let key = program_data().unwrap();
    let elf = b"sample";
    let a = json!({"program":hex::encode(program()), "elf":hex::encode(Sha256::digest(elf))});
    let row = |key, executable, data| Change {
        key,
        old: None,
        new: Some(Image {
            owner: loader(),
            lamports: 1,
            executable,
            data,
        }),
    };
    let mut body = vec![0; 45];
    body[0] = 3;
    body[12] = 1;
    body.extend(elf);
    let mut rows = vec![
        row(
            program(),
            true,
            [2u32.to_le_bytes().as_slice(), &key].concat(),
        ),
        row(key, false, body),
    ];
    rows.sort_by_key(|r| r.key);
    let opened = Opened { rows, now: 1 };
    assert_eq!(deployment(&a, &opened), Ok(()));
    // Preserve the executable bytes, changing only loader state.
    for offset in [4, 12, 13] {
        let mut other = opened.clone();
        let data = &mut other
            .rows
            .iter_mut()
            .find(|r| r.key == key)
            .unwrap()
            .new
            .as_mut()
            .unwrap()
            .data;
        data[offset] ^= 1;
        assert_eq!(deployment(&a, &other).unwrap_err(), "genesis deployment");
    }
}

#[test]
fn historical_projection_requires_the_original_marker_and_timestamp() {
    // Test only the projection on captured rows. Separate bank-replay controls
    // check the certificate, loader and difference before invoking it.
    let cases = crate::deployment::decode(include_bytes!("../../agave/changes.json.gz")).unwrap();
    let pins: Value = serde_json::from_str(include_str!("../../agave/pins.json")).unwrap();
    let a = &pins["anchor"];
    let w = &cases["credit.json"];
    let opened = delta::open_bank(
        w,
        fixed(&w["bank"]).unwrap(),
        fixed(&w["last"]).unwrap(),
        None,
    )
    .unwrap();
    let mut q = pins["policy"]["credit"].clone();
    let slot = slot(w).unwrap();
    assert_eq!(
        credit(a, &q, slot, &opened).unwrap_err(),
        "requested outcome"
    );
    q["outcome"] = json!("fill");
    let r = credit(a, &q, slot, &opened).unwrap();
    assert_eq!(hex::encode(r), w["record"]);
    let mut early = opened.clone();
    early.now = u64::from_be_bytes(r[137..145].try_into().unwrap()) - 1;
    assert_eq!(credit(a, &q, slot, &early).unwrap_err(), "later credit");
    let mut changed = opened;
    let row = changed
        .rows
        .iter_mut()
        .find(|x| x.key == r[64..96])
        .unwrap();
    row.old.as_mut().unwrap().data[41] ^= 1;
    assert_eq!(credit(a, &q, slot, &changed).unwrap_err(), "later credit");
}
