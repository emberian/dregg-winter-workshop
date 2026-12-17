use super::*;
use dreggference_wire::protocol::{
    ProtocolConfig, COURT_WINDOW_SLOTS as COURT, DEFAULT_DISPUTE_OPEN_SLOTS,
};

const STEADY: &[u8] = include_bytes!("../../../policy/fixture/steady.json");
const EXTENDED: &[u8] = include_bytes!("../../../policy/fixture/extended.json");
const RECEIVER: &[u8] = include_bytes!("../../../policy/receiver.json");

fn fixture() -> (Document, Receiver) {
    (parse(EXTENDED).unwrap(), parse(RECEIVER).unwrap())
}

fn modify(row: &mut log::Row, edit: impl FnOnce(&mut ProtocolConfig)) {
    let mut bytes = hex::decode(&row.state).unwrap();
    let mut cfg = ProtocolConfig::unpack(&bytes).unwrap();
    edit(&mut cfg);
    cfg.pack(&mut bytes).unwrap();
    row.state = hex::encode(bytes);
}

fn control(document: &Document) -> History {
    document.check(&document.enroll().unwrap()).unwrap()
}

#[test]
fn captured_receivers_distinguish_temporary_policy() {
    let (b, pins) = fixture();
    let a: Document = parse(STEADY).unwrap();
    let steady = a.check(&pins.steady).unwrap();
    let extended = b.check(&pins.extended).unwrap();
    assert!(steady.same_state(&extended));
    assert_eq!(steady.pins()[0], extended.pins()[0]);
    assert_ne!(steady.pins()[1], extended.pins()[1]);
    let x = steady.query(ISSUE).unwrap();
    let y = extended.query(ISSUE).unwrap();
    assert_eq!(
        (x.deadline, x.cutoff, x.watermark, x.live),
        (Some(63_432), Some(11_570), Some(65_000), Some(false))
    );
    assert_eq!(
        (y.deadline, y.cutoff, y.watermark, y.live),
        (Some(71_030), Some(1_570), Some(55_000), Some(true))
    );
    assert!(a.check(&pins.extended).is_err());
    assert!(b.check(&pins.steady).is_err());
}

#[test]
fn cold_suffix_and_local_reductions_compose() {
    let (b, pins) = fixture();
    let h = b.check(&pins.extended).unwrap();
    let (left, right) = h.split(1).unwrap();
    let encoded = serde_json::to_vec(&right.document()).unwrap();
    let reopened: Document = parse(&encoded).unwrap();
    let next = reopened
        .check(&[left.pins()[1].clone(), pins.extended[1].clone()])
        .unwrap();
    let (middle, last) = next.split(2).unwrap();
    let x = left.reduce(h.through).unwrap();
    let y = middle.reduce(h.through).unwrap();
    let z = last.reduce(h.through).unwrap();
    assert_eq!(x.cutoff(), None);
    assert_eq!(
        x.join(y).unwrap().join(z).unwrap(),
        h.reduce(h.through).unwrap()
    );
    assert!(left
        .reduce(h.through)
        .unwrap()
        .join(right.reduce(h.through + 1).unwrap())
        .is_err());
    assert!(left.clone().join(last.clone()).is_err());
    assert_eq!(left.join(middle.join(last).unwrap()).unwrap(), h);
    let alternate: Document = parse(STEADY).unwrap();
    let (_, alternate_tail) = control(&alternate).split(2).unwrap();
    assert!(h.split(2).unwrap().0.join(alternate_tail).is_err());
}

#[test]
fn cursor_refuses_missing_reordered_and_substituted_events() {
    let (doc, pins) = fixture();
    let edits: &[fn(&mut Document)] = &[
        |d| d.program = "aa".repeat(32),
        |d| d.instance = "bb".repeat(32),
        |d| d.through += 1,
        |d| {
            d.updates.remove(0);
        },
        |d| {
            d.updates.pop();
        },
        |d| d.updates.reverse(),
        |d| d.updates[0].index = 0,
        |d| d.updates[1].slot = d.updates[0].slot - 1,
        |d| d.start.cursor = Some("11".repeat(32)),
        |d| modify(&mut d.updates[0], |cfg| cfg.authority = [9; 32]),
        |d| {
            d.updates.remove(0);
            d.updates[0].index = 1;
        },
    ];
    for edit in edits {
        let mut candidate = doc.clone();
        edit(&mut candidate);
        assert!(candidate.check(&pins.extended).is_err());
    }
}

#[test]
fn producer_refuses_invalid_layout_and_policy() {
    let (doc, _) = fixture();
    let edits: &[fn(&mut Document)] = &[
        |d| modify(&mut d.updates[0], |cfg| cfg.challenge_window_slots = 15),
        |d| {
            modify(&mut d.updates[0], |cfg| {
                cfg.challenge_window_slots = u64::MAX
            })
        },
        |d| modify(&mut d.updates[0], |cfg| cfg.unbond_slots = 0),
        |d| modify(&mut d.updates[0], |cfg| cfg.authority = [0; 32]),
        |d| modify(&mut d.updates[0], |cfg| cfg.dregg_mint = [7; 32]),
        |d| {
            d.updates[0].state.pop();
        },
        |d| d.updates[0].state.make_ascii_uppercase(),
        |d| d.updates[0].cursor = Some("aa".repeat(32)),
        |d| d.start.index = u64::MAX,
        |d| d.through = 20,
    ];
    for edit in edits {
        let mut candidate = doc.clone();
        edit(&mut candidate);
        assert!(candidate.enroll().is_err());
    }
}

#[test]
fn strict_wire_and_exclusive_enrollment() {
    let (doc, _) = fixture();
    let raw = serde_json::to_string(&doc).unwrap();
    let duplicate = raw.replacen('{', "{\"through\":65000,", 1);
    assert!(parse::<Document>(duplicate.as_bytes()).is_err());
    for bad in [json!(false), json!(-1), json!("65000")] {
        let mut changed = serde_json::to_value(&doc).unwrap();
        changed["through"] = bad;
        assert!(parse::<Document>(&serde_json::to_vec(&changed).unwrap()).is_err());
    }
    let tmp = tempfile::tempdir().unwrap();
    let pins = tmp.path().join("receiver.json");
    let capture = Path::new(env!("CARGO_MANIFEST_DIR")).join("policy/fixture");
    enroll(&capture, &pins).unwrap();
    assert_eq!(fs::read(&pins).unwrap(), RECEIVER);
    assert!(enroll(&capture, &pins).is_err());
    assert_eq!(fs::read(&pins).unwrap(), RECEIVER);
}

#[test]
fn same_slot_and_historical_coverage_boundaries() {
    let (mut d, _) = fixture();
    d.updates[1].slot = 30_000;
    d.updates[0].slot = 30_000;
    d.through = 30_000 + COURT;
    let h = control(&d);
    let at = h.query(5_600).unwrap();
    assert_eq!(at.latest_open, Some(30_000));
    assert_eq!(at.deadline, Some(d.through));
    assert_eq!(at.live, Some(true));
    assert_eq!(h.query(5_599).unwrap().live, Some(false));
    assert_eq!(
        h.query(d.through + 10).unwrap().latest_open,
        Some(d.through)
    );
    assert!(h.query(d.through + 11).is_err());
    d.through += 1;
    assert_eq!(control(&d).query(5_600).unwrap().live, Some(false));
    d.through = 30_001;
    let short = control(&d).query(5_600).unwrap();
    assert_eq!(
        (short.cutoff, short.live, short.watermark),
        (None, None, None)
    );
    d.through = u64::MAX;
    let last = control(&d).query(u64::MAX).unwrap();
    assert_eq!(
        (last.deadline, last.watermark),
        (Some(u64::MAX), Some(u64::MAX))
    );
}

#[test]
fn irregular_windows_agree_with_opening_search_and_journal_floor() {
    for (a, b) in [
        (100, 100),
        (25_970, 25_970),
        (25_000, 31_000),
        (61_000, 65_000),
    ] {
        for window in [16, 14_400, 22_000, 54_970] {
            let (mut d, _) = fixture();
            d.updates[0].slot = a;
            d.updates[1].slot = b;
            modify(&mut d.updates[0], |cfg| cfg.challenge_window_slots = window);
            let h = control(&d);
            let cutoff = h.reduce(h.through).unwrap().cutoff().unwrap();
            for issued in
                (0..=65_010)
                    .step_by(517)
                    .chain([cutoff.saturating_sub(1), cutoff, 65_010])
            {
                let x = h.query(issued).unwrap();
                let floor = COURT + DEFAULT_DISPUTE_OPEN_SLOTS;
                let live = x.deadline.is_some_and(|t| h.through <= t);
                assert_eq!(x.live, Some(live));
                assert_eq!(
                    x.watermark.unwrap().saturating_sub(issued) <= floor,
                    live || h.through.saturating_sub(issued) <= floor
                );
            }
        }
    }
}

#[test]
#[ignore = "requires POLICY_LEAN naming the built policy executable"]
fn native_policy_differential() {
    let exe = std::path::PathBuf::from(env::var_os("POLICY_LEAN").unwrap());
    assert_eq!(exe.file_name().unwrap(), "policy");
    let (mut d, _) = fixture();
    for window in [14_400, 24_400] {
        modify(&mut d.updates[0], |cfg| cfg.challenge_window_slots = window);
        d.through = 65_000;
        let h = control(&d);
        for issued in [ISSUE, 65_010] {
            query(&h, issued, exe.parent().unwrap()).unwrap();
        }
        // This short history cannot authorize disposal, but a scoped historical
        // opening query can still report no eligible slot.
        d.through = 32_000;
        let cold = query(&control(&d), 32_011, exe.parent().unwrap()).unwrap();
        assert_eq!((cold.latest_open, cold.watermark), (None, None));
    }
}
