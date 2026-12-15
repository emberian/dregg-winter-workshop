//! Small WebAssembly entry point for the same two recorded requests as history.rs.
//! This is a local rehearsal. The page supplies its own tip separately from
//! the archive. A real reader must independently authenticate that tip.
#![cfg(target_arch = "wasm32")]

use checkpoint_relay::{
    query::{Plan, Request, TrustedTip},
    Outcome,
};
use dreggference_wire::solana_fill::evidence::Checkpoint;

#[link(wasm_import_module = "desk")]
extern "C" {
    fn read(key: u32, dst: *mut u8, capacity: usize) -> usize;
    fn report(data: *const u8, len: usize);
}

fn get(key: u32) -> Result<Vec<u8>, &'static str> {
    let mut buf = vec![0; 65535];
    // The synchronous page callback writes at most capacity bytes. Invalid
    // lengths and missing inputs both fail before decoding.
    let n = unsafe { read(key, buf.as_mut_ptr(), buf.len()) };
    if n == 0 || n > buf.len() {
        return Err("missing archive data");
    }
    buf.truncate(n);
    Ok(buf)
}

fn run(mask: u32, limit: u32, execute: bool) -> Result<String, &'static str> {
    let bytes: [u8; 100] = get(0)?.try_into().map_err(|_| "tip")?;
    let paid: [u8; 596] = get(1)?.try_into().map_err(|_| "order")?;
    let other: [u8; 596] = get(2)?.try_into().map_err(|_| "order")?;
    let tip = TrustedTip {
        checkpoint: Checkpoint::decode(&bytes[..92]).ok_or("bad pin")?,
        timestamp: u64::from_be_bytes(bytes[92..].try_into().unwrap()),
        height: 74,
        spine_scope: paid[156..188].try_into().unwrap(),
    };
    let a = Request::delivered(&paid, 10);
    let b = Request::unfilled_after_expiry(&other, 26);
    let wants = [a, b, a]
        .into_iter()
        .enumerate()
        .filter_map(|(i, q)| (mask & (1 << i) != 0).then_some(q));
    let plan = Plan::new(tip, wants, limit.into())?;
    if !execute {
        return Ok(format!("{} {}", plan.header_count(), plan.fact_count()));
    }
    let answers = plan.verify(|h| get(h as u32), |q| get(if q == a { 3 } else { 4 }))?;
    let mut lines = vec![];
    if let Some(Outcome::Fill(v)) = answers.get(&a) {
        lines.push(format!(
            "Delivered {} wei at leaf #{}.",
            v.note.amount, v.index
        ));
    }
    if let Some(Outcome::Empty(v)) = answers.get(&b) {
        lines.push(format!(
            "Unfilled after expiry at timestamp {}.",
            v.timestamp
        ));
    }
    Ok(lines.join(" "))
}

#[no_mangle]
pub extern "C" fn query(mask: u32, limit: u32, execute: bool) -> bool {
    let result = run(mask, limit, execute);
    let ok = result.is_ok();
    let text = result.unwrap_or_else(String::from);
    // The page copies the message before returning.
    unsafe { report(text.as_ptr(), text.len()) };
    ok
}
