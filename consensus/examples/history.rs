//! Offline checks against the local capture made by the capture_history example.
use checkpoint_relay::{
    query::{Plan, Request, TrustedTip},
    Outcome,
};
use dreggference_wire::solana_fill::evidence::Checkpoint;
use std::{env, fs, io::Read, path::Path, time::Instant};

fn fetch(path: &Path, max: u64) -> Result<Vec<u8>, &'static str> {
    let mut bytes = vec![];
    fs::File::open(path)
        .and_then(|f| f.take(max + 1).read_to_end(&mut bytes))
        .map_err(|_| "missing archive data")?;
    if bytes.len() as u64 > max {
        return Err("oversized archive data");
    }
    Ok(bytes)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().collect();
    let [_, reader, archive] = args.as_slice() else {
        return Err("history READER ARCHIVE".into());
    };
    let reader = Path::new(reader);
    let archive = Path::new(archive);
    let paid = fs::read(reader.join("paid"))?;
    let other = fs::read(reader.join("unfilled"))?;
    let bytes = fs::read(reader.join("tip"))?;
    let tip = TrustedTip {
        checkpoint: Checkpoint::decode(&bytes[..92]).ok_or("bad pin")?,
        timestamp: u64::from_be_bytes(bytes[92..].try_into()?),
        height: 74,
        spine_scope: paid[156..188].try_into()?,
    };
    let a = Request::delivered(paid.as_slice().try_into()?, 10);
    let b = Request::unfilled_after_expiry(other.as_slice().try_into()?, 26);
    let header = |n: u64| fetch(&archive.join(n.to_string()), 4096);
    let proof = |q| fetch(&archive.join(if q == a { "fill" } else { "gap" }), 65535);
    for (name, wants) in [
        ("payment", &[a][..]),
        ("absence", &[b][..]),
        ("together", &[a, b, a][..]),
    ] {
        let plan = Plan::new(tip, wants.iter().copied(), 64)?;
        println!(
            "{name} plan: {} links, {} distinct facts",
            plan.header_count(),
            plan.fact_count()
        );
        let (mut links, mut facts, mut headers, mut bundles) = (0, 0, 0, 0);
        let start = Instant::now();
        let answers = plan.verify(
            |n| {
                let bytes = header(n)?;
                links += 1;
                headers += bytes.len();
                Ok(bytes)
            },
            |q| {
                let bytes = proof(q)?;
                facts += 1;
                bundles += bytes.len();
                Ok(bytes)
            },
        )?;
        let elapsed = start.elapsed();
        assert_eq!((links, facts), (plan.header_count(), plan.fact_count()));
        println!(
            "{name} read + verify: {headers} header B + {bundles} evidence B = {} B in {elapsed:?}",
            headers + bundles
        );
        for q in wants {
            match &answers[q] {
                Outcome::Fill(v) if *q == a => {
                    assert_eq!((v.index, v.note.amount), (5, 100));
                    println!("delivered {} wei at leaf {}", v.note.amount, v.index);
                }
                Outcome::Empty(v) if *q == b => println!("unfilled at {}", v.timestamp),
                _ => return Err("wrong decision".into()),
            }
        }
    }

    // The gap is a valid proof under this tip, but for another order.
    let wrong = Request::unfilled_after_expiry(paid.as_slice().try_into()?, 26);
    assert!(matches!(
        Plan::new(tip, [wrong], 64)?.verify(header, proof),
        Err("reservation")
    ));
    assert!(matches!(Plan::new(tip, [a, b], 63), Err("ancestry budget")));
    let plan = Plan::new(tip, [a, b], 64)?;
    let damaged = |n| {
        let mut h = header(n)?;
        if n == 17 {
            *h.last_mut().unwrap() ^= 1;
        }
        Ok(h)
    };
    assert!(matches!(
        plan.verify(damaged, proof),
        Err("header mismatch")
    ));
    assert!(plan.verify(header, |_| Err("missing")).is_err());
    println!("Wrong reservation, tight budget, changed header and missing evidence refused.");
    Ok(())
}
