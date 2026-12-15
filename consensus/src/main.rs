//! One trusted private directory per history. Publish a complete successor
//! without replacing another writer's choice. Exact retries recheck evidence.
use checkpoint_relay::{consume, Certificate, Outcome, State};
use std::{
    env,
    fs::{self, File},
    io::{ErrorKind, Read, Write},
    path::Path,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn read(path: impl AsRef<Path>, limit: u64) -> Result<Vec<u8>> {
    let mut buf = Vec::new();
    File::open(path)?.take(limit + 1).read_to_end(&mut buf)?;
    if buf.len() as u64 > limit {
        return Err("oversized input".into());
    }
    Ok(buf)
}

fn publish(dir: &Path, next: &State) -> Result<()> {
    let path = dir.join(next.height.to_string());
    let bytes = borsh::to_vec(next)?;
    let tmp = dir.join(format!(".{}-{}", next.height, std::process::id()));
    let mut file = File::create_new(&tmp)?;
    file.write_all(&bytes)?;
    file.sync_all()?;
    let result = fs::hard_link(&tmp, &path);
    fs::remove_file(tmp)?;
    match result {
        Ok(()) => (),
        Err(e) if e.kind() == ErrorKind::AlreadyExists => {
            if read(path, 512)? != bytes {
                return Err("conflicting successor".into());
            }
        }
        Err(e) => return Err(e.into()),
    }
    File::open(dir)?.sync_all()?;
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().collect();
    let [_, directory, height, now, age, header, certificate, action, extra @ ..] = args.as_slice()
    else {
        return Err(
            "DIR PRIOR_HEIGHT NOW MAX_AGE HEADER CERT step|fill|empty [ORDER EVIDENCE]".into(),
        );
    };
    let dir = Path::new(directory);
    let height: u64 = height.parse()?;
    let prior: State = borsh::from_slice(&read(dir.join(height.to_string()), 512)?)?;
    if prior.height != height {
        return Err("wrong stored height".into());
    }
    let clock = (now.parse()?, age.parse()?);
    let header = read(header, 4096)?;
    let cert: Certificate = borsh::from_slice(&read(certificate, 416)?)?;
    let (next, report) = match (action.as_str(), extra) {
        ("step", []) => (
            prior.advance(&header, &cert, clock.0, clock.1)?,
            "step".to_owned(),
        ),
        ("fill" | "empty", [order, evidence]) => {
            let (next, outcome) = consume(
                &prior,
                &header,
                &cert,
                clock,
                read(order, 596)?.as_slice().try_into()?,
                action == "empty",
                &read(evidence, 65535)?,
            )?;
            let report = match outcome {
                Outcome::Fill(v) => format!(
                    "fill index={} count={} amount={} root={:02x?}",
                    v.index, v.count, v.note.amount, v.committed_root
                ),
                Outcome::Empty(v) => format!("empty timestamp={}", v.timestamp),
            };
            (next, report)
        }
        _ => return Err("invalid action or arguments".into()),
    };
    publish(dir, &next)?;
    println!("height={} {report}", next.height);
    if action != "step" {
        let data: String = next
            .adapter_data()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        println!("DRGXCP01={data}");
    }
    Ok(())
}
