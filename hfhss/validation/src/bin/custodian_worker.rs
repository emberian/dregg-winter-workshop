use hfhss_validation::{custody, ensure, send};
use std::{env, io, os::unix::net::UnixStream, path::Path};
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().collect();
    if args.len() == 2 && args[1] == "buildinfo" {
        println!("{}", hfhss_validation::buildinfo_json());
        return Ok(());
    }
    ensure(
        args.len() == 4 || args.len() == 5,
        "usage: custodian_worker ID PRIVATE_DIR SOCKET [range-fault]",
    )?;
    let id = args[1].parse::<usize>().map_err(io::Error::other)?;
    ensure(id < 3, "invalid custodian")?;
    let mut stream = UnixStream::connect(&args[3])?;
    hfhss_validation::isolation::restrict(Path::new(&args[2]))?;
    send(&mut stream, &[id as u64, std::process::id() as u64])?;
    custody::serve(
        id,
        Path::new(&args[2]),
        stream,
        args.get(4).is_some_and(|s| s == "range-fault"),
    )
}
