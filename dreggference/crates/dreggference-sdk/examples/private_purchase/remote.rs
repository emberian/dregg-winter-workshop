//! One private primary lease. The operator pins the buyer's iroh identity
//! as its trusted local D12 funding witness. No remote finality claim.
//! The provider's fresh worker key, latest cumulative frame and claim stay
//! in its private job directory. The buyer never sends the PayWord seed.
use super::*;
use dreggference_node::{
    derive_operator_keys,
    paid_service::{r1_link, LiveLease},
};
use dreggference_sdk::dreggfi_router::ChainShieldedPool;
use dreggference_wire::{pool5::pool5_scope, receipt::sha256};
pub(super) use r1_link::Link;
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn store(dir: &Path, name: &str, data: &[u8]) -> Result<()> {
    let mut f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(dir.join(name))?;
    f.write_all(data)?;
    f.sync_all()?;
    fs::File::open(dir)?.sync_all()?;
    Ok(())
}

pub(super) fn connect(arg: &str) -> Result<Option<Link>> {
    let Some(remote) = env::var_os("DREGG_R1_PROVIDER") else {
        if env::var_os("DREGG_R1_IDENTITY").is_some() {
            return Err("missing R1 provider".into());
        }
        return Ok(None);
    };
    if arg != "managed"
        || env::var("DREGG_MANAGED_ORDER").as_deref() != Ok("1")
        || env::var("DREGG_COMPACT_ORDER").as_deref() == Ok("1")
        || env::var_os("DREGG_TENDER_DIR").is_some()
    {
        return Err("R1 peer requires a single noncompact managed primary".into());
    }
    let path = env::var_os("DREGG_R1_IDENTITY").ok_or("missing R1 buyer identity")?;
    let link = Link::connect(remote.to_str().ok_or("invalid peer")?, Path::new(&path))?;
    Ok(Some(link))
}

pub(super) fn start(link: &mut Link, dir: &Path, leaf: [u8; 32]) -> Result<u16> {
    link.send(&leaf)?;
    for name in ["claim.pin", "ledger.bin", "opening"] {
        link.send(&fs::read(dir.join(name))?)?;
    }
    let pin = link.read(89)?;
    if pin.len() != 89 {
        return Err("invalid R1 peer worker key".into());
    }
    store(dir, "operator.pin", &pin)?;
    store(dir, "remote.pin", &pin)?;
    Ok(link.buyer_port()?)
}

fn ack(frame: &[u8]) -> [u8; 32] {
    sha256(&[b"R1/remote/earned/v1", frame])
}

pub(super) fn credit(link: &mut Link, dir: &Path, frame: &[u8; 108], tick: u32) -> Result<()> {
    link.send(frame)?;
    if link.read(32)? != ack(frame) {
        return Err("wrong R1 peer credit acknowledgement".into());
    }
    if tick == 4 {
        let claim = link.read(8 << 20)?;
        cold::parse(&claim)?;
        // The existing wallet verifies this exact proof against the funding
        // authority before the host commits a withdrawal.
        store(dir, "claim.bin", &claim)?;
        link.send(&sha256(&[&claim]))?;
        link.finish()?;
    }
    Ok(())
}

pub(super) fn dispatch(args: &[String]) -> Result<()> {
    match args {
        [op, job] if op=="r1-collect" => peer_exit::collect(Path::new(job)),
        [op, path] if op=="r1-identity" => {
            println!("{}",r1_link::identity(Path::new(path))?);
            Ok(())
        }
        [op, addr, state, buyer] if op=="r1-provider" => {
            let dir=Path::new(state);
            let m=dir.symlink_metadata()?;
            if !m.is_dir() || m.mode()&0o077!=0 {return Err("private provider state required".into());}
            let lock=fs::File::open(dir)?;
            lock.try_lock()?;
            let mut link=Link::accept(addr.parse()?, &dir.join("identity"), buyer, &dir.join("ready"))?;
            operate(dir,&mut link)
        }
        _=>Err("expected r1-identity NEW_KEY_FILE, r1-provider PRIVATE_IP:PORT PRIVATE_DIR BUYER_ID or r1-collect JOB".into()),
    }
}

fn operate(state: &Path, link: &mut Link) -> Result<()> {
    let leaf: [u8; 32] = link.read(32)?.try_into().map_err(|_| "wrong R1 leaf")?;
    let pin: [u8; 32] = link.read(32)?.try_into().map_err(|_| "wrong R1 pin")?;
    let ledger = link.read(8 << 20)?;
    let opening = zeroize::Zeroizing::new(link.read(8192)?);
    let pool = ChainShieldedPool::reopen_ledger(&ledger, pin)?;
    let dir = state.join("job");
    fs::DirBuilder::new().mode(0o700).create(&dir)?;
    fs::File::open(state)?.sync_all()?;
    store(&dir, "opening", &opening)?;
    let (o, terms) = cold::opening(&dir)?;
    let amount = terms.registered_amount().map_err(|_| "bad R1 amount")?;
    if terms.max_ticks != 5
        || terms.unit_price != 2
        || terms.expiry_slot != 500
        || o.worker.owner_root != root(43)
        || o.buyer.owner_root != root(42)
        || o.scope != pool5_scope(&[1; 32], &[2; 32], &[3; 32])
        || o.root != pool.current_root()
        || o.first != pool.tree().len()
        || terms
            .channel_note(QUOTE, amount, &o.secret, o.salt)
            .commitment()
            != leaf
    {
        return Err("unexpected R1 peer funding".into());
    }
    LiveLease::admit_local(
        &pool,
        o.scope,
        QUOTE,
        o.index.into(),
        terms,
        o.secret,
        o.salt,
        450,
    )?;
    store(&dir, "ledger.bin", &ledger)?;
    store(&dir, "claim.pin", &pin)?;
    let seed = zeroize::Zeroizing::new(draw_os_bytes::<32>().map_err(|_| "R1 entropy")?);
    let keys = derive_operator_keys(&seed);
    store(&dir, "key", keys.ed448.as_seed())?;
    let mut public = keys.ed448_verifying_key().0.to_vec();
    public.extend_from_slice(&keys.mldsa44.pk_hash());
    store(&dir, "public", &public)?;
    publish(&dir, leaf, 0)?;
    let (worker, port) = spawn_worker("managed", &dir, 0, Some(terms))?;
    link.worker_port(port);
    link.send(&public)?;
    for tick in 1..=4 {
        let payment = link.read(108)?;
        if verify(terms, o.scope, &payment)? != tick {
            return Err("unexpected peer tick".into());
        }
        receive(&dir, terms, o.scope, &payment)?;
        publish(&dir, leaf, tick as u8)?;
        #[cfg(feature = "test-funding-interruption")]
        if tick == 4 && env::var_os("DREGG_R1_DROP_FINAL_ACK").is_some() {
            drop(worker);
            eprintln!("R1 provider departing after credit four, before ACK or proof");
            link.close();
            return Ok(());
        }
        link.send(&ack(&payment))?;
    }
    drop(worker);
    let claim = peer_exit::claim(&dir)?;
    link.send(&claim)?;
    if link.read(32)? != sha256(&[&claim]) {
        return Err("missing R1 claim acknowledgement".into());
    }
    link.finish()?;
    eprintln!(
        "R1 provider credited four ticks and returned {} proof envelope bytes",
        claim.len()
    );
    Ok(())
}
