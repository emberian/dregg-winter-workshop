// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record one trace per room. No header, price or proof node is part of
//! the verifier program. The fixed room sizes admit other block heights.
use dreggference_wire::solana_fill::evidence::state::header;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use panzk_zkvm::{
    sem_vm::SemVmProgram,
    solana_squared::{
        l2_rollup_finality::{
            Anchor, ArbitrumOrbitConfirmProof, Nodes, OpStackAnchorProof,
            port::{Action, BOOKS, Market, TERMS},
        },
        step::{closing::Place, span::recursive::mosaic::commitment, tx_of},
    },
};
use std::{collections::HashMap, fs, path::PathBuf};
type Word = [u8; 32];
fn keccak256_hash(raw: &[u8]) -> Word {
    HostKeccak256.keccak256(raw)
}
fn small(last: u8) -> Word {
    let mut out = [0; 32];
    out[31] = last;
    out
}
#[path = "../../panzk-ledger/src/solana_squared/finality_fixture.rs"]
mod fixture;

fn main() -> Result<(), String> {
    let root = PathBuf::from(std::env::args_os().nth(1).ok_or("missing output directory")?);
    let data = fixture::Mainnet::load();
    let pin = data.word("l1_hash");
    let market = Market::open([3; 4], [&pin].into_iter(), pin, 73_104_360, 1_500_000_000, 10, 18)?;
    let (header, base, hood) = (data.one("l1_header"), Anchor::OpStack(data.base()), Anchor::Orbit(data.robinhood()));
    let (account, storage) = (data.nodes("pool"), data.nodes("pool_slot0"));
    let mut state = *market.initial();
    let actions = [
        Action::Ethereum(&header),
        Action::Rollup(&base),
        Action::Rollup(&hood),
        Action::Slot0 { account: &account, storage: &storage },
        Action::Resolve,
    ];
    for (i, (name, action)) in BOOKS.into_iter().zip(actions).enumerate() {
        let nonce = i as u64;
        let key = market.key();
        let place = Place { key, inst: [7; 4], nonce, slot: nonce + 6, tx: tx_of(&[nonce; 4], &[], [key].into_iter()) };
        let t = market.transition(&state, commitment(&state), place, action)?;
        let raw = fs::read(root.join(format!("{name}.semstate"))).map_err(|e| e.to_string())?;
        let book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&raw).map_err(|e| format!("{name}: {e:?}"))?));
        let proof = t.record(book, TERMS, [7; 32])?;
        let dir = root.join(name);
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        for (file, contents) in proof.files().map_err(|e| format!("{name}: {e:?}"))? {
            fs::write(dir.join(file), contents).map_err(|e| e.to_string())?;
        }
        state = *t.after();
    }
    Ok(())
}
