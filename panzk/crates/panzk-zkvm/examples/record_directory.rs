// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit the shape inputs for the shared account. The Move descriptor
//! consumed here is the guest's. Its parent has a distinct 4/17 ABI.
use std::path::Path;
use dreggference_wire::pool5::pool5_pk_prf;
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::{
    collection::{Book, CollectionKey, CollectionMove, STUDIO, Secret, move_program, word_guest::WordGuest},
    oblivious_directory_account::{Action, Directory, Judge, Mode},
    step::{wide, closed::directory::Replay, closing::{descriptor, directory::{Binding, Candidate, Frame, Pins, StudioKeys, handover_streams}},
           last_wire::LastWireProof},
};

struct Clock;
impl Judge for Clock {
    fn home(&self) -> [u8; 50] { [0; 50] }
    fn certified_key(&self, _: &[u8; 50], _: &[u8; 50], _: &[u8]) -> Option<(Mode, [u8; 50])> { None }
}

fn write(dir: &Path, proof: LastWireProof) {
    proof.verify().unwrap();
    std::fs::create_dir_all(dir).unwrap();
    for (file, data) in proof.files().unwrap() {
        std::fs::write(dir.join(file), data).unwrap();
    }
    println!("{}: {} proof bytes", dir.display(), proof.proof.to_bytes().len());
}

fn main() {
    let base = std::env::args_os().nth(1).expect("ARTIFACTS");
    let at = Path::new(&base);
    let verifier = at.join("sem_vm/verifier");
    let shape = descriptor(&verifier, "move").unwrap();
    let keys = StudioKeys([[0; 4], [0; 4], [0; 4], shape.digest()]);
    let pins = Pins { authority: [3; 4], edit: [0; 4], gate: [0; 4], studio: keys.pin() };
    let here = Binding { instance: [1,2,3,4], tx: [5,6,7,8], nonce: 8, slot: 17, account: [9,10,11,12] };
    let account = oblivious_naming::kept::studio(&wide(&here.instance)[..32].try_into().unwrap());
    let profile = BinZkProfile::Everyday80;
    let sk = [29; 32];
    let pk = pool5_pk_prf(&sk);
    let wallet = Wallet::from_seed(&[42; 32], &pk);
    let to = wallet.address(&wallet.index(&[43; 8]));
    let mut studio = Book::new(CollectionKey::new(STUDIO));
    let secret = Secret { seed: [3,4,5,6], settings: 91 };
    let mint = studio.mint(&account, 0, &secret, false, &to, profile, &[7; 32], [8; 32]).unwrap();
    studio.take(&account, &[0; 50], &mint, profile).unwrap();
    let held = studio.envelopes[0].open(&wallet, &pk, &studio.records[0]).unwrap();
    let moved = studio.transfer(&account, &[0; 50], 0, &held, &sk, &to, profile, &[9; 32], [10; 32]).unwrap();
    let directory = Directory::genesis([42; 50], 16);
    let meta = [86; 4];
    let d = dsig_field::keccak::digest50_to_words(&studio.state().commitment());
    let frame = Frame { directory: Frame::directory_leaf(&directory, meta), studio: d[..4].try_into().unwrap(),
        doors: [9; 4], config: pins.config() };
    let r = Replay::new(&directory, &Clock, &Action::SealBatch(here.slot)).unwrap();
    let seal = Candidate::directory(pins, here, frame, [meta; 2], &r).unwrap();
    write(&verifier.join("directory_seal"), seal.prove(None, [7; 32]).unwrap());

    let path = at.join("rvlift_art/gen_art_move");
    let key = std::fs::read(path.join("guest.words.slbc")).unwrap();
    let order = std::fs::read(path.join("guest.words.slrn")).unwrap();
    let pin = WordGuest::registration(move_program(), &key, &order);
    let guest = WordGuest::load(move_program(), &key, &order, &pin).unwrap();
    let CollectionMove::Transfer(t) = &moved.action else { unreachable!() };
    let streams = handover_streams(&guest, &guest.handover(&moved.key, &account, &t.piece, &held, &sk, [37;32]).unwrap()).unwrap();
    let handover = Candidate::studio(pins, keys, here, frame, &moved, profile).unwrap();
    write(&verifier.join("studio_move_bound"), handover.prove_studio(&shape, &streams, [42;32]).unwrap());
}
