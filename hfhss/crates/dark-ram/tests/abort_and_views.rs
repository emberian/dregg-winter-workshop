use dark_nonlin::dpf_dkg3::{mem_mesh, Chan3, MemChan};
use dark_ram::dkg::{access_preps, tensor_preps};
use dark_ram::rss::{local_own_seed, local_pair_seeds, share_plain, PartyCtx, RssWord};
use dark_ram::scan::{AccessKind, DpfRam, RamError, RssMem, ScanConfig, TrustedDealer};
use dark_ram::tensor::{RssIndex2, TensorShape};
use dark_nonlin::aes_ggm::AesGgm;

/// Records every message received; optionally cuts the first message sent to one peer to one byte.
struct Tap {
    inner: MemChan,
    received: Vec<(usize, Vec<u8>)>,
    truncate_first_to: Option<usize>,
}

impl Chan3 for Tap {
    fn send(&mut self, to: usize, mut msg: Vec<u8>) {
        if self.truncate_first_to == Some(to) {
            msg.truncate(1);
            self.truncate_first_to = None;
        }
        self.inner.send(to, msg);
    }
    fn recv(&mut self, from: usize) -> Vec<u8> {
        let m = self.inner.recv(from);
        self.received.push((from, m.clone()));
        m
    }
}

fn taps(truncate: [Option<usize>; 3]) -> Vec<Tap> {
    mem_mesh().into_iter().zip(truncate).map(|(inner, t)| Tap { inner, received: Vec::new(), truncate_first_to: t }).collect()
}

fn words(b: &[u8]) -> Vec<u64> {
    b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

fn splitmix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Party 1's first opening message to party 0 arrives cut to one byte. Every party ends that operation (some may
/// complete it: an abort gives no agreement on the outcome). Each later operation runs on a fresh mesh, as
/// `Cluster` does: the next one must fail at every party without anyone waiting forever (a poisoned party re-sends
/// its abort markers), and the one after must be refused with `Aborted` everywhere.
#[test]
fn malformed_opening_aborts_every_party_without_hanging() {
    let (n_bits, w) = (6usize, 1usize);
    let seeds = local_pair_seeds(3);
    let mut dealer = TrustedDealer::new(4);
    let preps: Vec<_> = (0..3u64).map(|t| dealer.deal(t, n_bits, w, AccessKind::Read)).collect();
    let idx = share_plain(&[5, 9, 33], {
        let mut c = 0;
        move || {
            c += 1;
            splitmix(c)
        }
    });
    let mut rams: Vec<DpfRam> = (0..3).map(|me| DpfRam::new(RssMem::zeros(me, n_bits, w), ScanConfig::default())).collect();
    let mut ctxs: Vec<PartyCtx> = (0..3).map(|me| PartyCtx::new(me, seeds[me], local_own_seed(3, me))).collect();
    let mut phase = |op: usize, truncate: [Option<usize>; 3]| -> Vec<Result<(), RamError>> {
        std::thread::scope(|sc| {
            let hs: Vec<_> = rams
                .iter_mut()
                .zip(ctxs.iter_mut())
                .zip(taps(truncate))
                .enumerate()
                .map(|(me, ((ram, ctx), mut ch))| {
                    let p = &preps[op][me];
                    let ix = idx[me].word(op);
                    sc.spawn(move || {
                        let r = ram.read_batch(ctx, &mut ch, &[ix], std::slice::from_ref(p)).map(|_| ());
                        // Keep this endpoint open until every party is done (a peer may still send a marker).
                        (r, ch)
                    })
                })
                .collect();
            let done: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            done.into_iter().map(|(r, _ch)| r).collect()
        })
    };
    let first = phase(0, [None, Some(0), None]);
    assert!(first[0].is_err() && first[1].is_err(), "{first:?}");
    let second = phase(1, [None, None, None]);
    assert!(second.iter().all(|r| r.is_err()), "second operation on a fresh mesh: {second:?}");
    let third = phase(2, [None, None, None]);
    assert!(third.iter().all(|r| *r == Err(RamError::Aborted)), "third operation: {third:?}");
}

/// What a party can add up about a DPF point from its own preprocessing, what it shares with others by
/// construction (`B` and `H` both know `H`'s share after the rerandomization), and each opening message it
/// received: from peer `q`'s word `X - m_q`, every component the party holds yields a candidate `m_q`. The point
/// must not be reconstructible by any combination (beyond chance on a 2^bits domain).
fn guesses_hitting(r_shares: [u64; 3], known: &[usize], me: usize, idx: &RssWord, peer_words: &[(usize, u64)], bits: u32) -> usize {
    let r = r_shares.iter().fold(0u64, |a, x| a.wrapping_add(*x));
    let mask = (1u64 << bits) - 1;
    let base = known.iter().fold(r_shares[me], |a, &q| a.wrapping_add(r_shares[q]));
    let unknown: Vec<usize> = (0..3).filter(|q| *q != me && !known.contains(q)).collect();
    let mut cands: Vec<Vec<u64>> = Vec::new();
    for q in &unknown {
        let word = peer_words.iter().find(|(f, _)| f == q).map(|x| x.1).unwrap();
        cands.push(vec![idx.a.wrapping_sub(word), idx.b.wrapping_sub(word)]);
    }
    let mut hits = 0;
    let combos = 1usize << cands.len();
    for c in 0..combos {
        let g = cands.iter().enumerate().fold(base, |a, (k, v)| a.wrapping_add(v[(c >> k) & 1]));
        hits += ((g & mask) == (r & mask)) as usize;
    }
    hits
}

#[test]
fn no_party_reconstructs_a_point_from_its_view_of_a_dealer_free_read() {
    let (n_bits, w, count) = (20usize, 1usize, 6usize);
    let seeds = local_pair_seeds(8);
    let idx = share_plain(&(0..count as u64).map(|i| splitmix(i) & ((1 << n_bits) - 1)).collect::<Vec<_>>(), {
        let mut c = 100;
        move || {
            c += 1;
            splitmix(c)
        }
    });
    let g = AesGgm::new();
    let g = &g;
    let views: Vec<(Vec<dark_ram::scan::AccessPrep>, Vec<(usize, Vec<u8>)>)> = std::thread::scope(|sc| {
        let hs: Vec<_> = taps([None, None, None])
            .into_iter()
            .enumerate()
            .map(|(me, mut ch)| {
                let ix = &idx[me];
                sc.spawn(move || {
                    let mut ram = DpfRam::new(RssMem::zeros(me, n_bits, w), ScanConfig { sub_depth: 9, threads: 1 });
                    let mut ctx = PartyCtx::new(me, seeds[me], local_own_seed(8, me));
                    let preps = access_preps(&mut ctx, &mut ch, g, 0, count, n_bits, w, AccessKind::Read).unwrap();
                    ch.received.clear();
                    let ixs: Vec<RssWord> = (0..count).map(|i| ix.word(i)).collect();
                    ram.read_batch(&mut ctx, &mut ch, &ixs, &preps).unwrap();
                    (preps, ch.received)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut hits = 0;
    for t in 0..count {
        let [_a, b, h] = dark_ram::scan::roles(t as u64);
        for pair in 0..2 {
            let shares = [views[0].0[t].r_share[pair], views[1].0[t].r_share[pair], views[2].0[t].r_share[pair]];
            for me in 0..3 {
                let known: Vec<usize> = if me == b { vec![h] } else { vec![] };
                // The first message from each peer is its shift opening: 2 words per access.
                let peer_words: Vec<(usize, u64)> = views[me].1.iter().take(2).map(|(f, m)| (*f, words(m)[2 * t + pair])).collect();
                hits += guesses_hitting(shares, &known, me, &idx[me].word(t), &peer_words, n_bits as u32);
            }
        }
    }
    assert!(hits <= 1, "{hits} reconstructions of a point from a party's view");
}

#[test]
fn no_party_reconstructs_a_tensor_point_from_its_view_of_a_dealer_free_read() {
    let shape = TensorShape { r_bits: 16, c_bits: 4 };
    let (w, count) = (1usize, 6usize);
    let n_bits = shape.r_bits + shape.c_bits;
    let seeds = local_pair_seeds(9);
    let mut c = 500u64;
    let mut rnd = move || {
        c += 1;
        splitmix(c)
    };
    let hs_ = share_plain(&(0..count as u64).map(|i| splitmix(i) & 0xffff).collect::<Vec<_>>(), &mut rnd);
    let ls_ = share_plain(&(0..count as u64).map(|i| splitmix(i + 9) & 0xf).collect::<Vec<_>>(), &mut rnd);
    let g = AesGgm::new();
    let g = &g;
    let views: Vec<(Vec<dark_ram::tensor::TensorPrep>, Vec<(usize, Vec<u8>)>)> = std::thread::scope(|sc| {
        let handles: Vec<_> = taps([None, None, None])
            .into_iter()
            .enumerate()
            .map(|(me, mut ch)| {
                let (hs, ls) = (&hs_[me], &ls_[me]);
                sc.spawn(move || {
                    let mut ram = DpfRam::new(RssMem::zeros(me, n_bits, w), ScanConfig::default());
                    let mut ctx = PartyCtx::new(me, seeds[me], local_own_seed(9, me));
                    let preps = tensor_preps(&mut ctx, &mut ch, g, 0, count, shape).unwrap();
                    ch.received.clear();
                    let ix: Vec<RssIndex2> = (0..count).map(|i| RssIndex2 { h: hs.word(i), l: ls.word(i) }).collect();
                    ram.read_batch_tensor(&mut ctx, &mut ch, shape, &ix, &preps).unwrap();
                    (preps, ch.received)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    // Only the row points (16 bits) are checked; the column domain is too small for a chance-free count.
    let mut hits = 0;
    for t in 0..count {
        let [_a, b, h] = dark_ram::scan::roles(t as u64);
        for pair in 0..2 {
            let shares = [views[0].0[t].r_share[pair][0], views[1].0[t].r_share[pair][0], views[2].0[t].r_share[pair][0]];
            for me in 0..3 {
                let known: Vec<usize> = if me == b { vec![h] } else { vec![] };
                // First message from each peer: 4 shift words per access (pair 0 row, col, pair 1 row, col), then helper words.
                let peer_words: Vec<(usize, u64)> = views[me].1.iter().take(2).map(|(f, m)| (*f, words(m)[4 * t + 2 * pair])).collect();
                hits += guesses_hitting(shares, &known, me, &hs_[me].word(t), &peer_words, 16);
            }
        }
    }
    assert!(hits <= 1, "{hits} reconstructions of a row point from a party's view");
}


/// The opened shift `i - r` must be uniform over the ring, not just mod `2^n`: with `r < 2^n` its bits above `n`
/// were all zeros or all ones, which tells every custodian whether `i >= r`. Indices at both ends of the domain,
/// read by each party's own view (its sent word plus the two received), with both preprocessing sources.
#[test]
fn opened_shifts_do_not_reveal_the_borrow_above_the_domain() {
    let (n_bits, w, count) = (10usize, 1usize, 8usize);
    for dealer_free in [false, true] {
        let seeds = local_pair_seeds(12);
        let idx_plain: Vec<u64> = (0..count as u64).map(|k| if k % 2 == 0 { 0 } else { (1 << n_bits) - 1 }).collect();
        let idx = share_plain(&idx_plain, {
            let mut c = 900;
            move || {
                c += 1;
                splitmix(c)
            }
        });
        let mut dealer = TrustedDealer::new(13);
        let dealt: Vec<[dark_ram::scan::AccessPrep; 3]> = (0..count as u64).map(|t| dealer.deal(t, n_bits, w, AccessKind::Read)).collect();
        let g = AesGgm::new();
        let g = &g;
        let views: Vec<(Vec<dark_ram::scan::AccessPrep>, Vec<(usize, Vec<u8>)>)> = std::thread::scope(|sc| {
            let hs: Vec<_> = taps([None, None, None])
                .into_iter()
                .enumerate()
                .map(|(me, mut ch)| {
                    let ix = &idx[me];
                    let dealt = &dealt;
                    sc.spawn(move || {
                        let mut ram = DpfRam::new(RssMem::zeros(me, n_bits, w), ScanConfig::default());
                        let mut ctx = PartyCtx::new(me, seeds[me], local_own_seed(12, me));
                        let preps = if dealer_free { access_preps(&mut ctx, &mut ch, g, 0, count, n_bits, w, AccessKind::Read).unwrap() } else { dealt.iter().map(|d| d[me].clone()).collect() };
                        ch.received.clear();
                        let ixs: Vec<RssWord> = (0..count).map(|i| ix.word(i)).collect();
                        ram.read_batch(&mut ctx, &mut ch, &ixs, &preps).unwrap();
                        (preps, ch.received)
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let all_ones = u64::MAX >> n_bits;
        let mut borrow_visible = 0;
        for me in 0..3 {
            for t in 0..count {
                for pair in 0..2 {
                    let own = idx[me].word(t).a.wrapping_sub(views[me].0[t].r_share[pair]);
                    let opened = views[me].1.iter().take(2).fold(own, |a, (_, m)| a.wrapping_add(words(m)[2 * t + pair]));
                    // The low bits are the shift the protocol needs; the high bits must not be 0 or all ones.
                    let high = opened >> n_bits;
                    borrow_visible += (high == 0 || high == all_ones) as usize;
                }
            }
        }
        assert!(borrow_visible == 0, "dealer_free {dealer_free}: {borrow_visible} of 48 opened shifts show the borrow");
    }
}
