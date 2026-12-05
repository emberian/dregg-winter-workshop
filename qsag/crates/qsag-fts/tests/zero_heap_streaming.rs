//! Counting-allocator verification proving `0 B` heap allocation across the streaming
//! `Compact1122`, `Compact1122VerifyCursor`, `RotatedEpochVote`, `BeltLatchFixedState`, and
//! `JortsPoseidon2` wire verifiers (contrasted against the `2,730,000 B` `FrontierDpTable`).

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

struct CountingAlloc;

static ALLOC_CALLS: AtomicUsize = AtomicUsize::new(0);
static ALLOC_BYTES: AtomicUsize = AtomicUsize::new(0);
static LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);
static PEAK_BYTES: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            ALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
            ALLOC_BYTES.fetch_add(layout.size(), Ordering::Relaxed);
            let cur = LIVE_BYTES.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            PEAK_BYTES.fetch_max(cur, Ordering::Relaxed);
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size(), Ordering::Relaxed);
        unsafe { System.dealloc(ptr, layout) };
    }
}

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

fn measure_allocs<R>(f: impl FnOnce() -> R) -> (R, usize, usize, usize) {
    let base_live = LIVE_BYTES.load(Ordering::SeqCst);
    ALLOC_CALLS.store(0, Ordering::SeqCst);
    ALLOC_BYTES.store(0, Ordering::SeqCst);
    PEAK_BYTES.store(base_live, Ordering::SeqCst);
    let out = f();
    let calls = ALLOC_CALLS.load(Ordering::SeqCst);
    let bytes = ALLOC_BYTES.load(Ordering::SeqCst);
    let peak_delta = PEAK_BYTES.load(Ordering::SeqCst).saturating_sub(base_live);
    (out, calls, bytes, peak_delta)
}

#[test]
fn compact1122_jorts_and_belt_latch_wire_verifiers_allocate_zero_heap_bytes() {
    use qsag_accel::CpuReferenceBackend;
    use qsag_core::belt_latch::{BELT_LATCH_MAX_STATE_BYTES, BeltLatchError, BeltLatchFixedState};
    use qsag_core::poseidon2_mpc::{
        HEM_JORTS_PK_BYTES, HEM_JORTS_SIG_BYTES, verify_hem_jorts_signature_wire,
    };
    use qsag_fts::{
        COMPACT1122_SIG_BYTES, COMPACT1122_VOTE_BYTES, Compact1122VerifyCursor, EpochKeyLink,
        FrontierDpTable, FrontierFtsError, FrontierFtsProfile, FrontierFtsSigningKey, FtsEpochWal,
        verify_compact1122_wire, verify_compact1122_wire_sbf,
        verify_rotated_epoch_vote_compact1122_wire,
    };

    #[derive(Default)]
    struct MemFtsWal(u8);
    impl FtsEpochWal for MemFtsWal {
        fn uses_completed(&self, _key: &[u8; 32]) -> Result<u8, FrontierFtsError> {
            Ok(self.0)
        }
        fn reserve_use(&mut self, _key: &[u8; 32], next: u8) -> Result<(), FrontierFtsError> {
            self.0 = next;
            Ok(())
        }
    }

    let profile = FrontierFtsProfile::Compact1122;
    let (dp, _, dp_bytes, dp_peak) = measure_allocs(|| FrontierDpTable::build(profile));
    assert!(
        dp_bytes >= 2_730_000 && dp_peak >= 2_730_000,
        "legacy FrontierDpTable::build allocated {dp_bytes} B (peak {dp_peak} B)"
    );

    let accel = CpuReferenceBackend::new();
    let mut sk = FrontierFtsSigningKey::keygen(
        profile,
        [0x11; 32],
        [0x22; 32],
        [0x33; 32],
        true,
        &accel,
    )
    .attach_wal(Box::new(MemFtsWal::default()))
    .unwrap();
    let mut vote_sk = FrontierFtsSigningKey::keygen(
        profile,
        [0x44; 32],
        [0x55; 32],
        [0x33; 32],
        true,
        &accel,
    )
    .attach_wal(Box::new(MemFtsWal::default()))
    .unwrap();
    let msg = b"zero-heap solana sbf verification gate";
    let sig = sk.sign(&dp, msg, &[0x66; 32]).unwrap();
    let sig_wire: [u8; COMPACT1122_SIG_BYTES] = sig.to_bytes(profile).try_into().unwrap();
    let pk_root: [u8; 32] = sk.pk.root.as_slice().try_into().unwrap();

    let vote = vote_sk
        .sign_rotated_epoch_vote(
            &dp,
            &[0x77; 32],
            EpochKeyLink {
                epoch: 9,
                next_epoch_pk_root: pk_root,
            },
            [0x88; 32],
            &[0x99; 32],
        )
        .unwrap();
    let vote_wire: [u8; COMPACT1122_VOTE_BYTES] = vote.to_bytes(profile).try_into().unwrap();
    let vote_root: [u8; 32] = vote_sk.pk.root.as_slice().try_into().unwrap();

    // 1. Host SIMD wire verifier: strictly 0 heap allocations, 0 B peak heap.
    let (res, calls, bytes, peak) =
        measure_allocs(|| verify_compact1122_wire(&sk.pk.pk_seed, &pk_root, msg, &sig_wire));
    assert_eq!(res, Ok(()));
    assert_eq!((calls, bytes, peak), (0, 0, 0));

    // 2. Stack-minimal SBF single-lane wire verifier: strictly 0 heap allocations, 0 B peak heap.
    let (res, calls, bytes, peak) =
        measure_allocs(|| verify_compact1122_wire_sbf(&sk.pk.pk_seed, &pk_root, msg, &sig_wire));
    assert_eq!(res, Ok(()));
    assert_eq!((calls, bytes, peak), (0, 0, 0));

    // 3. Resumable SBF chunked cursor (`init` + `to_bytes` + `from_bytes` + `step` loop): 0 B heap.
    let (done, calls, bytes, peak) = measure_allocs(|| {
        let mut cursor =
            Compact1122VerifyCursor::init(&sk.pk.pk_seed, &pk_root, msg, &sig_wire).unwrap();
        loop {
            let snap = cursor.to_bytes();
            cursor = Compact1122VerifyCursor::from_bytes(&snap).unwrap();
            if cursor
                .step(&sk.pk.pk_seed, &pk_root, msg, &sig_wire, 350)
                .unwrap()
            {
                break true;
            }
        }
    });
    assert!(done);
    assert_eq!((calls, bytes, peak), (0, 0, 0));

    // 4. 1,194-byte `RotatedEpochVote` wire verifier: 0 B heap.
    let (next_pk, calls, bytes, peak) = measure_allocs(|| {
        verify_rotated_epoch_vote_compact1122_wire(
            &vote_sk.pk.pk_seed,
            &vote_root,
            &[0x77; 32],
            9,
            &[0x88; 32],
            &vote_wire,
        )
    });
    assert_eq!(next_pk, Ok((sk.pk.pk_seed, pk_root)));
    assert_eq!((calls, bytes, peak), (0, 0, 0));

    // 5. `BeltLatchFixedState` encode/decode/bind_consensus_slot: 0 B heap.
    let (latch_res, calls, bytes, peak) = measure_allocs(|| {
        let mut st = BeltLatchFixedState::new_empty();
        let mut buf = [0u8; BELT_LATCH_MAX_STATE_BYTES];
        st.bind_consensus_slot(6, 0, &[0xAA; 32], &[0xBB; 32], &[1, 2, 3])
            .unwrap();
        let n = st.encode_into(&mut buf).unwrap();
        let mut recovered = BeltLatchFixedState::decode_exact(&buf[..n]).unwrap();
        recovered.bind_consensus_slot(6, 0, &[0xAA; 32], &[0xBB; 32], &[1, 2, 3])
    });
    assert_eq!(latch_res, Err(BeltLatchError::EpochConsumed));
    assert_eq!((calls, bytes, peak), (0, 0, 0));

    // 6. Negative rejection on tampered Compact1122 & Jorts wire bytes also allocates 0 B heap.
    let mut bad_sig = sig_wire;
    bad_sig[COMPACT1122_SIG_BYTES - 1] ^= 1;
    let (bad_res, calls, bytes, peak) =
        measure_allocs(|| verify_compact1122_wire_sbf(&sk.pk.pk_seed, &pk_root, msg, &bad_sig));
    assert_eq!(bad_res, Err(FrontierFtsError::SignatureVerificationFailed));
    assert_eq!((calls, bytes, peak), (0, 0, 0));

    let mut dummy_jorts_pk = [0u8; HEM_JORTS_PK_BYTES];
    dummy_jorts_pk[0] = 1;
    let dummy_jorts_sig = [0u8; HEM_JORTS_SIG_BYTES];
    let (jorts_res, calls, bytes, peak) = measure_allocs(|| {
        verify_hem_jorts_signature_wire(&dummy_jorts_pk, & [0u8; 8192], &dummy_jorts_sig)
    });
    assert_eq!(jorts_res, None);
    assert_eq!((calls, bytes, peak), (0, 0, 0));
}
