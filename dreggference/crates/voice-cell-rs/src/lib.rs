//! The voice cell (`PanZk.Bushel.Voice`, panzk/lean/PanZk/Bushel/Voice.lean) as a Solana
//! program written by hand: the program `voiceCell REGISTRY` of
//! `SolanaLift.Compile.Cells` (solana-lift/lean) with the same input offsets, checks and codes.
//! `tests/lean_sbpf_voice_litesvm.rs` runs it beside the Lean-compiled ELF.
//!
//! Accounts (`SolanaLift.Compile.Bushel`, "The accounts of a cell call"): 0 the signer (no
//! data); 1 its principal account (owned by the principal registry's program `REGISTRY`: the
//! signer's key, then the principal's word); 2 the cell (the ten cell words: the nine state
//! words and the refusal code); 3 the Clock sysvar. Instruction data: the fifteen call words
//! `tag caller actor floor ceil era seq co p0 .. p6`. Before the voice runs, `cellPre`'s checks
//! with their codes 2 to 17; after an accepted call, `cellPost`'s check with code 18. A call the
//! voice refuses succeeds with the refusal's code in the last cell and the state unchanged; a tag
//! that names no operation fails with code 1.
#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

const fn seq32(first: u8) -> [u8; 32] {
    let mut a = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        a[i] = first + i as u8;
        i += 1;
    }
    a
}

/// The address of the principal registry's program in the test deployment: the argument of
/// `solana-lift-cell voice` in scripts/artifacts.tsv (job dregg/voice-cell-lean). A deployment
/// chooses its own and recompiles both programs.
pub const REGISTRY: [u8; 32] = seq32(0x10);

/// The address of the Clock sysvar, `SysvarC1ock11111111111111111111111111111111`, as four
/// little-endian words (`clockAddr`).
pub const CLOCK_ADDR: [u64; 4] = [0xc974c71817d5a706, 0xb65e1d6998635628, 0x5c6d4b9ba3b85e8b, 0x00000000215b5573];

/// An address as four little-endian words (`Addr`).
pub const fn addr_words(x: &[u8; 32]) -> [u64; 4] {
    let mut w = [0u64; 4];
    let mut i = 0;
    while i < 32 {
        w[i / 8] |= (x[i] as u64) << (8 * (i % 8));
        i += 1;
    }
    w
}

const REGISTRY_WORDS: [u64; 4] = addr_words(&REGISTRY);

/// `Voice.sg`: fifteen argument words, ten cells; the first nine are state words.
const NARGS: usize = 15;
const NCELLS: usize = 10;
const K: usize = 9;

/// The offsets of `SolanaLift.Compile.Bushel`, by its names, for the voice.
const SIGNER_KEY_OFF: usize = 16;
const PR_REC_OFF: usize = 10344;
const PR_DATA_OFF: usize = PR_REC_OFF + 88;
const CELL_REC_OFF: usize = PR_REC_OFF + 88 + 40 + 10240 + 8;
const CELL_DATA_OFF: usize = CELL_REC_OFF + 88;
const CELL_DATA_LEN: usize = 8 * NCELLS;
const CLOCK_REC_OFF: usize = CELL_DATA_OFF + CELL_DATA_LEN + 10240 + 8;
const IX_LEN_OFF: usize = CLOCK_REC_OFF + 88 + 40 + 10240 + 8;
const ARGS_OFF: usize = IX_LEN_OFF + 8;
/// Within an account's record: the duplicate marker, the key, the owner, the data length.
const DUP: usize = 0;
const KEY: usize = 8;
const OWNER: usize = 40;
const LEN: usize = 80;
/// Within the serialized input: the account count, account 0's signer byte and data length.
const N_ACCOUNTS: usize = 0;
const SIGNER0: usize = 9;
const LEN0: usize = 88;
const NOT_DUP: u8 = 0xff;

/// `Voice.Why.code`.
const UNAUTHORIZED_CALLER: u64 = 1;
const STALE_SEQ: u64 = 7;
const OCCUPIED: u64 = 14;
const VACANT: u64 = 15;
const BAD_PARAMS: u64 = 16;
const EXHAUSTED: u64 = 24;

/// The code of a tag that names no operation (`rejectCode`).
const REJECT: u64 = 1;

/// Call words (`Voice.Call.words`).
const TAG: usize = 0;
const CALLER: usize = 1;
const ACTOR: usize = 2;
const FLOOR: usize = 3;
const CEIL: usize = 4;
const ERA: usize = 5;
const CSEQ: usize = 6;
const CO: usize = 7;
const P0: usize = 8;
/// Cells (`Voice.St.cells`, then the refusal code); `voiceShape`: the sequence word, the name.
const SEQ: usize = 0;
const VOICE: usize = 1;
const NAME: usize = 2;
const WHY: usize = 9;

#[inline(always)]
unsafe fn rd64(p: *const u8, off: usize) -> u64 {
    core::ptr::read_unaligned(p.add(off) as *const u64)
}

#[inline(always)]
unsafe fn arg(p: *const u8, i: usize) -> u64 {
    rd64(p, ARGS_OFF + 8 * i)
}

#[inline(always)]
unsafe fn cell(p: *const u8, j: usize) -> u64 {
    rd64(p, CELL_DATA_OFF + 8 * j)
}

#[inline(always)]
unsafe fn set_cell(p: *mut u8, j: usize, v: u64) {
    core::ptr::write_unaligned(p.add(CELL_DATA_OFF + 8 * j) as *mut u64, v)
}

/// The four words at `off` are the address `x`.
#[inline(always)]
unsafe fn is_addr(p: *const u8, off: usize, x: &[u64; 4]) -> bool {
    rd64(p, off) == x[0] && rd64(p, off + 8) == x[1] && rd64(p, off + 16) == x[2] && rd64(p, off + 24) == x[3]
}

/// The four words at `a` and at `b` are equal.
#[inline(always)]
unsafe fn same_addr(p: *const u8, a: usize, b: usize) -> bool {
    rd64(p, a) == rd64(p, b)
        && rd64(p, a + 8) == rd64(p, b + 8)
        && rd64(p, a + 16) == rd64(p, b + 16)
        && rd64(p, a + 24) == rd64(p, b + 24)
}

/// `cellPre REGISTRY Voice.sg`: the code of the first check that fails, or 0.
#[inline(always)]
unsafe fn pre(p: *const u8) -> u64 {
    if rd64(p, N_ACCOUNTS) != 4 {
        2
    } else if *p.add(SIGNER0) != 1 {
        3
    } else if rd64(p, LEN0) != 0 {
        4
    } else if *p.add(PR_REC_OFF + DUP) != NOT_DUP {
        5
    } else if rd64(p, PR_REC_OFF + LEN) != 40 {
        6
    } else if !is_addr(p, PR_REC_OFF + OWNER, &REGISTRY_WORDS) {
        7
    } else if !same_addr(p, SIGNER_KEY_OFF, PR_DATA_OFF) {
        8
    } else if *p.add(CELL_REC_OFF + DUP) != NOT_DUP {
        9
    } else if rd64(p, CELL_REC_OFF + LEN) != CELL_DATA_LEN as u64 {
        10
    } else if *p.add(CLOCK_REC_OFF + DUP) != NOT_DUP {
        11
    } else if rd64(p, CLOCK_REC_OFF + LEN) != 40 {
        12
    } else if !is_addr(p, CLOCK_REC_OFF + KEY, &CLOCK_ADDR) {
        13
    } else if rd64(p, IX_LEN_OFF) != (8 * NARGS) as u64 {
        14
    } else if arg(p, CALLER) != rd64(p, PR_DATA_OFF + 32) {
        15
    } else if arg(p, ACTOR) != arg(p, CALLER) || arg(p, FLOOR) != 0 || arg(p, CEIL) != u64::MAX || arg(p, CO) != 0 {
        16
    } else if arg(p, ERA) != rd64(p, CLOCK_REC_OFF + 88) {
        17
    } else {
        0
    }
}

/// `cellPost voiceShape`: unless the sequence word is zero, the name is the cell account's
/// address then three zeros.
#[inline(always)]
unsafe fn post(p: *const u8) -> bool {
    cell(p, SEQ) == 0
        || (same_addr(p, CELL_DATA_OFF + 8 * NAME, CELL_REC_OFF + KEY)
            && cell(p, NAME + 4) == 0
            && cell(p, NAME + 5) == 0
            && cell(p, NAME + 6) == 0)
}

/// The checks every operation on an open voice makes (`Voice.live`), in order: the code of the
/// first that fails.
#[inline(always)]
unsafe fn live(p: *const u8) -> u64 {
    let seq = cell(p, SEQ);
    if seq == 0 {
        VACANT
    } else if arg(p, CSEQ) != seq {
        STALE_SEQ
    } else if seq == u64::MAX {
        EXHAUSTED
    } else if arg(p, CALLER) != cell(p, VOICE) {
        UNAUTHORIZED_CALLER
    } else {
        0
    }
}

/// # Safety
/// `input` is the buffer the runtime passes to a program's entrypoint.
#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    match pre(input) {
        0 => {}
        code => return code,
    }
    let mut j = K;
    while j < NCELLS {
        set_cell(input, j, 0);
        j += 1;
    }
    let why = match arg(input, TAG) {
        // open: a vacant cell takes the stated name and speaks for its caller.
        0 => {
            let mut any = 0;
            let mut i = 0;
            while i < 7 {
                any |= arg(input, P0 + i);
                i += 1;
            }
            if cell(input, SEQ) != 0 {
                OCCUPIED
            } else if arg(input, CSEQ) != 0 {
                STALE_SEQ
            } else if any == 0 {
                BAD_PARAMS
            } else {
                set_cell(input, SEQ, 1);
                set_cell(input, VOICE, arg(input, CALLER));
                let mut i = 0;
                while i < 7 {
                    set_cell(input, NAME + i, arg(input, P0 + i));
                    i += 1;
                }
                0
            }
        }
        // say: one statement at the cell's sequence number.
        1 => match live(input) {
            0 => {
                set_cell(input, SEQ, cell(input, SEQ).wrapping_add(1));
                0
            }
            y => y,
        },
        // pass: the principal that speaks hands the voice on.
        2 => match live(input) {
            0 if arg(input, P0) == 0 => BAD_PARAMS,
            0 => {
                set_cell(input, VOICE, arg(input, P0));
                set_cell(input, SEQ, cell(input, SEQ).wrapping_add(1));
                0
            }
            y => y,
        },
        _ => return REJECT,
    };
    set_cell(input, WHY, why);
    if !post(input) {
        return 18;
    }
    0
}
