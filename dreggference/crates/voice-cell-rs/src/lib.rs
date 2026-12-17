//! The voice cell (`PanZk.Bushel.Voice`, panzk/lean/PanZk/Bushel/Voice.lean) as a Solana
//! program written by hand, reading the runtime's serialized input at the offsets of
//! `SolanaLift.Compile.Bushel` (`cellDataOff`, `cellDataLen`, `ixLenOff`, `cellLayout`) with
//! the checks and codes of its `cellPre`. This is the program the Lean-compiled ELF of
//! `cellProgram Voice.sg 9 Voice.voiceProg` is compared with in
//! `tests/lean_sbpf_voice_litesvm.rs`.
//!
//! Accounts: 0 the authority (signer, no data), 1 the cell (a 32-byte header, the authority's
//! key, then the ten cell words: the nine state words and the refusal code). Instruction data:
//! the fifteen call words. A call the voice refuses succeeds with the refusal's code in the last
//! cell and the state unchanged; a tag that names no operation fails with code 1.
#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

/// `Voice.sg`: fifteen argument words, ten cells.
const NARGS: usize = 15;
const NCELLS: usize = 10;

/// The offsets of `SolanaLift.Compile.Bushel`, by its names.
const CELL_DATA_OFF: usize = 10432;
const CELL_DATA_LEN: usize = 32 + 8 * NCELLS;
const IX_LEN_OFF: usize = CELL_DATA_OFF + CELL_DATA_LEN + 10240 + 8;
/// `cellLayout`: argument word 0, cell 0.
const ARG_OFF: usize = IX_LEN_OFF + 8;
const CELL_OFF: usize = CELL_DATA_OFF + 32;
/// The fields `cellPre` reads.
const N_ACCOUNTS: usize = 0;
const SIGNER0: usize = 9;
const KEY0: usize = 16;
const LEN0: usize = 88;
const DUP1: usize = 10344;
const LEN1: usize = 10424;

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
const CSEQ: usize = 6;
const P0: usize = 8;
/// Cells (`Voice.St.cells`, then the refusal code).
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
    rd64(p, ARG_OFF + 8 * i)
}

#[inline(always)]
unsafe fn cell(p: *const u8, j: usize) -> u64 {
    rd64(p, CELL_OFF + 8 * j)
}

#[inline(always)]
unsafe fn set_cell(p: *mut u8, j: usize, v: u64) {
    core::ptr::write_unaligned(p.add(CELL_OFF + 8 * j) as *mut u64, v)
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
    if rd64(input, N_ACCOUNTS) != 2 {
        return 2;
    }
    if *input.add(SIGNER0) != 1 {
        return 3;
    }
    if rd64(input, LEN0) != 0 {
        return 4;
    }
    if *input.add(DUP1) != 0xff {
        return 5;
    }
    if rd64(input, LEN1) != CELL_DATA_LEN as u64 {
        return 6;
    }
    if rd64(input, IX_LEN_OFF) != (8 * NARGS) as u64 {
        return 7;
    }
    let mut i = 0;
    while i < 4 {
        if rd64(input, KEY0 + 8 * i) != rd64(input, CELL_DATA_OFF + 8 * i) {
            return 8;
        }
        i += 1;
    }
    set_cell(input, WHY, 0);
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
    0
}
