// Native host for the finite activities in activities/*.lean.
// Only an actual observation chooses an arm. An interruption, even after
// a host write, propagates immediately. The next call starts at entry.

macro_rules! activity_ops {
    (RelayOp; $($op:ident => $name:literal,)+) => {
        activity_ops!(@declare RelayOp; $($op => $name,)+);
        impl From<RelayOp> for WorkerOp {
            fn from(op: RelayOp) -> Self {
                match op { $(RelayOp::$op => Self::$op,)+ }
            }
        }
    };
    ($ty:ident; $($op:ident => $name:literal,)+) => {
        activity_ops!(@declare $ty; $($op => $name,)+);
    };
    (@declare $ty:ident; $($op:ident => $name:literal,)+) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum $ty { $($op,)+ }
        impl $ty {
            pub fn name(self) -> &'static str {
                match self { $(Self::$op => $name,)+ }
            }
        }
    };
}

include!("program/generated.rs");

pub type LeaseOp = WorkerOp;

/// Check a fresh reservation without overflowing the lifetime total.
pub fn capacity(base: u64, reserved: u64, balance: u128) -> bool {
    base < MAX_FEE && reserved <= BUDGET - WORKER_WEI && u128::from(WORKER_WEI) <= balance
}

#[cfg(test)]
mod tests {
    use super::*;
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../activities/CheckRust.rs"
    ));
}
