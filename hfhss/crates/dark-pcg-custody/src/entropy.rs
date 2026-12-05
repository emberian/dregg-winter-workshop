// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Operating-system CSPRNG (`/dev/urandom`).

use std::fs::File;
use std::io::{self, Read};

pub struct OsEntropy(File);

impl OsEntropy {
    pub fn open() -> io::Result<Self> {
        Ok(Self(File::open("/dev/urandom")?))
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        self.0.read_exact(out).expect("OS entropy");
    }

    pub fn seed32(&mut self) -> [u8; 32] {
        let mut s = [0u8; 32];
        self.fill(&mut s);
        s
    }
}
