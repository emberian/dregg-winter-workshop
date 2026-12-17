//! Recursive length prefix: the encoding of headers, transactions, receipts, accounts and trie
//! nodes. Decoding is strict (canonical lengths, no trailing bytes).

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Bytes(Vec<u8>),
    List(Vec<Item>),
}

impl Item {
    pub fn bytes(&self) -> Result<&[u8], String> {
        match self {
            Item::Bytes(b) => Ok(b),
            Item::List(_) => Err("rlp: expected a byte string, found a list".into()),
        }
    }
    pub fn list(&self) -> Result<&[Item], String> {
        match self {
            Item::List(l) => Ok(l),
            Item::Bytes(_) => Err("rlp: expected a list, found a byte string".into()),
        }
    }
    /// A big-endian unsigned integer without leading zeros, at most 32 bytes.
    pub fn uint(&self) -> Result<Vec<u8>, String> {
        let b = self.bytes()?;
        if b.first() == Some(&0) || b.len() > 32 {
            return Err("rlp: integer with a leading zero or wider than 32 bytes".into());
        }
        Ok(b.to_vec())
    }
    pub fn u64(&self) -> Result<u64, String> {
        let b = self.uint()?;
        if b.len() > 8 {
            return Err("rlp: integer wider than 8 bytes".into());
        }
        Ok(b.iter().fold(0u64, |a, &x| (a << 8) | x as u64))
    }
}

fn len_prefix(out: &mut Vec<u8>, len: usize, short: u8) {
    if len < 56 {
        out.push(short + len as u8);
    } else {
        let be = (len as u64).to_be_bytes();
        let skip = be.iter().take_while(|&&b| b == 0).count();
        out.push(short + 55 + (8 - skip) as u8);
        out.extend_from_slice(&be[skip..]);
    }
}

pub fn encode_bytes(out: &mut Vec<u8>, b: &[u8]) {
    if b.len() == 1 && b[0] < 0x80 {
        out.push(b[0]);
    } else {
        len_prefix(out, b.len(), 0x80);
        out.extend_from_slice(b);
    }
}

/// Strip leading zero bytes of a big-endian integer.
pub fn trim(b: &[u8]) -> &[u8] {
    let skip = b.iter().take_while(|&&x| x == 0).count();
    &b[skip..]
}

pub fn encode_u64(out: &mut Vec<u8>, v: u64) {
    encode_bytes(out, trim(&v.to_be_bytes()));
}

pub fn encode(item: &Item) -> Vec<u8> {
    let mut out = Vec::new();
    encode_into(&mut out, item);
    out
}

fn encode_into(out: &mut Vec<u8>, item: &Item) {
    match item {
        Item::Bytes(b) => encode_bytes(out, b),
        Item::List(l) => {
            let mut body = Vec::new();
            for x in l {
                encode_into(&mut body, x);
            }
            wrap_list(out, &body);
        }
    }
}

/// The list header followed by `body`, which is the concatenation of encoded items.
pub fn wrap_list(out: &mut Vec<u8>, body: &[u8]) {
    len_prefix(out, body.len(), 0xc0);
    out.extend_from_slice(body);
}

/// Decode one item and return it with the number of bytes it took.
pub fn decode_prefix(b: &[u8]) -> Result<(Item, usize), String> {
    let first = *b.first().ok_or("rlp: empty input")?;
    let (is_list, off, len) = match first {
        0x00..=0x7f => return Ok((Item::Bytes(vec![first]), 1)),
        0x80..=0xb7 => (false, 1, (first - 0x80) as usize),
        0xb8..=0xbf => {
            let n = (first - 0xb7) as usize;
            (false, 1 + n, long_len(b, n)?)
        }
        0xc0..=0xf7 => (true, 1, (first - 0xc0) as usize),
        0xf8..=0xff => {
            let n = (first - 0xf7) as usize;
            (true, 1 + n, long_len(b, n)?)
        }
    };
    let end = off.checked_add(len).ok_or("rlp: length overflow")?;
    if end > b.len() {
        return Err("rlp: item runs past the input".into());
    }
    let body = &b[off..end];
    if is_list {
        let mut items = Vec::new();
        let mut i = 0;
        while i < body.len() {
            let (x, n) = decode_prefix(&body[i..])?;
            items.push(x);
            i += n;
        }
        Ok((Item::List(items), end))
    } else {
        if len == 1 && body[0] < 0x80 {
            return Err("rlp: single byte below 0x80 given a length prefix".into());
        }
        Ok((Item::Bytes(body.to_vec()), end))
    }
}

fn long_len(b: &[u8], n: usize) -> Result<usize, String> {
    if b.len() < 1 + n || n > 8 {
        return Err("rlp: truncated length".into());
    }
    if b[1] == 0 {
        return Err("rlp: length with a leading zero".into());
    }
    let len = b[1..1 + n].iter().fold(0usize, |a, &x| (a << 8) | x as usize);
    if len < 56 {
        return Err("rlp: long form for a short length".into());
    }
    Ok(len)
}

/// Decode exactly one item covering all of `b`.
pub fn decode(b: &[u8]) -> Result<Item, String> {
    let (x, n) = decode_prefix(b)?;
    if n != b.len() {
        return Err("rlp: trailing bytes".into());
    }
    Ok(x)
}
