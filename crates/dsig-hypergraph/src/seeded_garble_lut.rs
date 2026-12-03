//! Deterministic seeded one-hot garbling of a six-bit lookup table.
//!
//! The garbler commits to `(seed_b, Digest(Tables_b))`. Six selected input labels determine one
//! secret address; decoding nevertheless visits all 64 rows and returns a syntactically valid
//! 32-byte label for every row. Selection XORs masked candidates, so neither a corrupt row nor a
//! secret address can introduce an abort branch. A canary opening reveals only `seed_b`: the
//! auditor deterministically regenerates the input labels, output labels, ciphertext rows and
//! digest for the public function table.

use dsig_field::keccak::{DOMAIN_SEEDED_GARBLE, turboshake256};

pub const ONE_HOT_LUT_BITS: usize = 6;
pub const ONE_HOT_LUT_ENTRIES: usize = 1 << ONE_HOT_LUT_BITS;
pub const WIRE_LABEL_BYTES: usize = 32;

pub type WireLabel = [u8; WIRE_LABEL_BYTES];
pub type QuantizedTable = [i64; ONE_HOT_LUT_ENTRIES];

fn framed(parts: &[&[u8]]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for part in parts {
        bytes.extend_from_slice(&(part.len() as u64).to_le_bytes());
        bytes.extend_from_slice(part);
    }
    bytes
}

fn digest(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(&framed(parts), DOMAIN_SEEDED_GARBLE, &mut out);
    out
}

fn function_bytes(table: &QuantizedTable) -> Vec<u8> {
    table.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn row_pad(labels: &[WireLabel; ONE_HOT_LUT_BITS], row: usize) -> WireLabel {
    let row = (row as u64).to_le_bytes();
    let mut parts: Vec<&[u8]> = Vec::with_capacity(ONE_HOT_LUT_BITS + 2);
    parts.push(b"row-pad");
    parts.push(&row);
    parts.extend(labels.iter().map(WireLabel::as_slice));
    digest(&parts)
}

fn xor_label(a: WireLabel, b: WireLabel) -> WireLabel {
    core::array::from_fn(|i| a[i] ^ b[i])
}

/// The public garbled table. Every ciphertext row is exactly one wire label.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GarbledTable {
    pub rows: [WireLabel; ONE_HOT_LUT_ENTRIES],
}

/// The garbler's deterministic secrets. Evaluators receive only one label per input bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GarblerSecrets {
    pub input_labels: [[WireLabel; 2]; ONE_HOT_LUT_BITS],
    pub output_labels: [WireLabel; ONE_HOT_LUT_ENTRIES],
}

/// A deterministic seeded garble and its canary binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeededGarble {
    pub table: GarbledTable,
    pub secrets: GarblerSecrets,
    pub table_digest: [u8; 32],
    pub commitment: [u8; 32],
}

impl SeededGarble {
    pub fn new(seed_b: &[u8; 32], function: &QuantizedTable) -> Self {
        let input_labels: [[WireLabel; 2]; ONE_HOT_LUT_BITS] = core::array::from_fn(|bit| {
            core::array::from_fn(|value| {
                let bit = (bit as u64).to_le_bytes();
                let value = (value as u64).to_le_bytes();
                digest(&[b"input-label", seed_b, &bit, &value])
            })
        });
        let output_labels: [WireLabel; ONE_HOT_LUT_ENTRIES] = core::array::from_fn(|row| {
            let at = (row as u64).to_le_bytes();
            let value = function[row].to_le_bytes();
            digest(&[b"output-label", seed_b, &at, &value])
        });
        let rows: [WireLabel; ONE_HOT_LUT_ENTRIES] = core::array::from_fn(|row| {
            let labels: [WireLabel; ONE_HOT_LUT_BITS] =
                core::array::from_fn(|bit| input_labels[bit][(row >> bit) & 1]);
            xor_label(output_labels[row], row_pad(&labels, row))
        });
        let table = GarbledTable { rows };
        let table_digest = table.digest(function);
        let commitment = digest(&[b"commitment/v1", seed_b, &table_digest]);
        Self { table, secrets: GarblerSecrets { input_labels, output_labels }, table_digest, commitment }
    }

    /// One label per bit, for the evaluator's secret six-bit address.
    pub fn selected_labels(&self, address: u8) -> Option<[WireLabel; ONE_HOT_LUT_BITS]> {
        (address < ONE_HOT_LUT_ENTRIES as u8).then(|| {
            core::array::from_fn(|bit| self.secrets.input_labels[bit][((address >> bit) & 1) as usize])
        })
    }

    /// The expected output label, exposed to the garbler for protocol composition and tests.
    pub fn expected_output(&self, address: usize) -> Option<WireLabel> {
        self.secrets.output_labels.get(address).copied()
    }
}

impl GarbledTable {
    pub fn digest(&self, function: &QuantizedTable) -> [u8; 32] {
        let function = function_bytes(function);
        let rows: Vec<u8> = self.rows.iter().flatten().copied().collect();
        digest(&[b"tables/v1", &function, &rows])
    }
}

/// Decode every row. Wrong rows are still ordinary 32-byte wire labels; there is no validity tag,
/// `Option`, early return, or address-dependent control flow in this function.
pub fn total_decode(
    table: &GarbledTable,
    selected: &[WireLabel; ONE_HOT_LUT_BITS],
) -> [WireLabel; ONE_HOT_LUT_ENTRIES] {
    core::array::from_fn(|row| xor_label(table.rows[row], row_pad(selected, row)))
}

/// The evaluator's abort predicate is identically false, independently of the secret address.
pub const fn evaluator_aborts(_secret_address: u8) -> bool {
    false
}

/// Select the secret-address candidate without a data-dependent abort or indexing operation.
pub fn evaluate_total(
    table: &GarbledTable,
    selected: &[WireLabel; ONE_HOT_LUT_BITS],
    secret_address: u8,
) -> WireLabel {
    let decoded = total_decode(table, selected);
    let mut out = [0u8; WIRE_LABEL_BYTES];
    for (row, candidate) in decoded.iter().enumerate() {
        let difference = row as u8 ^ secret_address;
        let nonzero = ((difference | difference.wrapping_neg()) >> 7) & 1;
        let mask = nonzero.wrapping_sub(1);
        for (o, c) in out.iter_mut().zip(candidate) {
            *o ^= c & mask;
        }
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GarbleConviction {
    InvalidSeededGarble,
}

/// A canary carries no user activation: its seed opening authenticates the complete deterministic
/// table and the committed function, rather than merely checking that selected rows decrypt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanaryAudit {
    pub commitment: [u8; 32],
    pub function: QuantizedTable,
    pub published: GarbledTable,
}

impl CanaryAudit {
    pub fn new(seed_b: &[u8; 32], function: &QuantizedTable) -> (Self, SeededGarble) {
        let garble = SeededGarble::new(seed_b, function);
        let audit = Self {
            commitment: garble.commitment,
            function: *function,
            published: garble.table.clone(),
        };
        (audit, garble)
    }

    pub fn verify(&self, opened_seed: &[u8; 32]) -> Result<(), GarbleConviction> {
        let regenerated = SeededGarble::new(opened_seed, &self.function);
        if regenerated.commitment == self.commitment
            && regenerated.table_digest == self.published.digest(&self.function)
            && regenerated.table == self.published
        {
            Ok(())
        } else {
            Err(GarbleConviction::InvalidSeededGarble)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn function() -> QuantizedTable {
        core::array::from_fn(|i| {
            let x = i as i64 - 32;
            x * x - 3 * x + 7
        })
    }

    #[test]
    fn every_address_decodes_without_selective_failure() {
        let seed = [7u8; 32];
        let garble = SeededGarble::new(&seed, &function());
        for address in 0..ONE_HOT_LUT_ENTRIES as u8 {
            let labels = garble.selected_labels(address).unwrap();
            let decoded = total_decode(&garble.table, &labels);
            assert_eq!(decoded.len(), ONE_HOT_LUT_ENTRIES);
            assert!(!evaluator_aborts(address));
            assert_eq!(evaluate_total(&garble.table, &labels, address), garble.expected_output(address as usize).unwrap());
        }
        let same = SeededGarble::new(&seed, &function());
        assert_eq!(same, garble);
        assert_ne!(SeededGarble::new(&[8u8; 32], &function()).commitment, garble.commitment);
    }

    #[test]
    fn canary_convicts_one_corrupted_row_and_wrong_functions() {
        let seed = [11u8; 32];
        let (audit, _) = CanaryAudit::new(&seed, &function());
        audit.verify(&seed).unwrap();
        assert_eq!(audit.verify(&[12u8; 32]), Err(GarbleConviction::InvalidSeededGarble));

        let mut row = audit.clone();
        row.published.rows[19][3] ^= 1;
        assert_eq!(row.verify(&seed), Err(GarbleConviction::InvalidSeededGarble));
        let labels = SeededGarble::new(&seed, &function()).selected_labels(19).unwrap();
        let decoded = total_decode(&row.published, &labels);
        assert_eq!(decoded.len(), ONE_HOT_LUT_ENTRIES);
        assert!(!evaluator_aborts(19));

        let mut wrong_function = audit;
        wrong_function.function = [0; ONE_HOT_LUT_ENTRIES];
        assert_eq!(wrong_function.verify(&seed), Err(GarbleConviction::InvalidSeededGarble));
    }
}
