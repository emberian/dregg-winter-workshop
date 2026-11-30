//! The emitted examples prove and verify, and statements and witnesses tampered through the port
//! map do not. A `.wit` file that supplies a fixed column of the range table is refused.

use dsig_field::Fp;
use dsig_field::fp::P;
use dsig_piop::ir::ColumnKind;
use dsig_piop::{DescriptorError, WitnessError, ZkVerifyError};
use panzk_prove::{
    Cell, Column, Columns, ColumnsError, FIXED_COLUMNS, Ports, RANGE_ROWS, RANGE_TABLE,
    fixed_value, load, parse_columns, parse_pin, parse_ports, prove, public_inputs, verify,
    witness,
};

struct Example {
    name: &'static str,
    cbor: &'static [u8],
    pin: &'static str,
    wit: &'static str,
    ports: &'static str,
}

macro_rules! example {
    ($name:literal) => {
        Example {
            name: $name,
            cbor: include_bytes!(concat!("../artifacts/", $name, ".dsig.cbor")),
            pin: include_str!(concat!("../artifacts/", $name, ".pin")),
            wit: include_str!(concat!("../artifacts/", $name, ".wit")),
            ports: include_str!(concat!("../artifacts/", $name, ".ports")),
        }
    };
}

fn examples() -> Vec<Example> {
    vec![
        example!("while"),
        example!("sum_to_n"),
        example!("mem_swap"),
        example!("max_shift"),
        example!("mul"),
        example!("pan_sum"),
        example!("pan_break"),
        example!("pan_swap"),
    ]
}

fn run(e: &Example, prover: &Columns, verifier_public: &[Column]) -> Result<(), ZkVerifyError> {
    let pin = parse_pin(e.pin).expect("pin file");
    let desc = load(e.cbor, &pin).unwrap_or_else(|err| panic!("{}: {err:?}", e.name));
    let w = witness(&desc, prover).expect("columns fit the descriptor");
    let public = public_inputs(&desc, verifier_public).expect("public columns fit");
    verify(&public, &prove(&w, [7; 32]))
}

fn columns(e: &Example) -> Columns {
    parse_columns(e.wit).unwrap_or_else(|err| panic!("{}: {err}", e.name))
}

fn ports(e: &Example) -> Ports {
    parse_ports(e.ports).unwrap_or_else(|err| panic!("{}: {err}", e.name))
}

fn public_cell<'a>(c: &'a mut Columns, cell: &Cell) -> &'a mut u64 {
    &mut c
        .public_mut(&cell.table, &cell.column)
        .expect("the port cell is a public column")[cell.row]
}

/// The low-half cell of the output port `name`, or of the first output port.
fn output_low(p: &Ports, name: Option<&str>) -> Cell {
    let port = match name {
        Some(n) => p.output(n).expect("the port exists"),
        None => &p.outputs[0],
    };
    port.cells[0].clone()
}

#[test]
fn honest_runs_are_accepted() {
    for e in examples() {
        let c = columns(&e);
        assert!(run(&e, &c, &c.public).is_ok(), "{}", e.name);
    }
}

/// The port map covers exactly the nonzero public cells, and every port cell holds a 32-bit half.
#[test]
fn the_port_map_matches_the_public_columns() {
    for e in examples() {
        let mut c = columns(&e);
        let p = ports(&e);
        assert_eq!(
            (p.inputs.len(), p.outputs.len()),
            (c.ports, c.ports),
            "{}",
            e.name
        );
        for port in p.inputs.iter().chain(&p.outputs) {
            assert_eq!(port.cells.len(), 2, "{}: {}", e.name, port.name);
            for cell in &port.cells {
                let v = public_cell(&mut c, cell);
                assert!(*v < 1 << 32, "{}: {}", e.name, port.name);
                *v = 0;
            }
        }
        for col in &c.public {
            assert!(
                col.values.iter().all(|v| *v == 0),
                "{}: a public cell outside the port map",
                e.name
            );
        }
    }
}

/// The verifier is given a different output word, or `ok = 0`, than the one the prover ran: the
/// low half of the first output port, or of `ok`, is flipped.
#[test]
fn a_tampered_public_output_is_rejected() {
    for e in examples() {
        let c = columns(&e);
        let p = ports(&e);
        for cell in [output_low(&p, None), output_low(&p, Some("ok"))] {
            let mut claimed = c.clone();
            *public_cell(&mut claimed, &cell) ^= 1;
            assert!(run(&e, &c, &claimed.public).is_err(), "{} {cell:?}", e.name);
        }
    }
}

/// The prover itself adopts the false output: the public cell alone, and the public cell together
/// with every committed cell of its row in table `w` that held the output's low 16-bit limb (the
/// limb column `o0` and the operand copies of it). Flipping bit 0 of the low 32-bit half flips bit
/// 0 of that limb.
#[test]
fn a_prover_cannot_claim_a_different_output() {
    for e in examples() {
        let c = columns(&e);
        let p = ports(&e);
        for cell in [output_low(&p, None), output_low(&p, Some("ok"))] {
            let mut public_only = c.clone();
            let old = *public_cell(&mut public_only, &cell);
            *public_cell(&mut public_only, &cell) ^= 1;
            assert!(
                run(&e, &public_only, &public_only.public).is_err(),
                "{}: public only {cell:?}",
                e.name
            );
            let mut with_wires = public_only.clone();
            let limb = old & 0xffff;
            let mut changed = 0;
            for col in with_wires
                .committed
                .iter_mut()
                .filter(|col| col.table == cell.table)
            {
                if col.values[cell.row] == limb {
                    col.values[cell.row] ^= 1;
                    changed += 1;
                }
            }
            assert!(
                changed > 0,
                "{}: no committed cell holds the output's low limb {cell:?}",
                e.name
            );
            assert!(
                run(&e, &with_wires, &with_wires.public).is_err(),
                "{}: public and wires {cell:?}",
                e.name
            );
        }
    }
}

/// The verifier is given the low half of the first output port raised by `P`. Reduced mod `P` it
/// is the honest field element, so the honest proof would verify a statement whose output half is
/// not the program's (and not a 32-bit word); the value is refused before verifying.
#[test]
fn a_public_output_raised_by_p_is_refused() {
    for e in examples() {
        let c = columns(&e);
        let cell = output_low(&ports(&e), None);
        let mut claimed = c.clone();
        let honest = *public_cell(&mut claimed, &cell);
        *public_cell(&mut claimed, &cell) = honest + P;
        let desc = load(e.cbor, &parse_pin(e.pin).expect("pin file")).expect("descriptor");
        assert_eq!(
            public_inputs(&desc, &claimed.public).err(),
            Some(ColumnsError::NonCanonical {
                table: cell.table.clone(),
                column: cell.column.clone(),
                row: cell.row,
                value: honest + P,
            }),
            "{}",
            e.name
        );
    }
}

/// A committed value of table `w` raised by `P` in the prover's file is refused too, so a `.wit`
/// file names each field element once.
#[test]
fn a_committed_value_raised_by_p_is_refused() {
    for e in examples() {
        let mut c = columns(&e);
        let row = c.ports + (c.gates - 2 * c.ports) / 2;
        let cell = &mut c.committed_mut("w", "o0").expect("table w has column o0")[row];
        let value = *cell + P;
        *cell = value;
        let desc = load(e.cbor, &parse_pin(e.pin).expect("pin file")).expect("descriptor");
        assert_eq!(
            witness(&desc, &c).err(),
            Some(ColumnsError::NonCanonical {
                table: "w".into(),
                column: "o0".into(),
                row,
                value,
            }),
            "{}",
            e.name
        );
    }
}

/// A sparse entry raised by `P` is refused like a dense one.
#[test]
fn a_sparse_value_raised_by_p_is_refused() {
    let mut checked = 0;
    for e in examples() {
        let mut c = columns(&e);
        let Some(col) = c.sparse.iter_mut().find(|s| !s.entries.is_empty()) else {
            continue;
        };
        let (row, v) = col.entries[0];
        col.entries[0].1 = v + P;
        let (table, column) = (col.table.clone(), col.column.clone());
        let desc = load(e.cbor, &parse_pin(e.pin).expect("pin file")).expect("descriptor");
        assert_eq!(
            witness(&desc, &c).err(),
            Some(ColumnsError::NonCanonical { table, column, row, value: v + P }),
            "{}",
            e.name
        );
        checked += 1;
    }
    assert!(checked > 0, "no example has a sparse entry");
}

/// One committed value of the gate in the middle of table `w` is changed and the statement is
/// left alone.
#[test]
fn a_tampered_witness_is_rejected() {
    for e in examples() {
        let c = columns(&e);
        let row = c.ports + (c.gates - 2 * c.ports) / 2;
        let mut tampered = c.clone();
        tampered
            .committed_mut("w", "o0")
            .expect("table w has column o0")[row] ^= 1;
        assert!(
            run(&e, &tampered, &c.public).is_err(),
            "{}: w.o0 row {row}",
            e.name
        );
    }
}

#[test]
fn a_changed_descriptor_does_not_load_under_the_pin() {
    for e in examples() {
        let pin = parse_pin(e.pin).unwrap();
        let mut bytes = e.cbor.to_vec();
        *bytes.last_mut().unwrap() ^= 1;
        assert_eq!(
            load(&bytes, &pin).unwrap_err(),
            DescriptorError::PinMismatch,
            "{}",
            e.name
        );
    }
}

/// The file is honest except for one more line: a fixed column of `r`, written dense with the
/// values the loader would rebuild, or sparse. The parser refuses it.
#[test]
fn a_file_that_supplies_a_fixed_column_is_refused() {
    for e in examples() {
        for column in ["b3", "an", "b0", "b15"] {
            let dense = (0..RANGE_ROWS)
                .map(|j| fixed_value(column, j).unwrap().to_string())
                .collect::<Vec<_>>()
                .join(" ");
            for line in [
                format!("committed {RANGE_TABLE} {column} {dense}"),
                format!("committed {RANGE_TABLE} {column} sparse 1:1"),
                format!("committed {RANGE_TABLE} {column} sparse"),
            ] {
                let text = format!("{}{line}\n", e.wit);
                let err = parse_columns(&text).expect_err(&format!("{}: {column}", e.name));
                assert!(err.contains("fixed"), "{}: {column}: {err}", e.name);
            }
        }
    }
}

/// The columns of each file and the rebuilt fixed columns are exactly the descriptor's columns:
/// the public columns, the committed columns of `w` dense, the committed columns of `r` other than
/// the fixed ones sparse, and no line for a fixed column.
#[test]
fn the_files_leave_out_exactly_the_fixed_columns() {
    use std::collections::BTreeSet;
    for e in examples() {
        let c = columns(&e);
        let pin = parse_pin(e.pin).unwrap();
        let desc = load(e.cbor, &pin).unwrap();
        let of_kind = |kind: ColumnKind, table: &str| -> BTreeSet<String> {
            desc.table(table)
                .expect("the table exists")
                .1
                .columns()
                .iter()
                .filter(|col| col.kind() == kind)
                .map(|col| col.name().to_string())
                .collect()
        };
        let names =
            |cols: &mut dyn Iterator<Item = (&String, &String)>, table: &str| -> BTreeSet<String> {
                cols.filter(|(t, _)| *t == table)
                    .map(|(_, n)| n.clone())
                    .collect()
            };
        let public = names(&mut c.public.iter().map(|x| (&x.table, &x.column)), "w");
        let dense = names(&mut c.committed.iter().map(|x| (&x.table, &x.column)), "w");
        let sparse = names(
            &mut c.sparse.iter().map(|x| (&x.table, &x.column)),
            RANGE_TABLE,
        );
        assert_eq!(public.len(), c.public.len(), "{}", e.name);
        assert_eq!(dense.len(), c.committed.len(), "{}", e.name);
        assert_eq!(sparse.len(), c.sparse.len(), "{}", e.name);
        assert_eq!(public, of_kind(ColumnKind::Public, "w"), "{}", e.name);
        assert_eq!(dense, of_kind(ColumnKind::Committed, "w"), "{}", e.name);
        let fixed: BTreeSet<String> = FIXED_COLUMNS.iter().map(|s| s.to_string()).collect();
        assert!(sparse.is_disjoint(&fixed), "{}", e.name);
        assert_eq!(
            sparse.union(&fixed).cloned().collect::<BTreeSet<_>>(),
            of_kind(ColumnKind::Committed, RANGE_TABLE),
            "{}",
            e.name
        );
    }
}

/// The witness holds bit `k` of the row in `b_k` and the `and` of the row's two bytes in `an`, on
/// every row of `r`.
#[test]
fn the_fixed_columns_are_the_bits_of_the_row() {
    for column in ["b16", "b01", "a0", "mo0", "v", ""] {
        assert_eq!(fixed_value(column, 5), None, "{column}");
    }
    let e = &examples()[0];
    let pin = parse_pin(e.pin).unwrap();
    let desc = load(e.cbor, &pin).unwrap();
    let w = witness(&desc, &columns(e)).unwrap();
    for k in 0..16 {
        let col = w.get(RANGE_TABLE, &format!("b{k}")).expect("rebuilt");
        assert_eq!(col.len(), RANGE_ROWS);
        for (j, v) in col.iter().enumerate() {
            assert_eq!(*v, Fp::new((j as u64 >> k) & 1), "b{k} row {j}");
        }
    }
    let an = w.get(RANGE_TABLE, "an").expect("rebuilt");
    for (j, v) in an.iter().enumerate() {
        assert_eq!(
            *v,
            Fp::new((j as u64 & 0xff) & (j as u64 >> 8)),
            "an row {j}"
        );
    }
}

/// A file without a line for a column the descriptor commits is refused, and so are a short line,
/// a line for a preprocessed column, and a header whose counts overflow or whose row count is not
/// the gate table's.
#[test]
fn incomplete_files_and_bad_headers_are_refused() {
    let e = &examples()[0];
    let pin = parse_pin(e.pin).unwrap();
    let desc = load(e.cbor, &pin).unwrap();
    let mut c = columns(e);
    c.sparse.retain(|col| col.column != "mo0");
    assert!(matches!(
        witness(&desc, &c),
        Err(ColumnsError::Witness(WitnessError::Missing { table, column }))
            if table == RANGE_TABLE && column == "mo0"
    ));
    let mut c = columns(e);
    c.committed.retain(|col| col.column != "o0");
    assert!(matches!(
        witness(&desc, &c),
        Err(ColumnsError::Witness(WitnessError::Missing { column, .. })) if column == "o0"
    ));
    assert!(parse_columns("rows 0 gates 0 ports 9223372036854775808\n").is_err());
    let mut c = columns(e);
    c.committed[0].values.pop();
    assert!(matches!(
        witness(&desc, &c),
        Err(ColumnsError::Witness(WitnessError::WrongLength { .. }))
    ));
    for (table, column) in [(RANGE_TABLE, "v"), ("w", "idx")] {
        let mut c = columns(e);
        let rows = desc.table(table).unwrap().1.rows();
        c.committed.push(Column {
            table: table.into(),
            column: column.into(),
            values: (0..rows as u64).collect(),
        });
        assert!(
            matches!(
                witness(&desc, &c),
                Err(ColumnsError::Witness(WitnessError::NotAssignable { .. }))
            ),
            "{table}.{column}"
        );
    }
    let mut c = columns(e);
    c.rows *= 2;
    assert!(matches!(
        witness(&desc, &c),
        Err(ColumnsError::HeaderRows { .. })
    ));
}

/// Sparse lines that are not in the canonical form are refused: a `0` entry, a repeated or
/// decreasing row, a malformed entry, a column named twice; a row past the end of the table is
/// refused when the witness is built.
#[test]
fn malformed_sparse_lines_are_refused() {
    let e = &examples()[0];
    let without_mo0: String = e
        .wit
        .lines()
        .filter(|l| !l.starts_with("committed r mo0 "))
        .map(|l| format!("{l}\n"))
        .collect();
    assert!(parse_columns(&without_mo0).is_ok());
    for (line, why) in [
        ("committed r mo0 sparse 3:0", "is 0"),
        ("committed r mo0 sparse 3:1 3:2", "strictly increasing"),
        ("committed r mo0 sparse 4:1 3:2", "strictly increasing"),
        ("committed r mo0 sparse 3", "<row>:<value>"),
        ("committed r mo0 sparse 3:x", "invalid digit"),
        (
            "committed r mo0 sparse 1:1\ncommitted r mo0 sparse 2:1",
            "two lines",
        ),
    ] {
        let text = format!("{without_mo0}{line}\n");
        let err = parse_columns(&text).expect_err(line);
        assert!(err.contains(why), "{line}: {err}");
    }
    let text = format!("{}committed r mo0 sparse 1:1\n", e.wit);
    assert!(parse_columns(&text).unwrap_err().contains("two lines"));
    let mut c = columns(e);
    let mo0 = c
        .sparse
        .iter_mut()
        .find(|col| col.column == "mo0")
        .expect("r.mo0");
    mo0.entries.push((RANGE_ROWS, 1));
    let pin = parse_pin(e.pin).unwrap();
    let desc = load(e.cbor, &pin).unwrap();
    assert!(matches!(
        witness(&desc, &c),
        Err(ColumnsError::SparseRow { row, .. }) if row == RANGE_ROWS
    ));
}

/// One sparse multiplicity of `r` is changed: the count of row `0` of the range column `mo0`.
#[test]
fn a_tampered_multiplicity_is_rejected() {
    for e in examples() {
        let c = columns(&e);
        let mut tampered = c.clone();
        let mo0 = tampered
            .sparse
            .iter_mut()
            .find(|col| col.column == "mo0")
            .expect("r.mo0");
        assert_eq!(mo0.entries[0].0, 0, "{}", e.name);
        mo0.entries[0].1 += 1;
        assert!(
            run(&e, &tampered, &c.public).is_err(),
            "{}: r.mo0 row 0",
            e.name
        );
    }
}
