# Direct row scalar from browser exports

[The replay](row-direct-check.py) checks the [reverse contraction](row-h.md)
independently in the native binary polynomial basis. Run it on directories
containing the browser exports, with Python 3.10+ and Foundry cast.

```sh
python3 -B docs/notes/row-direct-check.py /tmp/dww-row-{transfer,withdraw,standard}
```

It hashes the complete exported row-binding frame for η and α, checks the
continuation and reconstructs the five row challenges. It evaluates T(eₖ)
by its definition, with no overflow-correction recurrence. It contracts
the complete bank literally over all 2,890 addressed terms, including
the six slot splits. The resulting scalar matched both the sumcheck
recurrence and the dot product against the exported dense h in all three
cases. This starts from exported earlier claims and a frame. It does not
verify how they were produced, the opening or any settlement.

## Transpose with a small scratch table

For a block of k consecutive bits of each permuted C[j], scatter its Y[j]
into the XOR bucket indexed by those k bits. Each upper half sums to the
answer for the current highest bit. XOR that half into the lower half,
omitting index zero, and repeat. At every level nonzero buckets now
aggregate exactly the columns with the corresponding remaining low bits.
Bucket zero cannot contribute to another output.

Count a scatter as one full extension XOR even on first touch. At size
2s, reduction costs s−1 XORs to sum the upper half and s−1 to update
the remaining nonzero lower buckets. A k-bit block therefore costs
456 + 2(2ᵏ−1−k) extension XORs. Dynamic programming over contiguous
partitions of 320 bits gives the following results for this algorithm.

| Maximum width | Block counts | Extension XORs | Packed scratch |
| --- | --- | ---: | ---: |
| 4 | 80 × 4 | 38,240 | 640 B |
| 5 | 64 × 5 | 32,512 | 1,280 B |
| 6 | 50 × 6 + 4 × 5 | 30,532 | 2,560 B |
| 7 or 8 | 51 × 6 + 2 × 7 | 30,462 | 5,120 B |

The three browser exports needed 72,752, 72,798 and 73,346 selected
extension XORs with direct bit scanning. Every block schedule reproduced
all 320 sums exactly on both Everyday80 exports and the Standard128 export.
A six-bit maximum is attractive given that doubling the table buys only
70 fewer XORs. Scratch excludes inputs and outputs. The score omits
bucket initialization, extraction, memory traffic and indexing. The
scatters are data-dependent on public coefficients. Lean RowFunctional
already runs reverse Horner on the bank and applies T to each active
column for the projection. Substituting this transpose for that projection
would trade 456 products for 320 plus packing work. Measure that route
on the target machine before choosing it.
