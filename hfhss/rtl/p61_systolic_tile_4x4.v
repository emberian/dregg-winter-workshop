// SPDX-License-Identifier: Apache-2.0 OR MIT
// 4x4 Planar Nearest-Neighbor Systolic Tile over Riesel-61 (p61 = 2^61 - 2^54 + 1).
//
// Architectural invariants enforced by construction:
//   - Zero global data broadcast buses: every PE connects strictly to its North/South
//     and West/East neighbor (data net fanout == 1 everywhere inside the array).
//   - Perimeter I/O scales linearly with side M = 4 (tile-boundary I/O exponent = 0.50),
//     while compute scales quadratically as M^2 = 16 PEs (16 * 12 = 192 DSP48E2s on xcup).
//   - Scheduling contract: each PE has a 3-stage internal MAC pipeline (`DSP -> wire_reducer -> 68b acc`),
//     so in West->East systolic chaining mode (`chain_mode = 1`), North column `c` inputs must be
//     delayed by `3 * c` clock cycles relative to column `0`.

`default_nettype none

module p61_systolic_tile_4x4 (
    input  wire         clk,
    input  wire         rst_n,

    // North border inputs (4 columns)
    input  wire [243:0] a_north_in,
    input  wire [243:0] b_north_in,
    input  wire [3:0]   b_load_north_in,
    input  wire [3:0]   valid_north_in,
    input  wire [3:0]   acc_clear_north_in,
    input  wire [3:0]   chain_mode_north_in,

    // South border outputs (4 columns)
    output wire [243:0] a_south_out,
    output wire [243:0] b_south_out,
    output wire [3:0]   b_load_south_out,
    output wire [3:0]   valid_south_out,
    output wire [3:0]   acc_clear_south_out,
    output wire [3:0]   chain_mode_south_out,

    // West border 68-bit lazy partial-sum inputs (4 rows)
    input  wire [271:0] psum_west_in,

    // East border 68-bit lazy partial-sum & canonical [0, p61) outputs (4 rows)
    output wire [271:0] psum_east_out,
    output wire [243:0] canon_east_out
);
    // Vertical N->S interconnect mesh: 5 horizontal cuts (0 = North border, 4 = South border)
    wire [60:0] a_v     [0:4][0:3];
    wire [60:0] b_v     [0:4][0:3];
    wire        bload_v [0:4][0:3];
    wire        val_v   [0:4][0:3];
    wire        clr_v   [0:4][0:3];
    wire        chn_v   [0:4][0:3];

    // Horizontal W->E interconnect mesh: 5 vertical cuts (0 = West border, 4 = East border)
    wire [67:0] psum_h  [0:3][0:4];
    wire [60:0] canon_pe[0:3][0:3];

    genvar r, c;
    generate
        for (c = 0; c < 4; c = c + 1) begin : gen_col_io
            assign a_v[0][c]     = a_north_in[c*61 +: 61];
            assign b_v[0][c]     = b_north_in[c*61 +: 61];
            assign bload_v[0][c] = b_load_north_in[c];
            assign val_v[0][c]   = valid_north_in[c];
            assign clr_v[0][c]   = acc_clear_north_in[c];
            assign chn_v[0][c]   = chain_mode_north_in[c];

            assign a_south_out[c*61 +: 61] = a_v[4][c];
            assign b_south_out[c*61 +: 61] = b_v[4][c];
            assign b_load_south_out[c]     = bload_v[4][c];
            assign valid_south_out[c]      = val_v[4][c];
            assign acc_clear_south_out[c]  = clr_v[4][c];
            assign chain_mode_south_out[c] = chn_v[4][c];
        end

        for (r = 0; r < 4; r = r + 1) begin : gen_row_io
            assign psum_h[r][0]               = psum_west_in[r*68 +: 68];
            assign psum_east_out[r*68 +: 68]  = psum_h[r][4];
            assign canon_east_out[r*61 +: 61] = canon_pe[r][3];
            wire _unused_row_canon = &{1'b0, canon_pe[r][0], canon_pe[r][1], canon_pe[r][2]};
        end

        for (r = 0; r < 4; r = r + 1) begin : gen_rows
            for (c = 0; c < 4; c = c + 1) begin : gen_cols
                p61_systolic_pe u_pe (
                    .clk             (clk),
                    .rst_n           (rst_n),
                    .a_n_in          (a_v[r][c]),
                    .b_n_in          (b_v[r][c]),
                    .b_load_n_in     (bload_v[r][c]),
                    .valid_n_in      (val_v[r][c]),
                    .acc_clear_n_in  (clr_v[r][c]),
                    .chain_mode_n_in (chn_v[r][c]),
                    .a_s_out         (a_v[r+1][c]),
                    .b_s_out         (b_v[r+1][c]),
                    .b_load_s_out    (bload_v[r+1][c]),
                    .valid_s_out     (val_v[r+1][c]),
                    .acc_clear_s_out (clr_v[r+1][c]),
                    .chain_mode_s_out(chn_v[r+1][c]),
                    .psum_w_in       (psum_h[r][c]),
                    .psum_e_out      (psum_h[r][c+1]),
                    .canon_acc_out   (canon_pe[r][c])
                );
            end
        end
    endgenerate
endmodule

`default_nettype wire
