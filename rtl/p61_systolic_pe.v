// SPDX-License-Identifier: Apache-2.0 OR MIT
// Nearest-neighbor pipelined systolic Processing Element (PE) over Riesel-61
// (p61 = 2^61 - 2^54 + 1).
//
// Features:
//   1. Balanced 3x4 unsigned partial-product decomposition of 61x61-bit multiplication:
//        A (61b) = A0 (21b) + A1 (20b) << 21 + A2 (20b) << 41   (each <= 26b unsigned DSP A-port)
//        B (61b) = B0 (16b) + B1 (15b) << 16 + B2 (15b) << 31 + B3 (15b) << 46 (each <= 17b DSP B-port)
//      Synthesizes deterministically to EXACTLY 12 DSP48E2 slices on UltraScale+ (`xcup`).
//   2. Feedforward multiplier-free `p61_wire_reducer` reduces each 122-bit product to [0, p61).
//   3. 68-bit lazy guard-band accumulator (`psum_e_out[67:0]`) absorbs up to 128 MACs
//      (either stationary in-PE accumulation or West->East 68-bit systolic psum chaining)
//      with zero modular reduction on the 0..126 normal path, plus hardware guard-band
//      saturation protection (`ovf == 7'd127 -> 127*2^61 == p61 - 128 mod p61` pre-fold
//      and a live 7-bit MAC counter `mac_guard_cnt_q`) so stationary K > 128 or
//      mixed chain schedules never wrap modulo 2^68.
//   4. Strictly registered North->South and West->East ports (zero global broadcast fanout).

`default_nettype none

module p61_systolic_pe (
    input  wire        clk,
    input  wire        rst_n,

    // North -> South systolic stream (activation / operand A + stationary weight load)
    input  wire [60:0] a_n_in,
    input  wire [60:0] b_n_in,
    input  wire        b_load_n_in,
    input  wire        valid_n_in,
    input  wire        acc_clear_n_in,
    input  wire        chain_mode_n_in, // 0: accumulate into local 68b reg; 1: West->East systolic psum

    output reg  [60:0] a_s_out,
    output reg  [60:0] b_s_out,
    output reg         b_load_s_out,
    output reg         valid_s_out,
    output reg         acc_clear_s_out,
    output reg         chain_mode_s_out,

    // West -> East 68-bit lazy guard-band systolic partial-sum stream
    input  wire [67:0] psum_w_in,
    output reg  [67:0] psum_e_out,

    // Canonical [0, p61) folded readout of current 68-bit lazy accumulator
    output wire [60:0] canon_acc_out
);
    localparam [62:0] P61     = 63'h1fc0_0000_0000_0001;
    localparam [62:0] TWO_P61 = 63'h3f80_0000_0000_0002;

    // Stationary weight / twiddle / KSK register B (loaded daisy-chained North->South)
    reg [60:0] weight_b_q;

    always @(posedge clk) begin
        if (!rst_n) begin
            a_s_out          <= 61'd0;
            b_s_out          <= 61'd0;
            b_load_s_out     <= 1'b0;
            valid_s_out      <= 1'b0;
            acc_clear_s_out  <= 1'b0;
            chain_mode_s_out <= 1'b0;
            weight_b_q       <= 61'd0;
        end else begin
            a_s_out          <= a_n_in;
            b_s_out          <= b_n_in;
            b_load_s_out     <= b_load_n_in;
            valid_s_out      <= valid_n_in;
            acc_clear_s_out  <= acc_clear_n_in;
            chain_mode_s_out <= chain_mode_n_in;
            if (b_load_n_in) begin
                weight_b_q <= b_n_in;
            end
        end
    end

    // Stage 1: Balanced 3 x 4 unsigned partial products (21/20/20 x 16/15/15/15 -> 12 DSP48E2s)
    wire [20:0] a0 = a_n_in[20:0];
    wire [19:0] a1 = a_n_in[40:21];
    wire [19:0] a2 = a_n_in[60:41];

    wire [15:0] b0 = weight_b_q[15:0];
    wire [14:0] b1 = weight_b_q[30:16];
    wire [14:0] b2 = weight_b_q[45:31];
    wire [14:0] b3 = weight_b_q[60:46];

    (* use_dsp = "yes" *) wire [36:0] pp_00 = a0 * b0; // offset 0
    (* use_dsp = "yes" *) wire [35:0] pp_01 = a0 * b1; // offset 16
    (* use_dsp = "yes" *) wire [35:0] pp_02 = a0 * b2; // offset 31
    (* use_dsp = "yes" *) wire [35:0] pp_03 = a0 * b3; // offset 46

    (* use_dsp = "yes" *) wire [35:0] pp_10 = a1 * b0; // offset 21
    (* use_dsp = "yes" *) wire [34:0] pp_11 = a1 * b1; // offset 37
    (* use_dsp = "yes" *) wire [34:0] pp_12 = a1 * b2; // offset 52
    (* use_dsp = "yes" *) wire [34:0] pp_13 = a1 * b3; // offset 67

    (* use_dsp = "yes" *) wire [35:0] pp_20 = a2 * b0; // offset 41
    (* use_dsp = "yes" *) wire [34:0] pp_21 = a2 * b1; // offset 57
    (* use_dsp = "yes" *) wire [34:0] pp_22 = a2 * b2; // offset 72
    (* use_dsp = "yes" *) wire [34:0] pp_23 = a2 * b3; // offset 87

    reg [36:0] pp_00_q;
    reg [35:0] pp_01_q, pp_02_q, pp_03_q, pp_10_q, pp_20_q;
    reg [34:0] pp_11_q, pp_12_q, pp_13_q, pp_21_q, pp_22_q, pp_23_q;
    reg        v_s1_q, clr_s1_q, chain_s1_q;
    reg [67:0] psum_w_s1_q;

    always @(posedge clk) begin
        if (!rst_n) begin
            pp_00_q     <= 37'd0;
            pp_01_q     <= 36'd0; pp_02_q <= 36'd0; pp_03_q <= 36'd0;
            pp_10_q     <= 36'd0; pp_20_q <= 36'd0;
            pp_11_q     <= 35'd0; pp_12_q <= 35'd0; pp_13_q <= 35'd0;
            pp_21_q     <= 35'd0; pp_22_q <= 35'd0; pp_23_q <= 35'd0;
            v_s1_q      <= 1'b0;
            clr_s1_q    <= 1'b0;
            chain_s1_q  <= 1'b0;
            psum_w_s1_q <= 68'd0;
        end else begin
            pp_00_q     <= pp_00;
            pp_01_q     <= pp_01; pp_02_q <= pp_02; pp_03_q <= pp_03;
            pp_10_q     <= pp_10; pp_20_q <= pp_20;
            pp_11_q     <= pp_11; pp_12_q <= pp_12; pp_13_q <= pp_13;
            pp_21_q     <= pp_21; pp_22_q <= pp_22; pp_23_q <= pp_23;
            v_s1_q      <= valid_n_in;
            clr_s1_q    <= acc_clear_n_in;
            chain_s1_q  <= chain_mode_n_in;
            psum_w_s1_q <= psum_w_in;
        end
    end

    // Stage 2: Partial-product recombination -> 122-bit product -> zero-mul p61_wire_reducer
    wire [121:0] prod_122 =
          {85'd0, pp_00_q}
        + ({70'd0, pp_01_q, 16'd0})
        + ({55'd0, pp_02_q, 31'd0})
        + ({40'd0, pp_03_q, 46'd0})
        + ({65'd0, pp_10_q, 21'd0})
        + ({50'd0, pp_11_q, 37'd0})
        + ({35'd0, pp_12_q, 52'd0})
        + ({20'd0, pp_13_q, 67'd0})
        + ({45'd0, pp_20_q, 41'd0})
        + ({30'd0, pp_21_q, 57'd0})
        + ({15'd0, pp_22_q, 72'd0})
        + ({pp_23_q, 87'd0});

    wire [60:0] prod_mod_p61;
    p61_wire_reducer u_reducer (
        .x(prod_122),
        .y(prod_mod_p61)
    );

    reg [60:0] prod_red_s2_q;
    reg        v_s2_q, clr_s2_q, chain_s2_q;
    reg [67:0] psum_w_s2_q;

    always @(posedge clk) begin
        if (!rst_n) begin
            prod_red_s2_q <= 61'd0;
            v_s2_q        <= 1'b0;
            clr_s2_q      <= 1'b0;
            chain_s2_q    <= 1'b0;
            psum_w_s2_q   <= 68'd0;
        end else begin
            prod_red_s2_q <= prod_mod_p61;
            v_s2_q        <= v_s1_q;
            clr_s2_q      <= clr_s1_q;
            chain_s2_q    <= chain_s1_q;
            psum_w_s2_q   <= psum_w_s1_q;
        end
    end

    // Canonical 68-bit -> 61-bit guard-band fold: 2^61 == 2^54 - 1 (mod p61).
    // For acc_lo in [0, 2^61 - 1] and acc_ovf = psum_e_out[67:61] in [0, 127],
    // (acc_ovf << 54) <= 127 * 2^54 = P61 - 1, so acc_lo + (acc_ovf << 54) - acc_ovf
    // lies in [-127, 2*P61 + 2^54 - 130] (strictly < 3*P61), handled exactly by the 4-way select.
    wire [60:0] acc_lo  = psum_e_out[60:0];
    wire [6:0]  acc_ovf = psum_e_out[67:61];
    wire signed [62:0] folded_s =
        $signed({2'b00, acc_lo}) + $signed({2'b00, acc_ovf, 54'd0}) - $signed({56'd0, acc_ovf});

    wire [60:0] f_plus_p_61   = folded_s[60:0] + P61[60:0];
    wire [60:0] f_minus_p_61  = folded_s[60:0] - P61[60:0];
    wire [60:0] f_minus_2p_61 = folded_s[60:0] - TWO_P61[60:0];

    assign canon_acc_out = folded_s[62] ? f_plus_p_61
                         : ((folded_s >= $signed(TWO_P61)) ? f_minus_2p_61
                         : ((folded_s >= $signed(P61))     ? f_minus_p_61 : folded_s[60:0]));

    // Stage 3: 68-bit lazy guard-band MAC with live 7-bit MAC counter (`mac_guard_cnt_q`)
    // AND hardware `ovf == 127` pre-fold (`127 * 2^61 == P61 - 128 mod P61`), enforcing the
    // 128-MAC guard band in hardware across both stationary K > 128 and mixed W->E chain schedules.
    localparam [67:0] OVF127_FOLD = {7'd0, P61[60:0] - 61'd128};

    reg  [6:0]  mac_guard_cnt_q;
    wire        cnt_fold  = !chain_s2_q && !clr_s2_q && (mac_guard_cnt_q == 7'd127);
    wire [67:0] base_acc  = chain_s2_q ? psum_w_s2_q : (clr_s2_q ? 68'd0 : psum_e_out);
    wire        guard_sat = &base_acc[67:61];
    wire [67:0] safe_base = cnt_fold  ? {7'd0, canon_acc_out}
                          : (guard_sat ? ({7'd0, base_acc[60:0]} + OVF127_FOLD) : base_acc);
    wire [67:0] next_acc  = v_s2_q ? (safe_base + {7'd0, prod_red_s2_q})
                                   : (clr_s2_q ? 68'd0 : psum_e_out);

    always @(posedge clk) begin
        if (!rst_n) begin
            psum_e_out      <= 68'd0;
            mac_guard_cnt_q <= 7'd0;
        end else begin
            psum_e_out <= next_acc;
            if (clr_s2_q || chain_s2_q) begin
                mac_guard_cnt_q <= v_s2_q ? 7'd1 : 7'd0;
            end else if (v_s2_q) begin
                mac_guard_cnt_q <= (cnt_fold || guard_sat) ? 7'd1 : (mac_guard_cnt_q + 7'd1);
            end
        end
    end
endmodule

`default_nettype wire
