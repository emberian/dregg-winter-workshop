// SPDX-License-Identifier: Apache-2.0 OR MIT
// Zero-multiplier 122-bit constant-time wire-concatenation reducer modulo
// Riesel-61 prime p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1 (0x1fc0_0000_0000_0001).
//
// Mathematical identity (exact for ALL 2^122 inputs x in [0, 2^122 - 1]):
//   2^(61 + 7*j) == 2^54 - sum_{m=0..j} 2^(7*m)  (mod p61),  for j = 0..8,
//   127 * 2^54   == -1                           (mod p61).
//
// Splitting x_hi = x[121:61] into nine 7-bit slices u0..u8 (u8 is 5 bits, <= 31),
// each suffix sum s_m = sum_{j=m..8} u_j satisfies 0 <= s_m <= 1047 < 2^11 (11 bits).
// Because even indices {0, 2, 4, 6, 8} sit at 14-bit offsets {0, 14, 28, 42, 56}
// and odd indices {1, 3, 5, 7} sit at 14-bit offsets {7, 21, 35, 49}, D_even and D_odd
// are ZERO-GATE pure wire concatenations!
//
// Top suffix sum s_0 = 127 * q127 + r127 (0 <= q127 <= 8, 0 <= r127 <= 126) folds via
// s_0 * 2^54 == (r127 << 54) - q127 (mod p61).
// Over the entire [0, 2^122 - 1] domain, raw_z lies strictly in (-2*p61, 2*p61),
// so a single constant-time 4-way canonical select produces x mod p61 in [0, p61)
// using ZERO multipliers ($mul = 0, DSP48E2 = 0).

`default_nettype none

module p61_wire_reducer (
    input  wire [121:0] x,
    output wire [60:0]  y
);
    localparam [64:0] P61    = 65'h0_1fc0_0000_0000_0001;
    localparam [64:0] TWO_P61 = 65'h0_3f80_0000_0000_0002;

    wire [60:0] x_lo = x[60:0];
    wire [60:0] x_hi = x[121:61];

    // Nine 7-bit upper slices (u8 has 5 active bits: 0..31)
    wire [6:0] u0 = x_hi[6:0];
    wire [6:0] u1 = x_hi[13:7];
    wire [6:0] u2 = x_hi[20:14];
    wire [6:0] u3 = x_hi[27:21];
    wire [6:0] u4 = x_hi[34:28];
    wire [6:0] u5 = x_hi[41:35];
    wire [6:0] u6 = x_hi[48:42];
    wire [6:0] u7 = x_hi[55:49];
    wire [6:0] u8 = {2'b00, x_hi[60:56]};

    // Suffix sums s8..s0 (each <= 1047 < 2^11, 11 bits exact)
    wire [10:0] s8 = {4'd0, u8};
    wire [10:0] s7 = s8 + {4'd0, u7};
    wire [10:0] s6 = s7 + {4'd0, u6};
    wire [10:0] s5 = s6 + {4'd0, u5};
    wire [10:0] s4 = s5 + {4'd0, u4};
    wire [10:0] s3 = s4 + {4'd0, u3};
    wire [10:0] s2 = s3 + {4'd0, u2};
    wire [10:0] s1 = s2 + {4'd0, u1};
    wire [10:0] s0 = s1 + {4'd0, u0};

    // Zero-gate wire concatenations across 14-bit non-overlapping slots!
    // d_even: s8[4:0] @ [60:56], 3'b0 @ [55:53], s6 @ [52:42], 3'b0 @ [41:39],
    //         s4 @ [38:28], 3'b0 @ [27:25], s2 @ [24:14], 3'b0 @ [13:11], s0 @ [10:0]
    wire [60:0] d_even = {
        s8[4:0],
        3'b000, s6,
        3'b000, s4,
        3'b000, s2,
        3'b000, s0
    };

    // d_odd: 4'b0 @ [60:57], s7[7:0] @ [56:49], 3'b0 @ [48:46], s5 @ [45:35],
    //        3'b0 @ [34:32], s3 @ [31:21], 3'b0 @ [20:18], s1 @ [17:7], 7'b0 @ [6:0]
    // (Note s7 = u8 + u7 <= 31 + 127 = 158 < 256, so s7[10:8] == 3'b000 identically!)
    wire [60:0] d_odd = {
        4'b0000, s7[7:0],
        3'b000,  s5,
        3'b000,  s3,
        3'b000,  s1,
        7'b0000000
    };

    // Constant-time division of s0 (0..1047) by Mersenne-7 (127 = 2^7 - 1):
    // s0 = 128*qa + ra = 127*qa + (ra + qa), where 0 <= ra + qa <= 135 < 2*127.
    wire [3:0] qa = s0[10:7];
    wire [6:0] ra = s0[6:0];
    wire [7:0] rq = {1'b0, ra} + {4'd0, qa};
    wire       carry127 = rq[7] | (&rq[6:0]); // rq >= 8'd127
    wire [3:0] q127 = qa + {3'd0, carry127};
    wire [6:0] r127 = carry127 ? (rq[6:0] - 7'd127) : rq[6:0];

    // Signed 65-bit sum: raw_z = x_lo + (r127 << 54) - q127 - d_even - d_odd
    // Strictly bounded inside (-2*P61, +2*P61) for ALL x in [0, 2^122 - 1].
    wire signed [64:0] term_lo   = {4'd0, x_lo};
    wire signed [64:0] term_top  = {4'd0, r127, 54'd0};
    wire signed [64:0] term_q    = {61'd0, q127};
    wire signed [64:0] term_even = {4'd0, d_even};
    wire signed [64:0] term_odd  = {4'd0, d_odd};

    wire signed [64:0] raw_z = (term_lo + term_top) - (term_q + term_even + term_odd);

    wire signed [64:0] z_plus_p = raw_z + $signed(P61);
    wire [60:0] z_plus_2p_61    = raw_z[60:0] + TWO_P61[60:0];
    wire [60:0] z_minus_p_61    = raw_z[60:0] - P61[60:0];
    wire        _unused_zp_hi   = &{1'b0, z_plus_p[63:61]};

    assign y = raw_z[64] ? (z_plus_p[64] ? z_plus_2p_61 : z_plus_p[60:0])
                         : ((raw_z >= $signed(P61)) ? z_minus_p_61 : raw_z[60:0]);
endmodule

`default_nettype wire
