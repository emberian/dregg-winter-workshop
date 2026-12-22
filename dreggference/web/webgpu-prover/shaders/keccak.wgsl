// Keccak-p[1600] on lanes of two 32-bit words, low word first. The state is held in 25 named variables: every lane index
// is static, so no lane goes through indexed memory.

const KECCAK_RC = array<vec2<u32>, 24>(
    vec2(0x00000001u, 0x00000000u), vec2(0x00008082u, 0x00000000u), vec2(0x0000808au, 0x80000000u), vec2(0x80008000u, 0x80000000u),
    vec2(0x0000808bu, 0x00000000u), vec2(0x80000001u, 0x00000000u), vec2(0x80008081u, 0x80000000u), vec2(0x00008009u, 0x80000000u),
    vec2(0x0000008au, 0x00000000u), vec2(0x00000088u, 0x00000000u), vec2(0x80008009u, 0x00000000u), vec2(0x8000000au, 0x00000000u),
    vec2(0x8000808bu, 0x00000000u), vec2(0x0000008bu, 0x80000000u), vec2(0x00008089u, 0x80000000u), vec2(0x00008003u, 0x80000000u),
    vec2(0x00008002u, 0x80000000u), vec2(0x00000080u, 0x80000000u), vec2(0x0000800au, 0x00000000u), vec2(0x8000000au, 0x80000000u),
    vec2(0x80008081u, 0x80000000u), vec2(0x00008080u, 0x80000000u), vec2(0x80000001u, 0x00000000u), vec2(0x80008008u, 0x80000000u),
);

alias State = array<vec2<u32>, 25>;

// The last `rounds` rounds of Keccak-f[1600]: 12 for TurboSHAKE, 24 for Keccak-256.
fn keccak_p(st: ptr<function, State>, rounds: u32) {
    var a0 = (*st)[0];
    var a1 = (*st)[1];
    var a2 = (*st)[2];
    var a3 = (*st)[3];
    var a4 = (*st)[4];
    var a5 = (*st)[5];
    var a6 = (*st)[6];
    var a7 = (*st)[7];
    var a8 = (*st)[8];
    var a9 = (*st)[9];
    var a10 = (*st)[10];
    var a11 = (*st)[11];
    var a12 = (*st)[12];
    var a13 = (*st)[13];
    var a14 = (*st)[14];
    var a15 = (*st)[15];
    var a16 = (*st)[16];
    var a17 = (*st)[17];
    var a18 = (*st)[18];
    var a19 = (*st)[19];
    var a20 = (*st)[20];
    var a21 = (*st)[21];
    var a22 = (*st)[22];
    var a23 = (*st)[23];
    var a24 = (*st)[24];
    for (var r = 24u - rounds; r < 24u; r++) {
        let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
        let d0 = c4 ^ ((c1 << vec2(1u)) | (c1.yx >> vec2(31u)));
        let d1 = c0 ^ ((c2 << vec2(1u)) | (c2.yx >> vec2(31u)));
        let d2 = c1 ^ ((c3 << vec2(1u)) | (c3.yx >> vec2(31u)));
        let d3 = c2 ^ ((c4 << vec2(1u)) | (c4.yx >> vec2(31u)));
        let d4 = c3 ^ ((c0 << vec2(1u)) | (c0.yx >> vec2(31u)));
        let t0_0 = a0 ^ d0;
        let t0_1 = a5 ^ d0;
        let t0_2 = a10 ^ d0;
        let t0_3 = a15 ^ d0;
        let t0_4 = a20 ^ d0;
        let t1_0 = a1 ^ d1;
        let t1_1 = a6 ^ d1;
        let t1_2 = a11 ^ d1;
        let t1_3 = a16 ^ d1;
        let t1_4 = a21 ^ d1;
        let t2_0 = a2 ^ d2;
        let t2_1 = a7 ^ d2;
        let t2_2 = a12 ^ d2;
        let t2_3 = a17 ^ d2;
        let t2_4 = a22 ^ d2;
        let t3_0 = a3 ^ d3;
        let t3_1 = a8 ^ d3;
        let t3_2 = a13 ^ d3;
        let t3_3 = a18 ^ d3;
        let t3_4 = a23 ^ d3;
        let t4_0 = a4 ^ d4;
        let t4_1 = a9 ^ d4;
        let t4_2 = a14 ^ d4;
        let t4_3 = a19 ^ d4;
        let t4_4 = a24 ^ d4;
        let b0 = t0_0;
        let b16 = (t0_1.yx << vec2(4u)) | (t0_1.yx.yx >> vec2(28u));
        let b7 = (t0_2 << vec2(3u)) | (t0_2.yx >> vec2(29u));
        let b23 = (t0_3.yx << vec2(9u)) | (t0_3.yx.yx >> vec2(23u));
        let b14 = (t0_4 << vec2(18u)) | (t0_4.yx >> vec2(14u));
        let b10 = (t1_0 << vec2(1u)) | (t1_0.yx >> vec2(31u));
        let b1 = (t1_1.yx << vec2(12u)) | (t1_1.yx.yx >> vec2(20u));
        let b17 = (t1_2 << vec2(10u)) | (t1_2.yx >> vec2(22u));
        let b8 = (t1_3.yx << vec2(13u)) | (t1_3.yx.yx >> vec2(19u));
        let b24 = (t1_4 << vec2(2u)) | (t1_4.yx >> vec2(30u));
        let b20 = (t2_0.yx << vec2(30u)) | (t2_0.yx.yx >> vec2(2u));
        let b11 = (t2_1 << vec2(6u)) | (t2_1.yx >> vec2(26u));
        let b2 = (t2_2.yx << vec2(11u)) | (t2_2.yx.yx >> vec2(21u));
        let b18 = (t2_3 << vec2(15u)) | (t2_3.yx >> vec2(17u));
        let b9 = (t2_4.yx << vec2(29u)) | (t2_4.yx.yx >> vec2(3u));
        let b5 = (t3_0 << vec2(28u)) | (t3_0.yx >> vec2(4u));
        let b21 = (t3_1.yx << vec2(23u)) | (t3_1.yx.yx >> vec2(9u));
        let b12 = (t3_2 << vec2(25u)) | (t3_2.yx >> vec2(7u));
        let b3 = (t3_3 << vec2(21u)) | (t3_3.yx >> vec2(11u));
        let b19 = (t3_4.yx << vec2(24u)) | (t3_4.yx.yx >> vec2(8u));
        let b15 = (t4_0 << vec2(27u)) | (t4_0.yx >> vec2(5u));
        let b6 = (t4_1 << vec2(20u)) | (t4_1.yx >> vec2(12u));
        let b22 = (t4_2.yx << vec2(7u)) | (t4_2.yx.yx >> vec2(25u));
        let b13 = (t4_3 << vec2(8u)) | (t4_3.yx >> vec2(24u));
        let b4 = (t4_4 << vec2(14u)) | (t4_4.yx >> vec2(18u));
        a0 = b0 ^ (~b1 & b2) ^ KECCAK_RC[r];
        a1 = b1 ^ (~b2 & b3);
        a2 = b2 ^ (~b3 & b4);
        a3 = b3 ^ (~b4 & b0);
        a4 = b4 ^ (~b0 & b1);
        a5 = b5 ^ (~b6 & b7);
        a6 = b6 ^ (~b7 & b8);
        a7 = b7 ^ (~b8 & b9);
        a8 = b8 ^ (~b9 & b5);
        a9 = b9 ^ (~b5 & b6);
        a10 = b10 ^ (~b11 & b12);
        a11 = b11 ^ (~b12 & b13);
        a12 = b12 ^ (~b13 & b14);
        a13 = b13 ^ (~b14 & b10);
        a14 = b14 ^ (~b10 & b11);
        a15 = b15 ^ (~b16 & b17);
        a16 = b16 ^ (~b17 & b18);
        a17 = b17 ^ (~b18 & b19);
        a18 = b18 ^ (~b19 & b15);
        a19 = b19 ^ (~b15 & b16);
        a20 = b20 ^ (~b21 & b22);
        a21 = b21 ^ (~b22 & b23);
        a22 = b22 ^ (~b23 & b24);
        a23 = b23 ^ (~b24 & b20);
        a24 = b24 ^ (~b20 & b21);
    }
    (*st)[0] = a0;
    (*st)[1] = a1;
    (*st)[2] = a2;
    (*st)[3] = a3;
    (*st)[4] = a4;
    (*st)[5] = a5;
    (*st)[6] = a6;
    (*st)[7] = a7;
    (*st)[8] = a8;
    (*st)[9] = a9;
    (*st)[10] = a10;
    (*st)[11] = a11;
    (*st)[12] = a12;
    (*st)[13] = a13;
    (*st)[14] = a14;
    (*st)[15] = a15;
    (*st)[16] = a16;
    (*st)[17] = a17;
    (*st)[18] = a18;
    (*st)[19] = a19;
    (*st)[20] = a20;
    (*st)[21] = a21;
    (*st)[22] = a22;
    (*st)[23] = a23;
    (*st)[24] = a24;
}
