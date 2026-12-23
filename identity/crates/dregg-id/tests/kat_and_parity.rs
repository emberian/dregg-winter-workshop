// SPDX-License-Identifier: AGPL-3.0-or-later
//! Official KATs (all 9 RFC 8032 §7.4 Ed448 vectors, RFC 7748 §5.2 & §6.2 X448 vectors,
//! NIST ACVP FIPS 203 ML-KEM-768 vectors) and 256-iteration bit-for-bit differential parity
//! against `ed448-goldilocks-plus`.

use dregg_id::decaf448::{CompressedDecaf448, Decaf448Point, Decaf448Scalar};
use dregg_id::ed448::Ed448SigningKey;
use dregg_id::mlkem768;
use dregg_id::x448::{X448Public, X448Secret};
use dregg_id::IdError;
use rand::{RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;
use sha3::digest::{Digest, ExtendableOutput, Update, XofReader};
use sha3::{Sha3_256, Shake256};

fn decode_hex_vec(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("valid hex"))
        .collect()
}

fn decode_hex<const N: usize>(s: &str) -> [u8; N] {
    let v = decode_hex_vec(s);
    v.try_into().expect("exact length")
}

// The Ed448 vectors of RFC 8032 §7.4: name, seed, public key, message, context, signature.
const RFC8032_ED448_VECTORS: &[(&str, &str, &str, &str, &str, &str)] = &[
    ("Blank", "6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b", "5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180", "", "", "533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4dbb61149f05a7363268c71d95808ff2e652600"),
    ("1 octet", "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e", "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480", "03", "", "26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f4352541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cbcee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0ff3348ab21aa4adafd1d234441cf807c03a00"),
    ("1 octet (with context)", "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e", "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480", "03", "666f6f", "d4f8f6131770dd46f40867d6fd5d5055de43541f8c5e35abbcd001b32a89f7d2151f7647f11d8ca2ae279fb842d607217fce6e042f6815ea000c85741de5c8da1144a6a1aba7f96de42505d7a7298524fda538fccbbb754f578c1cad10d54d0d5428407e85dcbc98a49155c13764e66c3c00"),
    ("11 octets", "cd23d24f714274e744343237b93290f511f6425f98e64459ff203e8985083ffdf60500553abc0e05cd02184bdb89c4ccd67e187951267eb328", "dcea9e78f35a1bf3499a831b10b86c90aac01cd84b67a0109b55a36e9328b1e365fce161d71ce7131a543ea4cb5f7e9f1d8b00696447001400", "0c3e544074ec63b0265e0c", "", "1f0a8888ce25e8d458a21130879b840a9089d999aaba039eaf3e3afa090a09d389dba82c4ff2ae8ac5cdfb7c55e94d5d961a29fe0109941e00b8dbdeea6d3b051068df7254c0cdc129cbe62db2dc957dbb47b51fd3f213fb8698f064774250a5028961c9bf8ffd973fe5d5c206492b140e00"),
    ("12 octets", "258cdd4ada32ed9c9ff54e63756ae582fb8fab2ac721f2c8e676a72768513d939f63dddb55609133f29adf86ec9929dccb52c1c5fd2ff7e21b", "3ba16da0c6f2cc1f30187740756f5e798d6bc5fc015d7c63cc9510ee3fd44adc24d8e968b6e46e6f94d19b945361726bd75e149ef09817f580", "64a65f3cdedcdd66811e2915", "", "7eeeab7c4e50fb799b418ee5e3197ff6bf15d43a14c34389b59dd1a7b1b85b4ae90438aca634bea45e3a2695f1270f07fdcdf7c62b8efeaf00b45c2c96ba457eb1a8bf075a3db28e5c24f6b923ed4ad747c3c9e03c7079efb87cb110d3a99861e72003cbae6d6b8b827e4e6c143064ff3c00"),
    ("13 octets", "7ef4e84544236752fbb56b8f31a23a10e42814f5f55ca037cdcc11c64c9a3b2949c1bb60700314611732a6c2fea98eebc0266a11a93970100e", "b3da079b0aa493a5772029f0467baebee5a8112d9d3a22532361da294f7bb3815c5dc59e176b4d9f381ca0938e13c6c07b174be65dfa578e80", "64a65f3cdedcdd66811e2915e7", "", "6a12066f55331b6c22acd5d5bfc5d71228fbda80ae8dec26bdd306743c5027cb4890810c162c027468675ecf645a83176c0d7323a2ccde2d80efe5a1268e8aca1d6fbc194d3f77c44986eb4ab4177919ad8bec33eb47bbb5fc6e28196fd1caf56b4e7e0ba5519234d047155ac727a1053100"),
    ("64 octets", "d65df341ad13e008567688baedda8e9dcdc17dc024974ea5b4227b6530e339bff21f99e68ca6968f3cca6dfe0fb9f4fab4fa135d5542ea3f01", "df9705f58edbab802c7f8363cfe5560ab1c6132c20a9f1dd163483a26f8ac53a39d6808bf4a1dfbd261b099bb03b3fb50906cb28bd8a081f00", "bd0f6a3747cd561bdddf4640a332461a4a30a12a434cd0bf40d766d9c6d458e5512204a30c17d1f50b5079631f64eb3112182da3005835461113718d1a5ef944", "", "554bc2480860b49eab8532d2a533b7d578ef473eeb58c98bb2d0e1ce488a98b18dfde9b9b90775e67f47d4a1c3482058efc9f40d2ca033a0801b63d45b3b722ef552bad3b4ccb667da350192b61c508cf7b6b5adadc2c8d9a446ef003fb05cba5f30e88e36ec2703b349ca229c2670833900"),
    ("256 octets", "2ec5fe3c17045abdb136a5e6a913e32ab75ae68b53d2fc149b77e504132d37569b7e766ba74a19bd6162343a21c8590aa9cebca9014c636df5", "79756f014dcfe2079f5dd9e718be4171e2ef2486a08f25186f6bff43a9936b9bfe12402b08ae65798a3d81e22e9ec80e7690862ef3d4ed3a00", "15777532b0bdd0d1389f636c5f6b9ba734c90af572877e2d272dd078aa1e567cfa80e12928bb542330e8409f3174504107ecd5efac61ae7504dabe2a602ede89e5cca6257a7c77e27a702b3ae39fc769fc54f2395ae6a1178cab4738e543072fc1c177fe71e92e25bf03e4ecb72f47b64d0465aaea4c7fad372536c8ba516a6039c3c2a39f0e4d832be432dfa9a706a6e5c7e19f397964ca4258002f7c0541b590316dbc5622b6b2a6fe7a4abffd96105eca76ea7b98816af0748c10df048ce012d901015a51f189f3888145c03650aa23ce894c3bd889e030d565071c59f409a9981b51878fd6fc110624dcbcde0bf7a69ccce38fabdf86f3bef6044819de11", "", "c650ddbb0601c19ca11439e1640dd931f43c518ea5bea70d3dcde5f4191fe53f00cf966546b72bcc7d58be2b9badef28743954e3a44a23f880e8d4f1cfce2d7a61452d26da05896f0a50da66a239a8a188b6d825b3305ad77b73fbac0836ecc60987fd08527c1a8e80d5823e65cafe2a3d00"),
    ("1023 octets", "872d093780f5d3730df7c212664b37b8a0f24f56810daa8382cd4fa3f77634ec44dc54f1c2ed9bea86fafb7632d8be199ea165f5ad55dd9ce8", "a81b2e8a70a5ac94ffdbcc9badfc3feb0801f258578bb114ad44ece1ec0e799da08effb81c5d685c0c56f64eecaef8cdf11cc38737838cf400", "6ddf802e1aae4986935f7f981ba3f0351d6273c0a0c22c9c0e8339168e675412a3debfaf435ed651558007db4384b650fcc07e3b586a27a4f7a00ac8a6fec2cd86ae4bf1570c41e6a40c931db27b2faa15a8cedd52cff7362c4e6e23daec0fbc3a79b6806e316efcc7b68119bf46bc76a26067a53f296dafdbdc11c77f7777e972660cf4b6a9b369a6665f02e0cc9b6edfad136b4fabe723d2813db3136cfde9b6d044322fee2947952e031b73ab5c603349b307bdc27bc6cb8b8bbd7bd323219b8033a581b59eadebb09b3c4f3d2277d4f0343624acc817804728b25ab797172b4c5c21a22f9c7839d64300232eb66e53f31c723fa37fe387c7d3e50bdf9813a30e5bb12cf4cd930c40cfb4e1fc622592a49588794494d56d24ea4b40c89fc0596cc9ebb961c8cb10adde976a5d602b1c3f85b9b9a001ed3c6a4d3b1437f52096cd1956d042a597d561a596ecd3d1735a8d570ea0ec27225a2c4aaff26306d1526c1af3ca6d9cf5a2c98f47e1c46db9a33234cfd4d81f2c98538a09ebe76998d0d8fd25997c7d255c6d66ece6fa56f11144950f027795e653008f4bd7ca2dee85d8e90f3dc315130ce2a00375a318c7c3d97be2c8ce5b6db41a6254ff264fa6155baee3b0773c0f497c573f19bb4f4240281f0b1f4f7be857a4e59d416c06b4c50fa09e1810ddc6b1467baeac5a3668d11b6ecaa901440016f389f80acc4db977025e7f5924388c7e340a732e554440e76570f8dd71b7d640b3450d1fd5f0410a18f9a3494f707c717b79b4bf75c98400b096b21653b5d217cf3565c9597456f70703497a078763829bc01bb1cbc8fa04eadc9a6e3f6699587a9e75c94e5bab0036e0b2e711392cff0047d0d6b05bd2a588bc109718954259f1d86678a579a3120f19cfb2963f177aeb70f2d4844826262e51b80271272068ef5b3856fa8535aa2a88b2d41f2a0e2fda7624c2850272ac4a2f561f8f2f7a318bfd5caf9696149e4ac824ad3460538fdc25421beec2cc6818162d06bbed0c40a387192349db67a118bada6cd5ab0140ee273204f628aad1c135f770279a651e24d8c14d75a6059d76b96a6fd857def5e0b354b27ab937a5815d16b5fae407ff18222c6d1ed263be68c95f32d908bd895cd76207ae726487567f9a67dad79abec316f683b17f2d02bf07e0ac8b5bc6162cf94697b3c27cd1fea49b27f23ba2901871962506520c392da8b6ad0d99f7013fbc06c2c17a569500c8a7696481c1cd33e9b14e40b82e79a5f5db82571ba97bae3ad3e0479515bb0e2b0f3bfcd1fd33034efc6245eddd7ee2086ddae2600d8ca73e214e8c2b0bdb2b047c6a464a562ed77b73d2d841c4b34973551257713b753632efba348169abc90a68f42611a40126d7cb21b58695568186f7e569d2ff0f9e745d0487dd2eb997cafc5abf9dd102e62ff66cba87", "", "e301345a41a39a4d72fff8df69c98075a0cc082b802fc9b2b6bc503f926b65bddf7f4c8f1cb49f6396afc8a70abe6d8aef0db478d4c6b2970076c6a0484fe76d76b3a97625d79f1ce240e7c576750d295528286f719b413de9ada3e8eb78ed573603ce30d8bb761785dc30dbc320869e1a00"),
];


#[test]
fn rfc8032_section_7_4_all_9_ed448_vectors() {
    assert_eq!(RFC8032_ED448_VECTORS.len(), 9);
    for &(name, sk_hex, pk_hex, msg_hex, ctx_hex, sig_hex) in RFC8032_ED448_VECTORS {
        let sk_bytes: [u8; 57] = decode_hex(sk_hex);
        let expected_pk: [u8; 57] = decode_hex(pk_hex);
        let msg = decode_hex_vec(msg_hex);
        let ctx = decode_hex_vec(ctx_hex);
        let expected_sig: [u8; 114] = decode_hex(sig_hex);

        let sk = Ed448SigningKey::from_seed(sk_bytes);
        let vk = sk.verifying_key();
        assert_eq!(vk.as_bytes(), &expected_pk, "public key mismatch for {name}");

        let sig = sk.sign_ctx(&ctx, &msg).expect("sign_ctx");
        assert_eq!(
            sig.to_bytes(),
            expected_sig,
            "signature mismatch for {name}"
        );

        if ctx.is_empty() {
            assert_eq!(
                sk.sign(&msg).to_bytes(),
                expected_sig,
                "sign() mismatch for {name}"
            );
            vk.verify_strict(&msg, &sig)
                .expect("verify_strict must succeed");
        }

        vk.verify_ctx_strict(&ctx, &msg, &sig)
            .expect("verify_ctx_strict must succeed");

        // Reject wrong context.
        let mut wrong_ctx = ctx.clone();
        wrong_ctx.push(0x42);
        assert_eq!(
            vk.verify_ctx_strict(&wrong_ctx, &msg, &sig),
            Err(IdError::InvalidSignature),
            "wrong context must fail for {name}"
        );

        // Reject flipped message byte (or non-empty when empty).
        let mut wrong_msg = msg.clone();
        if wrong_msg.is_empty() {
            wrong_msg.push(0x00);
        } else {
            wrong_msg[0] ^= 0x01;
        }
        assert_eq!(
            vk.verify_ctx_strict(&ctx, &wrong_msg, &sig),
            Err(IdError::InvalidSignature),
            "tampered message must fail for {name}"
        );
    }
}

#[test]
fn rfc7748_x448_vectors_and_low_order_rejection() {
    // RFC 7748 §5.2 Vector 1
    let s1 = X448Secret::from_bytes(decode_hex(
        "3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121\
         700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3",
    ));
    let u1 = X448Public::from_bytes(decode_hex(
        "06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9\
         814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086",
    ));
    let exp1: [u8; 56] = decode_hex(
        "ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239f\
         e14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f",
    );
    assert_eq!(s1.diffie_hellman(&u1).expect("dh1"), exp1);

    // RFC 7748 §5.2 Vector 2
    let s2 = X448Secret::from_bytes(decode_hex(
        "203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c5\
         38345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f",
    ));
    let u2 = X448Public::from_bytes(decode_hex(
        "0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b\
         165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db",
    ));
    let exp2: [u8; 56] = decode_hex(
        "884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7\
         ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d",
    );
    assert_eq!(s2.diffie_hellman(&u2).expect("dh2"), exp2);

    // RFC 7748 §5.2 Iterated 1000-step vector
    let mut base = [0u8; 56];
    base[0] = 5;
    let mut k = base;
    let mut u = base;
    for _ in 0..1000 {
        let old_k = k;
        k = X448Secret::from_bytes(k)
            .diffie_hellman(&X448Public::from_bytes(u))
            .expect("iter");
        u = old_k;
    }
    let exp_1000: [u8; 56] = decode_hex(
        "aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4\
         af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38",
    );
    assert_eq!(k, exp_1000);

    // RFC 7748 §6.2 Diffie-Hellman vector
    let alice_sk = X448Secret::from_bytes(decode_hex(
        "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28d\
         d9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b",
    ));
    let bob_sk = X448Secret::from_bytes(decode_hex(
        "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d\
         6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d",
    ));
    let alice_pk = alice_sk.public_key();
    let bob_pk = bob_sk.public_key();
    assert_eq!(
        alice_pk.as_bytes(),
        &decode_hex::<56>(
            "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c\
             22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0"
        )
    );
    assert_eq!(
        bob_pk.as_bytes(),
        &decode_hex::<56>(
            "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b430\
             27d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609"
        )
    );
    let shared_a = alice_sk.diffie_hellman(&bob_pk).expect("alice dh");
    let shared_b = bob_sk.diffie_hellman(&alice_pk).expect("bob dh");
    let exp_dh: [u8; 56] = decode_hex(
        "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282b\
         b60c0b56fd2464c335543936521c24403085d59a449a5037514a879d",
    );
    assert_eq!(shared_a, exp_dh);
    assert_eq!(shared_b, exp_dh);

    // Low-order torsion public key rejection (u = 0, u = 1, u = p - 1)
    let low_zero = X448Public::from_bytes([0u8; 56]);
    assert_eq!(
        alice_sk.diffie_hellman(&low_zero),
        Err(IdError::LowOrderSharedSecret)
    );
    let mut low_one = [0u8; 56];
    low_one[0] = 1;
    assert_eq!(
        alice_sk.diffie_hellman(&X448Public::from_bytes(low_one)),
        Err(IdError::LowOrderSharedSecret)
    );
    // p - 1 = 2^448 - 2^224 - 2 (little-endian: byte 0 = 0xfe, byte 28 = 0xfe, rest 0xff)
    let mut p_minus_1 = [0xffu8; 56];
    p_minus_1[0] = 0xfe;
    p_minus_1[28] = 0xfe;
    assert_eq!(
        alice_sk.diffie_hellman(&X448Public::from_bytes(p_minus_1)),
        Err(IdError::LowOrderSharedSecret)
    );
}

#[test]
fn nist_acvp_fips203_mlkem768_kats_and_rejection() {
    let d: [u8; 32] =
        decode_hex("E582B7D75E6C80B05AE392A1FC9F7153B12390FD99930368CC67A768BAEBC8A0");
    let z: [u8; 32] =
        decode_hex("1CDACB8740C0B87C4A379575F187B367CBFA3B300BF591B109F79816E9CBE8F0");
    let dk = mlkem768::MlKem768DecapsKey::keygen_from_seed(&d, &z);

    let ek_sha3: [u8; 32] = Sha3_256::digest(dk.encapsulation_key()).into();
    assert_eq!(
        ek_sha3,
        decode_hex::<32>("81e66ef5a7a221619f6a64039cc369843e10df5c859f6959cc3fd8e5272330fd")
    );

    let ek: [u8; mlkem768::EK_BYTES] = decode_hex(concat!(
        "9C6839354086919BC7B8A547FF18B523075FD1706856400952489E4CD13ED8B17A817A3076E0947B",
        "860EC9558BD9D3C94DF5418A7A7301763999C09996715CE32AACFEF767A44969925949CC9B8120CB",
        "78953BCF6FB8282427CB3F4CBBC50AB23274493A8BA7E5C09088160FDA731B55980867912BAC5312",
        "5B27073BB502AFAC5E74973E0F3601DC50CE08CC7F3FA44CE331A43F9673BE745295E693077264A8",
        "E238F0A912C0A59C44D561E2A8BD831541FE869B3110B051100DB3517F87510ECAD8651CE4998BB6",
        "48002BA41A5351FA2A4ED94A58CB707214A59F8876176CF82FCEB99364971C7C0896E8B62C054446",
        "3FF101983C2045981CCD9173EB33BA18483ED915BD11EA950DB3A8787C105263242E3A64C748B8B1",
        "A5947880C5BF3896E08B4B9916A39FD70C2FF8BD041A2B18E251D16A276E38100A613EA96A86CB36",
        "52DCC83F2D31CD9F8B79E42541A66752D191436CF5B5D8350EE7835CDB122855392C1DA5C33FDA12",
        "AD1028F2806861A2AB9C63785FD11E220346322C250936AB819254734A8DC9241971AC90CDA6696A",
        "DB90D1E327DC977841ABA38324C8FB2092784942003A0808E5546D034592F03BACC19E3138C9070C",
        "CEA80A933D536C49E4771091AF8A70207D474574C64B9F1C8E47224174061117E98C18897A7B1B3C",
        "4478C6558C321A89A84B6C508947CB61C89204FBCA43BCAA1D688F768B02E50BABEBF0C5FB8962B2",
        "355973C4193FA92E0CE4B9F8473E154828C986BF63E1CD985C6F0462C9B4374594D226C5E99B8A84",
        "4978DB8DD2839E27138AACF75E917635CEC4B407A54F184C22F62981B9F4552FB334FF2B7FF68B47",
        "0FD61B993C32581CC0F39881A5A6A769A60297F4B0579ACBF52A8ABB143885886245CA2636E20498",
        "959E4F2857AB96706E6409C4164BA88C7193E568E4446120215A6D8499C6B4BC559628A9F481C7DB",
        "51E2E10DF1F4339A647B4CCC0405B79F70A90CA9A8AD07789222BA6E66C3AFF42B61BAA637AF1512",
        "6C88B2E210A7CAD9CB08CBB5123A7F9BB4AD63DAAEA6B43F9AABA561212823CB898A676C967B2D64",
        "F4B6333439F8993BD7B19687248926E077A9700431A59157B9668EE022B6D31343F15C08F1448887",
        "7DFB30A552C06F96A16F354B9A3F19090B32A043B43256BA5B1088B56A4125588C8746D4099EA21C",
        "4F33AD8C5C7C32286DEE2CA76FC2651D57AEE9D847824AC609B5BFD5C87316C2AFE0E153D6326AF8",
        "9987ECB70CF0A0A77FA000E0E0ACC2685E2317429C3A7513F42873CB98F669703AE9146919226DB5",
        "8D6C2B93B6F50C7CDAB677B505945A0F2523886C1B82A6A7CC7EBA9251096D88360D7EF6473ACBCD",
        "359A0D20414B95C209B2413B1483A3A061386377B28E3896BCD8C5E2692681CC803E1694EFB6CE35",
        "3082FFCA4079EA9BB7B2025BCB68990466ED2803AB11516D80325DC4CDE3DA9E020653E084C45F83",
        "7C88711DF3AA6075741C1283121C8B1C691013969A62B2563E556206CF0810848691C7C408D01861",
        "7A7300AD943E189A9B44512EF13B669831392F1329E2AC7C623AA044223079139B7F1C213E93682E",
        "D86165468377D40884310163A5539F27745E667ADF506896BA933B002E4D50B2497ECFF09D0BBCA4",
        "F7E6F9DB9E10C643D23701BD6385E163CF71C1E919A6E20A",
    ));
    let m: [u8; 32] =
        decode_hex("4E77596168711E913965D8175AC3BD76AAB08B7F9385A02AE883CF6C6E17DD81");
    let (ct, ss) = mlkem768::encapsulate_deterministic(&ek, &m).expect("encaps");
    assert_eq!(
        ss,
        decode_hex::<32>("79D74F6C6C2D916BEC47BD828FD9B67295A37F54927FAB1263C0D122F1C6F1ED")
    );
    let ct_sha3: [u8; 32] = Sha3_256::digest(&ct).into();
    assert_eq!(
        ct_sha3,
        decode_hex::<32>("684da17d93e27520cb78ae6169c020d73ef770e6fa89589cc7d653a76a8b1751")
    );

    // Roundtrip + FIPS 203 implicit rejection check
    let (mut ct2, ss2) =
        mlkem768::encapsulate_deterministic(dk.encapsulation_key(), &m).expect("encaps2");
    assert_eq!(dk.decapsulate(&ct2).expect("decaps"), ss2);
    ct2[0] ^= 1;
    let mut expected_rej = [0u8; 32];
    let mut xof = Shake256::default();
    xof.update(&z);
    xof.update(&ct2);
    xof.finalize_xof().read(&mut expected_rej);
    assert_eq!(dk.decapsulate(&ct2).expect("implicit rej"), expected_rej);

    // Non-canonical encapsulation key (12-bit coeff == 0xfff >= 3329) rejected
    let mut bad_ek = *dk.encapsulation_key();
    bad_ek[0] = 0xff;
    bad_ek[1] = 0xff;
    assert_eq!(
        mlkem768::validate_ek(&bad_ek),
        Err(mlkem768::MlKem768Error::InvalidKey)
    );
    assert_eq!(
        mlkem768::encapsulate_deterministic(&bad_ek, &m),
        Err(mlkem768::MlKem768Error::InvalidKey)
    );
}

#[test]
fn differential_parity_256_iters_against_ed448_goldilocks_plus() {
    use ed448_goldilocks_plus as ref_c;

    let mut rng = ChaCha20Rng::from_seed([0xA5; 32]);

    for iter in 0..256usize {
        // ---- 1. Ed448 parity (keygen, sign, sign_ctx, verify_strict, verify_ctx_strict) ----
        let mut seed = [0u8; 57];
        rng.fill_bytes(&mut seed);
        let msg_len = iter % 97;
        let mut msg = vec![0u8; msg_len];
        rng.fill_bytes(&mut msg);
        let ctx_len = iter % 19;
        let mut ctx = vec![0u8; ctx_len];
        rng.fill_bytes(&mut ctx);

        let our_sk = Ed448SigningKey::from_seed(seed);
        let our_vk = our_sk.verifying_key();
        let ref_sk = ref_c::SigningKey::from(ref_c::SecretKey::from(seed));
        let ref_vk = ref_sk.verifying_key();
        assert_eq!(
            our_vk.as_bytes(),
            ref_vk.as_bytes(),
            "Ed448 pubkey mismatch at iter {iter}"
        );

        let our_sig = our_sk.sign_ctx(&ctx, &msg).expect("our sign_ctx");
        let ref_sig = ref_sk.sign_ctx(&ctx, &msg).expect("ref sign_ctx");
        assert_eq!(
            our_sig.to_bytes(),
            ref_sig.to_bytes(),
            "Ed448 sig mismatch at iter {iter}"
        );
        our_vk
            .verify_ctx_strict(&ctx, &msg, &our_sig)
            .expect("our verify");
        ref_vk
            .verify_ctx(&ref_sig, &ctx, &msg)
            .expect("ref verify");

        // ---- 2. X448 parity (keygen + DH) ----
        let mut sk_a = [0u8; 56];
        let mut sk_b = [0u8; 56];
        rng.fill_bytes(&mut sk_a);
        rng.fill_bytes(&mut sk_b);

        let our_a = X448Secret::from_bytes(sk_a);
        let our_b = X448Secret::from_bytes(sk_b);
        let our_pk_a = our_a.public_key();
        let our_pk_b = our_b.public_key();

        let ref_a = ref_c::x448::StaticSecret::from(sk_a);
        let ref_b = ref_c::x448::StaticSecret::from(sk_b);
        let ref_pk_a = ref_c::x448::PublicKey::from(&ref_a);
        let ref_pk_b = ref_c::x448::PublicKey::from(&ref_b);

        assert_eq!(
            our_pk_a.as_bytes(),
            ref_pk_a.as_bytes(),
            "X448 pubkey A mismatch at iter {iter}"
        );
        assert_eq!(
            our_pk_b.as_bytes(),
            ref_pk_b.as_bytes(),
            "X448 pubkey B mismatch at iter {iter}"
        );
        let our_dh = our_a.diffie_hellman(&our_pk_b).expect("our x448 dh");
        let ref_dh = ref_a.diffie_hellman(&ref_pk_b);
        assert_eq!(
            &our_dh,
            ref_dh.as_bytes(),
            "X448 shared secret mismatch at iter {iter}"
        );

        // ---- 3. Decaf448 parity (scalars, mul_base, scalar_mul, add/sub/neg, invert, Elligator2, compress/decompress) ----
        let mut wide_a = [0u8; 112];
        let mut wide_b = [0u8; 112];
        let mut uni_bytes = [0u8; 112];
        rng.fill_bytes(&mut wide_a);
        rng.fill_bytes(&mut wide_b);
        rng.fill_bytes(&mut uni_bytes);

        let our_sa = Decaf448Scalar::from_bytes_mod_order_wide(&wide_a);
        let our_sb = Decaf448Scalar::from_bytes_mod_order_wide(&wide_b);
        let mut wide_a_114 = [0u8; 114];
        wide_a_114[..112].copy_from_slice(&wide_a);
        let mut wide_b_114 = [0u8; 114];
        wide_b_114[..112].copy_from_slice(&wide_b);
        let ref_sa = ref_c::Scalar::from_bytes_mod_order_wide(&ref_c::WideScalarBytes::from(wide_a_114));
        let ref_sb = ref_c::Scalar::from_bytes_mod_order_wide(&ref_c::WideScalarBytes::from(wide_b_114));
        assert_eq!(our_sa.to_bytes(), ref_sa.to_bytes(), "scalar A wide mismatch");
        assert_eq!(our_sb.to_bytes(), ref_sb.to_bytes(), "scalar B wide mismatch");
        assert_eq!(
            our_sa.add(&our_sb).to_bytes(),
            (ref_sa + ref_sb).to_bytes(),
            "scalar add mismatch"
        );
        assert_eq!(
            our_sa.sub(&our_sb).to_bytes(),
            (ref_sa - ref_sb).to_bytes(),
            "scalar sub mismatch"
        );
        assert_eq!(
            our_sa.mul(&our_sb).to_bytes(),
            (ref_sa * ref_sb).to_bytes(),
            "scalar mul mismatch"
        );
        assert_eq!(our_sa.neg().to_bytes(), (-ref_sa).to_bytes(), "scalar neg");
        if let Some(inv) = our_sa.invert() {
            assert_eq!(inv.mul(&our_sa), Decaf448Scalar::ONE);
            let ref_inv = ref_sa.invert();
            assert_eq!(inv.to_bytes(), ref_inv.to_bytes(), "scalar invert mismatch");
        }

        // mul_base + compress + decompress
        let our_pa = Decaf448Point::mul_base(&our_sa);
        let ref_pa = ref_c::DecafPoint::GENERATOR * ref_sa;
        assert_eq!(
            our_pa.compress().0,
            ref_pa.compress().0,
            "Decaf mul_base mismatch at iter {iter}"
        );

        // from_uniform_bytes (Elligator2)
        let our_pu = Decaf448Point::from_uniform_bytes(&uni_bytes);
        let ref_pu = ref_c::DecafPoint::from_uniform_bytes(&uni_bytes);
        assert_eq!(
            our_pu.compress().0,
            ref_pu.compress().0,
            "Decaf from_uniform_bytes mismatch at iter {iter}"
        );

        // scalar_mul + add + sub
        let our_pm = our_pu.scalar_mul(&our_sb);
        let ref_pm = ref_pu * ref_sb;
        assert_eq!(
            our_pm.compress().0,
            ref_pm.compress().0,
            "Decaf scalar_mul mismatch at iter {iter}"
        );

        let our_sum = our_pa.add(&our_pm);
        let ref_sum = ref_pa.add(&ref_pm);
        assert_eq!(
            our_sum.compress().0,
            ref_sum.compress().0,
            "Decaf add mismatch at iter {iter}"
        );

        let our_diff = our_pa.sub(&our_pm);
        let ref_diff = ref_pa.sub(&ref_pm);
        assert_eq!(
            our_diff.compress().0,
            ref_diff.compress().0,
            "Decaf sub mismatch at iter {iter}"
        );

        // Decompress roundtrip
        let comp = our_sum.compress();
        let decomp = comp.decompress().expect("valid compressed decaf");
        assert_eq!(decomp, our_sum);
        assert_eq!(
            decomp.compress().0,
            CompressedDecaf448(ref_sum.compress().0).0
        );
    }
}

#[test]
#[ignore = "a timing report, no assertion: run with --release -- --ignored --nocapture"]
fn host_ed448_verify_latency_report() {
    use ed448_goldilocks_plus as ref_c;
    let seed = [0x33u8; 57];
    let sk = Ed448SigningKey::from_seed(seed);
    let vk = sk.verifying_key();
    let msg = b"dregg-id Ed448 strict verification latency smoke test";
    let sig = sk.sign_ctx(b"DRGSLSH1", msg).expect("sign");

    let ref_sk = ref_c::SigningKey::from(ref_c::SecretKey::from(seed));
    let ref_vk = ref_sk.verifying_key();
    let ref_sig = ref_sk.sign_ctx(b"DRGSLSH1", msg).expect("ref sign");

    // Warmup CPU boost
    for _ in 0..500 {
        vk.verify_ctx_strict(b"DRGSLSH1", msg, &sig).expect("warmup");
    }

    let iters = 1000usize;
    let start = std::time::Instant::now();
    for _ in 0..iters {
        std::hint::black_box(vk.verify_ctx_strict(b"DRGSLSH1", msg, &sig).expect("verify"));
    }
    let avg_us = start.elapsed().as_secs_f64() * 1e6 / (iters as f64);

    let start_ref = std::time::Instant::now();
    for _ in 0..iters {
        std::hint::black_box(ref_vk.verify_ctx(&ref_sig, b"DRGSLSH1", msg).expect("ref verify"));
    }
    let ref_avg_us = start_ref.elapsed().as_secs_f64() * 1e6 / (iters as f64);

    let start_sign = std::time::Instant::now();
    for _ in 0..iters {
        std::hint::black_box(sk.sign_ctx(b"DRGSLSH1", msg).expect("sign"));
    }
    let sign_avg_us = start_sign.elapsed().as_secs_f64() * 1e6 / (iters as f64);

    eprintln!("[bench] dregg-id Ed448 verify_ctx_strict: {avg_us:.2} us | sign_ctx: {sign_avg_us:.2} us | ref ed448-goldilocks-plus verify_ctx: {ref_avg_us:.2} us");
}
