// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Precomputed `const` `AffineNiels` basepoint tables for `B_twisted = psi(B)`
//! on the 4-isogenous twisted Edwards curve `y^2 - x^2 = 1 - 39082 * x^2 * y^2`.

use crate::curve::AffineNiels;
use crate::field::FieldElement;

/// Odd multiples `[1, 3, 5, ..., 63] * B_twisted` for `w = 6` wNAF verification (`6,144 B`).
pub(crate) const VERIFY_BASE_ODD_TABLE: [AffineNiels; 32] = [
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x6079b4dfdd4a65, 0x0c1e3ab470a1c8, 0x44d73f48e5199b, 0xd0452714141818, 0x4c74c393d5242b, 0x24080526437050, 0xd48d06c13078ca, 0x0508de14f04286]),
        y_minus_x: FieldElement::from_limbs([0x6079b4dfdd4a64, 0x0c1e3ab470a1c8, 0x44d73f48e5199b, 0xd0452714141818, 0x4c74c393d5242d, 0x24080526437050, 0xd48d06c13078ca, 0x0508de14f04286]),
        t2d: FieldElement::from_limbs([0xdf1c4564ea331a, 0x61d62834161d17, 0x3ecf13b4796719, 0xda5ff1da720e7c, 0xc217b6d342cfe6, 0xae3e60d92d1368, 0xeaafcdf0965bf0, 0x55ffa716590db7]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x18762033a8e9d1, 0xc32a67c92a4508, 0x99302174f92415, 0xe207a4f0b28b59, 0x7f4ad2d98d366a, 0x51a7aa3d395073, 0xac47968b2b0d73, 0xd5cf9c39aa5d3c]),
        y_minus_x: FieldElement::from_limbs([0x9d41f91a5d116b, 0x042c25ad3e30c5, 0xe9850767ccea45, 0xb432b740b50eda, 0x19bbfcaaffdd49, 0x008d8f2b798bca, 0xa812d3e9adc233, 0xa4ff2dad6287aa]),
        t2d: FieldElement::from_limbs([0x0b42f0ea3bafb0, 0x59870898d3885e, 0x597fcbdfc20a72, 0x3841e868634cb5, 0x086bb2c6e94f67, 0x3dcaeacd0ef7a7, 0x88d22e4bda8eaf, 0x3d0f765fc58d64]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x7df075e2c965e5, 0x12934b40a4ba1a, 0xe893030d9580a2, 0xcef5813de24da5, 0xe75c1659252dd4, 0x382c7ed245c7da, 0xc528c2b26437d4, 0x9f6f3645321672]),
        y_minus_x: FieldElement::from_limbs([0x19db89bd7ef409, 0x5ff48a0008e158, 0x5d3f2cf040322a, 0x2fb4241189fce4, 0xfaab198facad97, 0x6f504e50f9e512, 0x2848e5a6883032, 0x3843e2cd9f1ba2]),
        t2d: FieldElement::from_limbs([0x6002863953cca9, 0x5afcbd57993475, 0xa5d022985ece8e, 0xf3589f2890ff24, 0x7ffb2336bae939, 0x4c3f255a2bcc41, 0xe3072f6f52f12a, 0x82887cdd778188]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x7ebf3afd88eef7, 0x565ce679233928, 0x376d806a48b5cb, 0x464b4935106c60, 0x67d353d479d460, 0xc88543d541d088, 0x6422dab61ce371, 0x82d57dadac808f]),
        y_minus_x: FieldElement::from_limbs([0xd59b2183c14092, 0x12ef26b6293f7d, 0x099737423927b9, 0x3f7ab668e1089a, 0x97831937f8459f, 0xaecf35323073e6, 0xde2b6edf68125c, 0xe94a2e7444a083]),
        t2d: FieldElement::from_limbs([0x8ac16bda0a22cb, 0x328b5b8baca129, 0xc4430cae21f220, 0x9825793d3719d7, 0x9f552a31229c6c, 0x2e8edb13a85eda, 0x71ec6f91f43916, 0x118fa4f210c971]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x338e746237dd85, 0x47dfe71b12255b, 0x5df53a3afd12e5, 0xee2f5c3c29a24c, 0x5067ef2b0a1918, 0xcd8255ae290d7a, 0x5d3113b49041d6, 0xac088612aab811]),
        y_minus_x: FieldElement::from_limbs([0xdefd5f838d37cc, 0x0ba70aaef1f7d5, 0x591ab68a196deb, 0x9cefbcbc3cffd8, 0x8f80af12757bda, 0x3686170baa3c2c, 0x2cb8f68ac81878, 0x90f657622c572f]),
        t2d: FieldElement::from_limbs([0x9638a507a2bc83, 0xcd3b1d4611feea, 0x08720467eec542, 0xc3acf70796d9d8, 0x7dd7552c98f164, 0xd615ff2cbd6cc8, 0x6627a88e17b86e, 0x1029ff967973b1]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xe1fe5b0c9bcb76, 0xb46fdd6c6fdd2a, 0x66e8384b1bc2c0, 0xcd94b963311e8c, 0x39d57b25448cc3, 0x612af7aa01fc80, 0x3866c55fd2258a, 0xa30f113ecf17a4]),
        y_minus_x: FieldElement::from_limbs([0x2e49719cd1b6e0, 0xecf16bda00de7b, 0x7be97138157ae6, 0x532e91c098f8db, 0xbbb0c9258792ee, 0x8b4ffd7f461533, 0xdb08e2b6960577, 0x632ad15bee090d]),
        t2d: FieldElement::from_limbs([0x0d06bf8c577b8f, 0x386a2d94922143, 0x2ad8e3f1a00f07, 0x2b8f1f9ec646bf, 0xf8ffed740b8446, 0x9bb167f1ae94a5, 0x58b5c2dbd04add, 0xd3a97d1da90c49]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xeddc1f312e8473, 0x85b135e0fa749f, 0x08d6ffd0868d6a, 0xd443f8d51a7343, 0x591784a83fe5b3, 0xda9c54eee64e65, 0x34736d29987e5e, 0x0b81545480991f]),
        y_minus_x: FieldElement::from_limbs([0x819c2280bbe5b1, 0x9c7e6f6527af6d, 0x48202e5c358db6, 0x71b7fe97f0287a, 0x74f6813aadd6ce, 0x7c1ed41bfdf35e, 0x0389c9a6c8b7c2, 0x9cec0ed624ec47]),
        t2d: FieldElement::from_limbs([0x64c22034430a91, 0x8395d2c8484ef7, 0x0d3b414efba4d1, 0x781613f1d907d5, 0xac204ff1d05754, 0x54990b333b9ccf, 0xd58626573e7fc3, 0xf73619e38d2ba5]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x509af914476923, 0x11c33550d164ff, 0x0b30da87cf19d3, 0xe50025e0c0da50, 0x2fbdafc2049368, 0xbda81096475f36, 0x73615280ac88e4, 0x5b20ad99dd63e9]),
        y_minus_x: FieldElement::from_limbs([0x860f252aa25e1b, 0x8d40130c2eb1c0, 0x7dc5085500e6f0, 0x69993a2531c9f4, 0x2e89d69a6367dd, 0x5f59d92cca19a1, 0x591236626ec35d, 0xd0c9ada4dce115]),
        t2d: FieldElement::from_limbs([0xb72366affceabc, 0x4354a8962a6b39, 0x5e92634032aae9, 0xed0c249fc235df, 0xa3d5a78f73defc, 0x55ebf8b01f182b, 0xce4f7c28fdc3d9, 0x78c383c2aef70d]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x01db379360e671, 0xf9d58ee8ba4ca5, 0x153aabebe598d3, 0x2d9ce5be60358b, 0xea6465cf2e9b10, 0xe2e518f5ce728f, 0x20a0ec04ae0ef0, 0x97039fb1076365]),
        y_minus_x: FieldElement::from_limbs([0x3a7f953064419e, 0x9a2359790a7b89, 0x2eb20813a4fe3b, 0xa42ecd30105004, 0xf4024a36507191, 0xba52f41b36a38d, 0xaed925808b0415, 0xa6978f88d92067]),
        t2d: FieldElement::from_limbs([0xa02355bd46e7b5, 0x750af1d912c068, 0xe414ca6bf4dae2, 0xa2a5a63cb50f9f, 0x5758391cd19463, 0x61c647b6982702, 0xe3ab2d6fab5c4b, 0xd5c8b012f969c1]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x82a279acd57d19, 0x0273c02231289b, 0xc9577970101776, 0x676104048e6284, 0x8c53de4bb44808, 0xe15d86621b36ff, 0xa16444e8e5b19b, 0xed915245a83f68]),
        y_minus_x: FieldElement::from_limbs([0x2415901f361a42, 0xf01efee680248d, 0x0da6f0936aafad, 0x057a9662f6ea5d, 0x64c8c732748576, 0x40e08454e76253, 0x68359540701966, 0xa83229bacd4364]),
        t2d: FieldElement::from_limbs([0x20eb99e4d6f63e, 0x76d764262e0866, 0xd29235a4c5b4f3, 0x3de9e91a5a7099, 0x1324ee0ecde13b, 0x2b0872d6d62203, 0x5e7f0ced93fdde, 0x48c078804d2231]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x2ccdc49ed2728f, 0xee286224d3a8bf, 0x21ff583a190a39, 0xcdd0186e6c692e, 0xe3e95a0218c161, 0x2b90e8108e1fef, 0xca3abd38eecd48, 0x0271033ae22dbc]),
        y_minus_x: FieldElement::from_limbs([0x3baf662632a4f8, 0x3cf59291b0e753, 0xf4a968ddf2ce74, 0xcddf71ab605fcd, 0xea963a72515d5c, 0x084c558e54ded6, 0xf36fa934dd604c, 0x624d4ea6a80204]),
        t2d: FieldElement::from_limbs([0x72696238ae4a76, 0xde611dbe43e8dc, 0xca9d338f42c331, 0x01aae26aec9cc7, 0xea384f728d7849, 0xba7139c9d3c252, 0x43457fa39b09b9, 0x5f5ce7ca293665]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xe5746d48354289, 0x41845b28ddc31f, 0x155d1df3429f33, 0xdde9af3633766d, 0x1ceb9c7a4f63fa, 0x4cbb540765344f, 0xb39906d09d628b, 0x3c3db01985dae9]),
        y_minus_x: FieldElement::from_limbs([0x222cafbff699bb, 0x82016f98aa7a0d, 0x893a0ebd88cf99, 0xe0c420178c9ce0, 0x879f0def7a43cf, 0xe803b896f2fbd4, 0xa4495f65ec5ccb, 0xa3dbc7f6b4857c]),
        t2d: FieldElement::from_limbs([0x7db2a7a332f311, 0x727da2eb448251, 0x0e38b2c7f6c6cb, 0x945be400294f0f, 0xebb383a1668646, 0xedeb285031b615, 0x998123e939320d, 0xd143114c17ff3e]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xf8968f94f8e7ce, 0xa72c442072e696, 0x16c9bbe1c8bafc, 0x7f5ab5e50bcd85, 0x1d8e238b634351, 0x9ecc660246ff31, 0x22fdc7e2caa24d, 0x82a5e66fdfdbb1]),
        y_minus_x: FieldElement::from_limbs([0x658eec4065f5d0, 0xc810e465c17842, 0xeece6896dd1b0b, 0x77e6d36ed85545, 0x143e8d8dc2ae19, 0x26d19b2f006d3f, 0xe6b3473a0f2860, 0x06c8ca25242868]),
        t2d: FieldElement::from_limbs([0x0f8fdb9260bb54, 0x14ccc9e4e6e038, 0xedcf0f2bc40162, 0xba0b73d9a48e7d, 0x29ebe2f90caf0c, 0x8ffa5a2cdf532a, 0x927345b1d701c1, 0x44897412858332]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xe12eb1c23c730b, 0x2d3dfb7ac9f5a7, 0xd11136fadb59ac, 0x6b9bab1d510413, 0x79b48eb0dafe93, 0x79bbb9650f2111, 0x2db4e030fd2a96, 0x2aadd45d25559a]),
        y_minus_x: FieldElement::from_limbs([0x643cecfe04c59e, 0x5cafaeed95ed1c, 0x7e5929029e086e, 0x867232d59ac45f, 0x3b6999ce3c4ee1, 0x3bdabbb74dddc4, 0xf0c11562aa991a, 0x0cffc156ec6cb6]),
        t2d: FieldElement::from_limbs([0x19562d7a3ff12f, 0x67132e59beea7f, 0xd51da3c8dbfb81, 0x9fcfdf298b13e9, 0x5715d3700bd9e7, 0x4b811b1250e94a, 0x47271d31a89898, 0xeeb2269957ed38]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x3d8b3b67b2b21c, 0x3d3c7e387e305a, 0x8b5387d8595628, 0x10330ae55d6ce6, 0xee76e80d17a2ce, 0x24a6bd5472a868, 0x89b753c7776e94, 0x5f749a78e97a1c]),
        y_minus_x: FieldElement::from_limbs([0xd85508cf1c9676, 0xf4329559a30d1e, 0xda044b5e848ec2, 0xb414de5278c971, 0x20c558b8d4f431, 0x61eaeeb515dde8, 0x055955aed6f5e0, 0x82171fac74af3e]),
        t2d: FieldElement::from_limbs([0x857e11fccd2459, 0x663171f7693d18, 0xaeb28c00954298, 0xec02b0d6857e39, 0x8e99e3b225fcce, 0x57966d2e96615b, 0xfd6f0e4193a571, 0x3ea956f7a9bf0a]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x85cc4d170c2ea2, 0x11ba08d2a0182c, 0x6a36af867147fa, 0x98892fb0b9fed7, 0x5e27ad6af86949, 0x06ca5d5e60220a, 0x98688529992751, 0xc1e9a05021c4e1]),
        y_minus_x: FieldElement::from_limbs([0xb73f9291ee704d, 0xf5166e8ddb1dd3, 0x26596cb55f7d65, 0x86dfe7fcf24b70, 0x06fb5da6a7a5fe, 0xd8cc37c0ccf9e9, 0xb7d71da5d20409, 0xaefbad3cac92ce]),
        t2d: FieldElement::from_limbs([0x512a86c79aa317, 0x5a2e22497996f7, 0xcbe8d495b55c01, 0x3634b6552dca00, 0x87fc49f046650b, 0xcd32db15c3e586, 0x8a61e64c82d3f2, 0x81f25a0f9ed4af]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xae77f5cbc01088, 0x7e8b2ecdf6bea5, 0xc369eb4a6279bd, 0x8725a98772aa28, 0x1a6aa3620eea46, 0x01331081dcbae2, 0xdbcdc6808916f6, 0x4a354a090ebadc]),
        y_minus_x: FieldElement::from_limbs([0x6d4ab8d02bb286, 0x191a3bdf327b66, 0x5c1c3d1fee631f, 0xb10749725b6014, 0x5ebcf035c6720d, 0x34e55b646b80da, 0xe5cb3ce6dd3954, 0x3496b1c6063229]),
        t2d: FieldElement::from_limbs([0x77e68684f58685, 0x5b814f0c85718a, 0x0771262eb50629, 0xc34695bcae0778, 0xd47d5176e3ac65, 0x7c1bf343e33185, 0x8dbb1cf82c6bf7, 0xe2a47fba4babca]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x539d8aa4e7ee1a, 0xe089dc4eb8c680, 0x81ec6f52602bc4, 0x67176f1b6b55d2, 0x2923654c26428e, 0x424bad9fcd7bc6, 0xbef58ac3750cd3, 0x3abd5d47f7559e]),
        y_minus_x: FieldElement::from_limbs([0xc67ec7f93ba80d, 0xce27ff01c09486, 0xc18dd2e1e5ac43, 0x4af9afe1be3122, 0xe480d4aa0ca178, 0x60c8521dfb8d09, 0x3d560289a2f22d, 0x9a2bf0c7852756]),
        t2d: FieldElement::from_limbs([0x0a9d2c6bc77c62, 0x1c87e63c50e57c, 0xa0b6393c673082, 0xdf58a17b03fb31, 0x9b8f0a5d5d7612, 0x9fea3360c33237, 0x2133d020fa990a, 0x4e7c4986d494c3]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x95d155fe710cc7, 0xbd30746bbb438f, 0xf562061b1c6fe8, 0xc91281eba065fc, 0xd46df3de616664, 0x37cde072b18eae, 0x0c4639d7522801, 0x17a1ef7047cf55]),
        y_minus_x: FieldElement::from_limbs([0x0e168883de588d, 0xdf4b6050034212, 0x7e17187dcc95bf, 0x14cfc1668a5d31, 0x322d63e5f4f4ea, 0xaf034f1fed9b86, 0x0d059cafcb9233, 0x982213ba421b47]),
        t2d: FieldElement::from_limbs([0x9f103d7deb48b5, 0x9d7d4f1cf8de59, 0x21b524139e4d40, 0xbc565c98eeb709, 0xe3ac0638782b5e, 0xb3d24fde2efae0, 0x129dd184712dfb, 0xc7676803c8355b]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xbb3506a7fb65b6, 0xab9840918d31e0, 0xed895912cae430, 0xa4a069ae7f5d65, 0x86aeedf7b478fa, 0xe1d4a624647978, 0xf420ba89a0d3f6, 0xdb791adb8f0d54]),
        y_minus_x: FieldElement::from_limbs([0x409fde4d0c82e1, 0x0324d38bbdc1f0, 0x7f68e27d92f2cd, 0x4c6734de69bef1, 0x3e4dcc98ec3b85, 0xdffc75e62796c0, 0xc2f6e0271ec037, 0xe2dc399b3dbcbd]),
        t2d: FieldElement::from_limbs([0x2f9fe339a729d8, 0xfdef7021244b0e, 0xcc9072e1bfea91, 0xbbe6d5ad0e84c9, 0xcc2ef0a47f99c5, 0x274cd819276495, 0xfa6ce229b6ff0d, 0xeca5afbb9c4dbb]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x4cfdcf9f3f33d6, 0xae2764ebe5fed1, 0xe3aa6d5082a27a, 0x0476b36048e25d, 0x388d73a1a719d9, 0x9b62b2b545afa9, 0x06eb66847b35f1, 0x15616a2db2f1ef]),
        y_minus_x: FieldElement::from_limbs([0xb259daf7425086, 0x5d538eee3d0dcf, 0x8cc72d266a9ef7, 0x4c51b76d50188e, 0x74160a0e6e52a7, 0x842227568b81b2, 0xca8be106c556f4, 0x519c10f69adb2d]),
        t2d: FieldElement::from_limbs([0x851b9678a2161f, 0xb0ac0fd449769c, 0x6e6d7e2c06d0f4, 0x88fcad189fc78e, 0x79a00505090c0c, 0x87490f87723272, 0x9ff809c212b40c, 0x49931347a97230]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x9e9ec0d34cb1cc, 0xa794a50b286d4d, 0xc97329afc7c22e, 0x968d37340fea68, 0x9f6d1e733d3a8f, 0xe1b971b5838dcf, 0xe556cfea71674b, 0xaaa89e2f1572eb]),
        y_minus_x: FieldElement::from_limbs([0x50ef1a1c853ef4, 0x980560b220b4d1, 0x2cca76c13b47fe, 0xaa20f7a3425a4e, 0x68e11f34ee3957, 0x76c76cc4067ed3, 0xe5e644481ce42b, 0x3288b6b38d2444]),
        t2d: FieldElement::from_limbs([0x336f44d0baa718, 0xc5e312f6f80031, 0x75b5919c91b5c7, 0x1124edab8a1818, 0x2e5f940f5ace2e, 0x9634e5ea80d3ca, 0x9dc85e266a8b67, 0xf0bf0ca26c5e2c]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x58f6ee85a3bfb3, 0x5957d630c47802, 0x0abebc7c08888c, 0xd841e769dea974, 0x8c00283d8d66bf, 0x6a9e86fe346547, 0x7588c4946a41f2, 0x8907ee69520d23]),
        y_minus_x: FieldElement::from_limbs([0x93975870a13c22, 0x2a468a0ba859be, 0xf29f616b081e38, 0x92c86e68808b4a, 0x636db289c9f360, 0x640e631583ebb0, 0x019081b4feb8bb, 0xa4de6e74b91028]),
        t2d: FieldElement::from_limbs([0xa74e6fa845231a, 0xeff943b0eb0c4a, 0x86c066db5b6099, 0xe71c7b22b14371, 0xd39c76831d098d, 0xba2d2fd942dd5a, 0xf17ad46bd9c27a, 0xf10bbf856b5fd5]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xb6ced21ffa83b2, 0xa529e51bea2df2, 0x50f24e4825f972, 0x1316c534da391b, 0xf57a7900a10cb4, 0x9afcb61470f38b, 0x2a6470421e6847, 0x6af958203d3e84]),
        y_minus_x: FieldElement::from_limbs([0x86c2f5c4c0eed9, 0x641b87d2d245af, 0x434f00448ce0d5, 0x94ca0b4a480489, 0x448d6c5b232f06, 0x2872205af55366, 0xd15e2273cc8458, 0x9111a36a5e560b]),
        t2d: FieldElement::from_limbs([0x122f68a8889f6e, 0xeb248f92fc8837, 0x4c4014d02a2a5b, 0x1348450c03a4a9, 0x3806c0ab37a6e8, 0xeac66c4073966c, 0x7aeb691ae9c656, 0x2fea2b586933d1]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xaa9d004105a858, 0x4ab541b9cf98d9, 0xc8ef72c0e7e28d, 0x05dfc99d686b28, 0x5245797404d08b, 0xefe33a356ea305, 0x85764e6f08dcb2, 0x09afdd8f23ba67]),
        y_minus_x: FieldElement::from_limbs([0x2a654fffc838b4, 0xd63db9c6b1ad7e, 0xbb7598f6cf14f7, 0x14f6e1e7908347, 0xe32477e4fa7e99, 0x164e27db1ef0e7, 0x55ecfc5208f204, 0x893294e1672edb]),
        t2d: FieldElement::from_limbs([0x88b11a3503ad00, 0x615212e411c9f0, 0x424c0a6a1b8afd, 0x50e2f9a50e2246, 0xf61078201fb2f2, 0x8b40ad9c0c7fbf, 0x4bac0969bad482, 0x3b57811749c46d]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x1dbd1135b4fe0d, 0x2c23d23bc5c26b, 0xfb7348b148e372, 0xac6909c06e21a3, 0x63990324bc60e1, 0xc592f675f0000a, 0xf4e67dd451dbd6, 0xd048afc3d77911]),
        y_minus_x: FieldElement::from_limbs([0x8910e331af4ff4, 0x489f31f68af095, 0x8b223c2b42ba02, 0x3a647a6e9812cc, 0x2cf8722a32cac4, 0x726e757a5e78cf, 0x1a58ac28624846, 0x839e442a8859c6]),
        t2d: FieldElement::from_limbs([0xd41bebfd36deb3, 0x41a9fe8c081b24, 0x94f9db6df264a1, 0xa3bf10ab7186ae, 0xce748c10dfa0b2, 0x91f615badbfcb3, 0x3c07451e369c7a, 0x50e39326611aec]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xd9bdb083c550c5, 0x331ac15e156df6, 0x31e13b7013cea0, 0x9cd58cec02c4c6, 0xd5f9a2c412d397, 0x592f09946922fb, 0xa9e000f2f2dbce, 0xb3f56b8b2e4408]),
        y_minus_x: FieldElement::from_limbs([0x61b765a2ecdd90, 0xb0d815a270aabc, 0xa3469f3d238ef8, 0xc68115a1d12029, 0xac246360bedeb6, 0x1357ead3ebfb15, 0x5d8cf4221e3886, 0x63a34f21271baf]),
        t2d: FieldElement::from_limbs([0x97a1fdc4871507, 0x6ae3cc561f077a, 0xb250faf9ce9001, 0xf66c636c8b87e0, 0x4031d2efef092a, 0x23c4e0cb84f625, 0xed2d8302e2cbc1, 0x18817cf88b7474]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xac2e639559e59e, 0x5be18ec13c038b, 0x60c2e441163c56, 0x6827fc9f656d0c, 0x04da6c12054443, 0x7f1a0adccfcfef, 0xca04b602ebd312, 0x6d35ba22f0cbd6]),
        y_minus_x: FieldElement::from_limbs([0x41e64c64f96d09, 0x38fa1ece4d01ff, 0x183903ff6225a2, 0xf1f002ce9dbb91, 0xd24daba918553c, 0xb7adb2a98dfd35, 0x98d64969c66e06, 0xa0bd6b81220b98]),
        t2d: FieldElement::from_limbs([0x55f12b5d85f422, 0x1f12578627d6a5, 0xb638f29b5a0a16, 0x7f1d890c99d828, 0x5f020b1a1721ca, 0xd7c87c30732f77, 0x53ac21f3e7cc2b, 0xf59b1dd85d11a7]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x256dfdef5d6394, 0x2824ed03296d4e, 0xfe1a6a3e475727, 0xfd1429835fee37, 0xd83802e18a2578, 0x2c487d405565ca, 0xf76d0cb6607e7c, 0x2b9cd65362b3e8]),
        y_minus_x: FieldElement::from_limbs([0x9365f562702547, 0x08db6659ac0862, 0x02eff4af191ad9, 0x08fa1c55a978a2, 0x62b17471a3cb11, 0xd48bb55af3c7e7, 0x132f72795710f6, 0x88fd485f447b86]),
        t2d: FieldElement::from_limbs([0x32c39a05cd0210, 0xc406ba743a106d, 0xbaa3ed36bc343b, 0x979969d46ddb9a, 0xd37cd4f5dde4d0, 0xc7e9bb3bd1ab4e, 0xc506f06125946a, 0xeb4635e586a812]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xeee8c7c611959e, 0x91597272a0265a, 0xd7bb7e99491659, 0x4d5af940f2b415, 0xf3347b34e2a0c8, 0x1ac179f3a9bf99, 0xbccb4e7486f40c, 0x33aa6d51b6ad90]),
        y_minus_x: FieldElement::from_limbs([0x88246ca2c5d19f, 0x024507f6687115, 0x7cca87757e73c4, 0xdd5ad6750092f0, 0x3380629d1664e0, 0xd31c151a8ef49f, 0xa5d72d624f4d0f, 0xdb1afbf0eae377]),
        t2d: FieldElement::from_limbs([0x325afbaab1a26a, 0x4f9ad50647ff4e, 0x473e34825b83ce, 0x8d69677ce9f8b8, 0x4188f457deb79c, 0x542fc91e870c56, 0xefc4d92c685cbf, 0x100238a61e7353]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x88a8b7c94a8008, 0x33c23ec06afcd9, 0x3e726da32a2b4d, 0xef27bf086834dc, 0xa20c310ce2fff4, 0xd3614cc1651f0a, 0x89d4d0b125bc1b, 0x04afa543fb53b2]),
        y_minus_x: FieldElement::from_limbs([0x55a958ad37e1e3, 0x4cf5b92164ee81, 0x90aa26d34aea35, 0x624a4b094660d4, 0x09c2bbeee1cdf9, 0xaf77438e96b00b, 0x501de4475e2025, 0x1390b9d7087469]),
        t2d: FieldElement::from_limbs([0xfd160364959151, 0xd9e7616b94266e, 0xe2c0fa7c6d4ae0, 0x736ff570532343, 0x462eee0cb0818b, 0x331cb5fba68df2, 0x6fb87cc95990bf, 0x75598e900275ad]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x4a7db804774d36, 0x8d5f507bbbc5d1, 0x87ec71660f629d, 0x946af4c88280c5, 0xc9b29b16b05b92, 0x2e7395ee2d2b6f, 0x24863655c51bc2, 0x76d7930d0520f8]),
        y_minus_x: FieldElement::from_limbs([0x1d4d482eeb017f, 0xbf432a7c7e06f1, 0xbfc81358e9ac28, 0x8a464fe8efc08e, 0x48030a0ff6c0e7, 0xf6dce32a395591, 0x256855714d9d22, 0x01d94cee52956e]),
        t2d: FieldElement::from_limbs([0x1535277c3f33ac, 0xf3f4c4f98d3391, 0x619f6269750990, 0x3896ef04928335, 0xbe9567b3889e80, 0x3eb2dcd8353c79, 0x32f381be46e62d, 0xa03d2a7523370e]),
    },
];

/// 4-comb radix-16 tables `[1..=8] * 2^(112*q) * B_twisted` for constant-time `mul_base` (`6,144 B`).
pub(crate) const BASE_COMB_TABLES: [[AffineNiels; 8]; 4] = [
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x6079b4dfdd4a65, 0x0c1e3ab470a1c8, 0x44d73f48e5199b, 0xd0452714141818, 0x4c74c393d5242b, 0x24080526437050, 0xd48d06c13078ca, 0x0508de14f04286]),
            y_minus_x: FieldElement::from_limbs([0x6079b4dfdd4a64, 0x0c1e3ab470a1c8, 0x44d73f48e5199b, 0xd0452714141818, 0x4c74c393d5242d, 0x24080526437050, 0xd48d06c13078ca, 0x0508de14f04286]),
            t2d: FieldElement::from_limbs([0xdf1c4564ea331a, 0x61d62834161d17, 0x3ecf13b4796719, 0xda5ff1da720e7c, 0xc217b6d342cfe6, 0xae3e60d92d1368, 0xeaafcdf0965bf0, 0x55ffa716590db7]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0xb1deddd748890d, 0x5e0419dc0126a3, 0x57c85644a0006f, 0xe0586b2942b982, 0xbe90ffe71bd87d, 0x97d2b66a37a06c, 0xa425a8c7e85856, 0xd32eeb1556504e]),
            y_minus_x: FieldElement::from_limbs([0x481880173e63f8, 0xd4b188dfe3f3c1, 0x620fb9576431cb, 0x4b9631bea116e0, 0xccbc3a21a2159f, 0xe4578ad0a93326, 0x8bbea9a0820eb2, 0xe95b306fb34e38]),
            t2d: FieldElement::from_limbs([0x4cccedba886412, 0x8f5bbc56413d08, 0x06ab49f30e9ee3, 0x9fed353e58d36d, 0xd866eb61b36077, 0xd2bf0e646f3f60, 0xb9dff1dd1a896d, 0x15e450ec97aaa9]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x18762033a8e9d1, 0xc32a67c92a4508, 0x99302174f92415, 0xe207a4f0b28b59, 0x7f4ad2d98d366a, 0x51a7aa3d395073, 0xac47968b2b0d73, 0xd5cf9c39aa5d3c]),
            y_minus_x: FieldElement::from_limbs([0x9d41f91a5d116b, 0x042c25ad3e30c5, 0xe9850767ccea45, 0xb432b740b50eda, 0x19bbfcaaffdd49, 0x008d8f2b798bca, 0xa812d3e9adc233, 0xa4ff2dad6287aa]),
            t2d: FieldElement::from_limbs([0x0b42f0ea3bafb0, 0x59870898d3885e, 0x597fcbdfc20a72, 0x3841e868634cb5, 0x086bb2c6e94f67, 0x3dcaeacd0ef7a7, 0x88d22e4bda8eaf, 0x3d0f765fc58d64]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x4640cd24f5486c, 0x75c37d65f5cb50, 0x247a55c86acefd, 0x76c40819fbe7bb, 0xf760f10d11ebe4, 0x472b52c65cfad7, 0xf81935366fbdfa, 0x6748a9bc61a84c]),
            y_minus_x: FieldElement::from_limbs([0x8f1cd1191a0316, 0x9cfd18f8d19254, 0xae252155fde116, 0xddb87c99c5381b, 0xef782a6547b941, 0x01076b162f5939, 0x9ba44fbd22151e, 0xffbdea36c5ac34]),
            t2d: FieldElement::from_limbs([0xbb6508725d44b1, 0x0ef5e475c453b6, 0xa1a27468e9cda2, 0x8ce08e1c7a2672, 0xd54dc1e0993445, 0xed1da174e2fd8f, 0xef1f2da43a0c9e, 0x45a636c2d555e9]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x7df075e2c965e5, 0x12934b40a4ba1a, 0xe893030d9580a2, 0xcef5813de24da5, 0xe75c1659252dd4, 0x382c7ed245c7da, 0xc528c2b26437d4, 0x9f6f3645321672]),
            y_minus_x: FieldElement::from_limbs([0x19db89bd7ef409, 0x5ff48a0008e158, 0x5d3f2cf040322a, 0x2fb4241189fce4, 0xfaab198facad97, 0x6f504e50f9e512, 0x2848e5a6883032, 0x3843e2cd9f1ba2]),
            t2d: FieldElement::from_limbs([0x6002863953cca9, 0x5afcbd57993475, 0xa5d022985ece8e, 0xf3589f2890ff24, 0x7ffb2336bae939, 0x4c3f255a2bcc41, 0xe3072f6f52f12a, 0x82887cdd778188]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0xf4ed5914250242, 0x4da99e182b936e, 0x9f7fc7555cba2c, 0xa42b2e2ee042a6, 0x0396f19c94814d, 0x8340337dc65c1f, 0x150b1b051e2e87, 0xe2aedd5837bfe5]),
            y_minus_x: FieldElement::from_limbs([0xfef8dfe2c86277, 0x2587d895650f9f, 0xe795d497da51f9, 0x74d59f9db65911, 0xb48cca164e3330, 0x5621fc347f5ec5, 0x60f2538088ccd4, 0xc0db712ec8c80b]),
            t2d: FieldElement::from_limbs([0xfdf77fbea6a254, 0x44229de430d86b, 0x0d46814154ab70, 0x28e3db4cf3b031, 0x089ab4e86b41de, 0xa4e68a6beef698, 0x36b7dcb625438f, 0x3eb2f8e7db8b5d]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x7ebf3afd88eef7, 0x565ce679233928, 0x376d806a48b5cb, 0x464b4935106c60, 0x67d353d479d460, 0xc88543d541d088, 0x6422dab61ce371, 0x82d57dadac808f]),
            y_minus_x: FieldElement::from_limbs([0xd59b2183c14092, 0x12ef26b6293f7d, 0x099737423927b9, 0x3f7ab668e1089a, 0x97831937f8459f, 0xaecf35323073e6, 0xde2b6edf68125c, 0xe94a2e7444a083]),
            t2d: FieldElement::from_limbs([0x8ac16bda0a22cb, 0x328b5b8baca129, 0xc4430cae21f220, 0x9825793d3719d7, 0x9f552a31229c6c, 0x2e8edb13a85eda, 0x71ec6f91f43916, 0x118fa4f210c971]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x689f0619dcc201, 0x187c515c103fee, 0x10f927acb8f602, 0x4d5b5a15b9dbc7, 0xead4362806be17, 0xfdb02d9b3b7e4e, 0x9b1b445c4765b2, 0x5660ad430f855f]),
            y_minus_x: FieldElement::from_limbs([0x518b1202c01ab8, 0x2bec9fb0f2fcef, 0xe687a6997eec94, 0x7b6721f0a71c41, 0x60b95c89f45c98, 0xa837a64ddd347e, 0x03a8d327e26ccc, 0xd1c6dd86720ee9]),
            t2d: FieldElement::from_limbs([0x179c8cf4469cff, 0x73190b924af056, 0x8d0ca1cbea098a, 0x56c9ba6e5ce710, 0x476ca9c6b879bb, 0xc4a5df9761b34d, 0x6206ec7b3f9db3, 0xda32e589bc1eb7]),
        },
    ],
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x8d97221fdaffe8, 0x1c30b27893d90e, 0x9220dd96d2fef3, 0x7241dfe563a0ac, 0xc4e9e12b043b42, 0x7c49a0c5f84d75, 0x406d42e44d6075, 0x1484c3155d3384]),
            y_minus_x: FieldElement::from_limbs([0x3c9a6ef1202160, 0x4f659469eb71c3, 0xc413705b6bffff, 0x41be911f145262, 0xc5d44628f21152, 0x7679bfa2bc2370, 0x9f023673761a0e, 0x967cbaa14c9378]),
            t2d: FieldElement::from_limbs([0x15707a2c1c6e80, 0x4c71abfbb860aa, 0xca3aaf49e9be75, 0xdb5b19340e0faa, 0x21ef3ca43f1eee, 0x15cb5c7f5c6734, 0xd15e47b8c5f644, 0xc5006afb12dfb0]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x997518370280fa, 0x7a6e4540214147, 0x8d2b7687e4df31, 0x87da0891a961d8, 0x078aa082cf8934, 0xcf4c42474b3dde, 0x02685ced203ca1, 0x954af9ad092bc3]),
            y_minus_x: FieldElement::from_limbs([0xdc63e705666ee6, 0xe044ffeb68b214, 0x500cd9765c666e, 0x76840febe11b34, 0x214d1bb6a25579, 0xb634532d1b41b4, 0xa9837375faf2d8, 0x35a215eb102072]),
            t2d: FieldElement::from_limbs([0x5bb71756ce76ff, 0xca66365e742936, 0x4340eb913ee8ea, 0xa3ac17a1b0f170, 0x768869b091943b, 0xda6f76296403ae, 0x1f03d43eccca12, 0x9e6975e97fe476]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x024f7cbb07cdac, 0x164c5f15115d46, 0xada30e2fc8c713, 0x7af41e6ee28c29, 0x6efaa79a5ad336, 0x17c85607d79e78, 0x31c06d7f779844, 0xe342dbe9a13909]),
            y_minus_x: FieldElement::from_limbs([0x86703460a16d27, 0x473e7b872889f0, 0x7c0ee8ccc78f20, 0xb7951309b0c4ad, 0x8c639abb2d4400, 0xb3e57f84321a74, 0xec6fa5737b3c16, 0x609de4cad9c33c]),
            t2d: FieldElement::from_limbs([0xbca55a8f8e8f2c, 0x940a422ffdc1ef, 0xe6305ca05015e6, 0x6749046e9aa0de, 0x8cbc4afe1ec996, 0x54e6263427e704, 0x6facef11561d50, 0xf6fe73299a2c60]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x153d13588cef7f, 0x6687d0941a8d99, 0x1f928977520433, 0x48377b51ad1ef1, 0xf673258cb98ff8, 0x0767c617772df0, 0xd6e7b6335fe4f2, 0x181474150c70b4]),
            y_minus_x: FieldElement::from_limbs([0x3af813a83fd683, 0x25ca7993b6261c, 0x907014beae1ab4, 0x6ea10f9f052ce3, 0x909380d2a4bb11, 0x6f70b6216de31e, 0x832af09a2e491d, 0xfb66546e9fbfdd]),
            t2d: FieldElement::from_limbs([0x79f8df546861fc, 0xe7080e3f9613ed, 0xf1c683fcfc744d, 0x3574b7f7e6c136, 0x7c285294068b4a, 0xb6351082babddb, 0xb759e932fd36f5, 0x8d88cedeaffa31]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x07916a49377638, 0x0f5745e2e1e91e, 0x170e93f0ed16de, 0x59f5510d18353c, 0xb78f3cc6c0a010, 0xfa24305bc46826, 0x01ec2489f97571, 0x62ca1a45054b15]),
            y_minus_x: FieldElement::from_limbs([0xb49350b8713f8a, 0x6a25de1f896891, 0x3f555bd42f29ca, 0xea0bbb957835b9, 0x0f274215661ac3, 0x0f2a0d09ffdc9c, 0x33a6c8d3c15190, 0x1e3cdc22391789]),
            t2d: FieldElement::from_limbs([0xd6c4a0d128df02, 0xaa678676c234f8, 0x7fbe277cb6e93b, 0x58171f373a46ba, 0x640a32aa16c47f, 0x52c04acd6a48cd, 0x5bd0d0652056fc, 0x0eaf807b744ffc]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x0ac9e406c9aa3a, 0xe7009ebd9cca15, 0x8e77dd1495c217, 0x8a629556ee2e4a, 0x5c25127496c819, 0x82c9748186c446, 0x82f097e7fb304c, 0x75313a4ae89049]),
            y_minus_x: FieldElement::from_limbs([0xfa4d60674bae06, 0x6f5ea079822066, 0xb1efe83342e780, 0x7d7d6416c78f6c, 0x9984d200e76ee0, 0x4138ace49a739f, 0x7edb4b632aa31b, 0x590fdd43104c12]),
            t2d: FieldElement::from_limbs([0x2ac81c23bdcdd7, 0x7ce7d8e54334e6, 0xc07b931c6ba54e, 0xc4ecf958eb4354, 0x0b974d554a7864, 0xaa390f4778b710, 0x3214686fc612d2, 0x6ed0337d5f8fbe]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x27eba9f29f706e, 0xe6308cd734e673, 0x775a526ed6002f, 0x86569ccc4c1721, 0x6ce080ec03453a, 0x187f8bb9502f73, 0xb912510bd89495, 0x3bda5bf66d3bb2]),
            y_minus_x: FieldElement::from_limbs([0x83ef20ee8bf111, 0x6b1e7005ed45a5, 0xc228a77c181f80, 0x149feed5c538e0, 0x7e2211b6ac5b1d, 0x211c8392306e1e, 0xba069bf2b0bd32, 0x164899991bd92e]),
            t2d: FieldElement::from_limbs([0x55591a5a573c2e, 0x901c1b1546ef40, 0xde38143b031cd1, 0x4676ae8e4ebbd4, 0x0b95006bda3eb1, 0x757ec8b564d255, 0x5d99fe43a09075, 0xb0b5d71e99f404]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x529938afde0bdb, 0x1c66faa997d7de, 0x2e749b9139b2d2, 0x819613e847a171, 0x38b164c1a0abe1, 0x520e783f53d0a2, 0x636df9d767fde2, 0xa4fcdf1f0306b4]),
            y_minus_x: FieldElement::from_limbs([0x0b013102973713, 0x1deb143c2e3b25, 0x2cb90c8342680e, 0x17870699ab1404, 0x79a8bde8112f6a, 0xeb23b9beab8f70, 0x476f860bed2a13, 0x68b5226061293e]),
            t2d: FieldElement::from_limbs([0x377275e22082bf, 0xdd2ae94d060e15, 0x88113d68a03715, 0x3ef25834086f7d, 0xd2b5352b62018f, 0xf337227b9e45eb, 0x1e9723ee686d16, 0x3fb07a8de13cba]),
        },
    ],
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x1bc958993530a8, 0x1d9a49d2ca5825, 0xef9657bfe310e0, 0xd8d9de61ef38f4, 0x063c9ec2277505, 0x31b74789db4cab, 0x9b98b13366c39f, 0xc6eb839057d9c2]),
            y_minus_x: FieldElement::from_limbs([0xebfa2483f600d6, 0x74124eba6c8944, 0xf42e8999e85306, 0x8e4c67673ecdf0, 0x3f933eaa87198d, 0x8e39a01d45d6ca, 0xefee49dab2a16b, 0x107262d5678e09]),
            t2d: FieldElement::from_limbs([0x9935e0ca763217, 0x5afa0df0fdbd8c, 0xe907c5466f5d19, 0x397593de53e518, 0xfaef3c9b1ee708, 0x428861aaab1475, 0x973a1830fa57e1, 0x655688592ea5d6]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x688c8ee97bcaf4, 0x87046f394d6172, 0xda536906865ce6, 0x6894a30f570cd3, 0x3900d0e6d38669, 0xe17c3af80e93ec, 0xb6c3b6702a8564, 0xcf5483c01e6e35]),
            y_minus_x: FieldElement::from_limbs([0xd08e43ea0ee4fe, 0x92052a4fde8752, 0x888a092afdeb5f, 0x146502bc80b8de, 0x5b9bb702826ed5, 0x1e284ea6f60f41, 0x621b02cad7edc6, 0xba65900ee8f1db]),
            t2d: FieldElement::from_limbs([0x7227cffbaeff28, 0x16f60d8622ced5, 0x346ddd80ab7d57, 0x3867a5ebb47544, 0xeb1559e7c2b998, 0x2e2322fc661d8c, 0x4bfb19d76317fd, 0x299122c2d6bf48]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x014328a0acb0db, 0x5c6dced6810d79, 0x3ed4827d568446, 0x9c622cb0dd7bb1, 0x24fbe056da24ce, 0x861465a80678c6, 0xa51a519bbace73, 0xfdcf3df94df8ce]),
            y_minus_x: FieldElement::from_limbs([0x1d30572a7bb173, 0x544ab7a245e279, 0xb7d1555e24377e, 0x196238a5b82c4f, 0x62a1625e2e8489, 0x9df31d35daa8f6, 0x24c149679e5f38, 0xc27786048a62a8]),
            t2d: FieldElement::from_limbs([0x39511ce542fe9e, 0xb65046f157f71c, 0x61106430198d0c, 0x81aa4dd84bca6b, 0x42e7d582b2c3d6, 0x918c655aa40d69, 0xcd99decbdf1d16, 0x9674351e66721b]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0xb56ec4ae3a404c, 0xc530f11dc48fa8, 0x4757e55a2b3df5, 0x7d8f25e1d106e3, 0x1fb67aca2fee61, 0x2b6eb9008b2abc, 0x5310d32819dd7b, 0x4fadf6e3e03c19]),
            y_minus_x: FieldElement::from_limbs([0xc04b5d90678dae, 0xe5206a2763650d, 0x4889f3756b75dc, 0x356f9b1f8f9e30, 0x13ac4155de611f, 0x7c10d5fa2bead5, 0xe39a645d8edda7, 0x9e67416225342b]),
            t2d: FieldElement::from_limbs([0x5816d766389a19, 0x8e56d50e223211, 0xcbe23d283fd52a, 0x6ba6c569322a21, 0xe438b28e277501, 0x9cba6c11d221b5, 0x537da22d18fb00, 0xb9fcbb6e261f0c]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0xc198676ff3fba4, 0xaee739019cf56d, 0xbd217d4ea9d8d6, 0x5296eb7afe3d45, 0x534bf20ecc7626, 0x37818109eb8690, 0x39ef9fd75910aa, 0x74f3a489f5fd42]),
            y_minus_x: FieldElement::from_limbs([0x8dd7f8309219f1, 0x3b8b071b1e0eb6, 0x7083aadba1b076, 0x11edb5441b8064, 0xb65eba6f86a0a2, 0x8069cc28917afc, 0x1b1895e2aca230, 0x4950f2319b9fa7]),
            t2d: FieldElement::from_limbs([0x8383aff68f67b7, 0x4393f9a9b4ac14, 0x4358d1be6ad8d3, 0xad45c34ece0ea9, 0x336eb3c2c00ec2, 0xc403be93807c59, 0x1c335424dd739c, 0xc6b9b3cc9faf8d]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x1aa2ab3f97cf74, 0x7bb99300e316a8, 0x0735ce9d1facdb, 0x374fde164332ee, 0xa44a25c2a51087, 0xcf5200f7a11d9c, 0xb98808fa048a1f, 0xbcb4385e109371]),
            y_minus_x: FieldElement::from_limbs([0x773541be7abd97, 0xbcc41182fe91cd, 0x9259410ea29c7b, 0x70e8cea6b02bae, 0x0be2345830196c, 0xd52296bb238ed8, 0xb82bf60035279d, 0x30df7340db0166]),
            t2d: FieldElement::from_limbs([0xb0ec92a42fba75, 0x9999c809d770c9, 0x6a82cea55ea717, 0xacd1e34b9c9e43, 0x1ac3009a1dc7d2, 0x517a631b4545fe, 0x7f30182c02a560, 0xc899632c19ebe7]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x54ea2a2e4dbf76, 0xa88408b32d2f68, 0xc0bc29350808be, 0x4b4cada96c1ef3, 0x95375c003c49d4, 0xc03980fffc8d4d, 0xcfa3518b88dcde, 0xfd29dc2fbfe2e1]),
            y_minus_x: FieldElement::from_limbs([0x6e3c997f7d6120, 0xbe97fa7a8a0b9d, 0xaab104a97008b9, 0x873535620a856a, 0xc36cb90c53ce15, 0xf074a1f395d041, 0xc911e46cf31d49, 0xcb128c8d499080]),
            t2d: FieldElement::from_limbs([0x905e512bed429a, 0x01b85ef297b93c, 0xb213163b869802, 0xde18d8b9a43468, 0xb483938498592f, 0x345da290bec247, 0x7beeaafd16f603, 0x8bbbc72fd17973]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0xa7e3417dd17390, 0xd52e0647f7086b, 0xbeab2e17c5e37c, 0xa4f2fe80798439, 0x5840c957a630d1, 0xf017d28993076e, 0x534d4bcd320239, 0x5a1ae496e089cd]),
            y_minus_x: FieldElement::from_limbs([0x0c602099f21a48, 0x2b53a25b2039cb, 0xd5ab9aa8def643, 0x0d9f1254299593, 0xb9c8522e3c319b, 0x9f69acdba28e7f, 0xd13de5bf36e006, 0x8c0cafb17f261f]),
            t2d: FieldElement::from_limbs([0x77cf10be22fee1, 0xbf8a0bb6f0a43e, 0x571495e7a87851, 0x65129bbf1aa506, 0x52fb45400a80f1, 0x04f23725a02dc6, 0x97459a8e6ef5b9, 0x24bb1a098d87e9]),
        },
    ],
    [
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x3ec65591d9a79f, 0x2776455d667da0, 0x846e2e093e459b, 0x36c156fdc899d5, 0xf425e3f93fd0c6, 0xe7d903452443e6, 0x235fad76692517, 0xdae0519b428400]),
            y_minus_x: FieldElement::from_limbs([0xb1689ca3611493, 0xd1a3711766e247, 0x09b441f78d29c0, 0xeaaa2b81e2ceaa, 0xdf49a7ebb1dcae, 0x96523dd35e7c39, 0xe7f029bc40ecb0, 0xd0a185ffbffb91]),
            t2d: FieldElement::from_limbs([0x35a6ad5f83271d, 0x90dbf18fb5035e, 0xf5050c042993a2, 0x3688d2c2bbffc5, 0xcd76ace3b4346d, 0x7845e65dfcab1e, 0x8c4222f94e8711, 0xf9c6797b7424e4]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x1af34c23057a26, 0x25c0bf41fcf807, 0x05bc9c72db1676, 0x1afd77e2f5fb26, 0x21fba08ce6fc1d, 0x396c5d00d714e5, 0x076c4ab668b0f7, 0xfe057c6c6bea2b]),
            y_minus_x: FieldElement::from_limbs([0xae6230a0a06ea7, 0xe6901208dc5de0, 0xe050bdc747cc15, 0xab99a524307e4f, 0x55ba89f8ff7496, 0xb04444fae13977, 0x9d1f2c4d46341d, 0x4c31948566cf3f]),
            t2d: FieldElement::from_limbs([0x30369f1311617e, 0xd70b8a9eed5aef, 0x47220509126c50, 0x99c380d09edce9, 0xf3c0ff5f577a9e, 0xa5794960985c8d, 0xe45afa5379f196, 0x3809c3b4e48633]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x7731c21eee1121, 0xe8536f60486dff, 0x0d12fcb1d41be3, 0x05e7817660dbe6, 0x8b1bfb0aa5821c, 0xb1c01ed82e7595, 0x1f11314c0a2279, 0x55f8267dc2d62a]),
            y_minus_x: FieldElement::from_limbs([0x20fd1972418fc1, 0x4ab67aeac7e841, 0x25294c0a965c52, 0xcabe7d5ae5c0cc, 0x62d267287c0f5a, 0xe915542ec6014c, 0x73995bdfae2ea7, 0x86eceed6cddf50]),
            t2d: FieldElement::from_limbs([0x36cb6b11316ce3, 0x0d390a793f87c5, 0x023ae3e7baecdb, 0x6a809aab130e3b, 0x3f432fdcea09a8, 0x4b8a742c6e242e, 0x2b46ac16ccf6ad, 0xb10882be9e50a5]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0xf5c0e46d77fcc9, 0xe985a3d72dbd7b, 0x07dd876f3fee96, 0x8e3d7e14ac092c, 0xd43a32b32d1bf1, 0x04bd425877336b, 0x91a06781f53f26, 0x6ad2b1aa8edaa0]),
            y_minus_x: FieldElement::from_limbs([0x4e6359931cb18d, 0x0883aa47a00fe5, 0xb02a79d42e72af, 0xe61647fdb6680c, 0x261c47481382c3, 0x2ce547ab0ddd38, 0x1d08b4ab0fec8e, 0xa08eabbca0dfec]),
            t2d: FieldElement::from_limbs([0x5032509681d992, 0x8349a36604d8e6, 0x9c9c013b1876e5, 0x495f10bf8f6e49, 0xac899db1f2f45a, 0x1721bf98d2c42d, 0x7d15bf7c592122, 0x48664abc109d0d]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0xd275f203d024c6, 0x5b627df7605e12, 0xdb162f621036ab, 0x5430b797233bb3, 0x89aafe21565304, 0x6d4ca03b5c5756, 0xf79fd38a1ae08c, 0x6627fd6e157f47]),
            y_minus_x: FieldElement::from_limbs([0x7fd30a32f1bf72, 0xc40dc9bea368e6, 0x2cfbdb7526f8fc, 0xa3e1ee6e26318d, 0x02a4639913ae39, 0xba42c2e77aea95, 0x1f69ea4e17d59a, 0x08423dc3ca17b9]),
            t2d: FieldElement::from_limbs([0x3f79e117cefa98, 0xf3daf20d648757, 0x7cb4a36dbe96da, 0x25c7b1da1aea75, 0x664edd9b038ec7, 0xb697ed562e5cdb, 0x86d2d3e0375834, 0x5337a8b2fee219]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x645ba5019f0c82, 0xbf1235115a935b, 0xaa73c71dd46900, 0x1273fe58c88cf7, 0xf39b56889be865, 0xc60aa37f855813, 0xd371f0f18d6229, 0xa0ea8e1e26aeb6]),
            y_minus_x: FieldElement::from_limbs([0xd16c57f602c287, 0x70223232d49f7e, 0x5c2c3b2edfb549, 0xe9996a49098993, 0x086d43517f3463, 0x1c44877513876b, 0xace32b7b648854, 0x0ca05c40707e45]),
            t2d: FieldElement::from_limbs([0x45997b08eb5b95, 0x1b0107a300f02f, 0xf8bff94cc20d75, 0x2e8a80edb82d49, 0xf6b9d4ea73cd63, 0x84b4b34655bf32, 0x4295063729277a, 0xdb8f8a7a37bb3c]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x14726883f5e1d8, 0x110224784ac5a6, 0xfd37e0585fb7ad, 0x868b57d56aef8e, 0xa7080143e1d103, 0xc000b66c03de58, 0xfcc529a0ac1434, 0x8e9cbc0023b649]),
            y_minus_x: FieldElement::from_limbs([0xa80df5096de588, 0x8566cbbd5bfd42, 0xb80c27159a22b3, 0x42f8c9f6c00eaf, 0x004843062e2faf, 0x8fcb996d7e4255, 0xe9b3d8e220e257, 0x5fd142efd377a3]),
            t2d: FieldElement::from_limbs([0x76590f5102d335, 0xaadb53a1007290, 0xa8c952be59fe69, 0xf243effcaaa1f4, 0x93189e2af0cb57, 0xbdbc075a1355c7, 0xe55103dcc35612, 0xc43ea98ca810fa]),
        },
        AffineNiels {
            y_plus_x: FieldElement::from_limbs([0x2c435f052b0185, 0xb2d64208051e8d, 0xf48ee4020ff6ac, 0x991a55f3085965, 0x0f79bffe50fca4, 0x656090438ffc9d, 0xaacd35f5fd6bd7, 0x119fa4a551ba41]),
            y_minus_x: FieldElement::from_limbs([0x337f776b479259, 0x325f7c16d561a2, 0xd766a8284da15e, 0x83c87e15e4d24b, 0x4be18fb6c58d4c, 0xa693facdd44f09, 0xab7aba76807f41, 0x687d34f600a2d0]),
            t2d: FieldElement::from_limbs([0xbc4c23f49d9385, 0x82c5f01ca269d5, 0xaede92a6a08f92, 0x929f7e0a2a8bb1, 0xeca01292e784c9, 0x6c126fca130632, 0x4a8e65003c43cd, 0x9d3facab8e6d01]),
        },
    ],
];

/// Odd multiples `[1, 3, 5, ..., 63] * 2^223 * B_twisted` for Antipa half-size verification (`6,144 B`).
pub(crate) const VERIFY_BASE_HI_ODD_TABLE: [AffineNiels; 32] = [
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xbf6d3fa7f436bc, 0x9f8f55af5415e3, 0x1adc9720876fa7, 0x77b04ccd53e66a, 0xba759f457eca37, 0xb63ee758037588, 0xc571c8820f3eae, 0x3476288eb70aeb]),
        y_minus_x: FieldElement::from_limbs([0x754e3836ecd2fb, 0xe2a5aa34d9fb49, 0xc274ee76c9fd88, 0xec0a681847a3d7, 0x83a3a467cfc172, 0xc6e9ef3459aae7, 0x6fc096b21a72db, 0x832d8cffb08cd0]),
        t2d: FieldElement::from_limbs([0x0a64770845a1d0, 0x91bb2e59f08773, 0xfad7417c05727d, 0x0e3dfc65721363, 0xde1b6e86e54960, 0xb1aa4dfd9db6eb, 0x15b79767009e82, 0x8e93c7464879f7]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x35e00ce15a4bb2, 0x9b5a8f7c8350be, 0xc190d6e2fae34c, 0x90a122a42249c7, 0xad5e31273415c6, 0x699e680b4129bb, 0x03286829cbeeb1, 0x814f5bbe1c7bc5]),
        y_minus_x: FieldElement::from_limbs([0x5bb36ab1e75fc3, 0x0cda92e23a45e4, 0xc3b73b89938d85, 0x00cbfa54d4a6fc, 0x3de1f93e365e67, 0x0b370307d60f25, 0x3e5fc15212d2a7, 0x1f18b96f649a6c]),
        t2d: FieldElement::from_limbs([0xa8cd89a503425a, 0xb7e6be881a9159, 0xc864ddc2ae37ed, 0x33c66961b2601a, 0x917a4013a40036, 0xa5d00cd183507c, 0xca36a06c99ff57, 0xf6a8d568789bee]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x40c311bf9aaf5f, 0x81dee3014025fb, 0x099f35a5a8ba61, 0x9f62d6f76ab0de, 0xcd349113112947, 0x4eab9f8138228a, 0xdc3f295b04012c, 0x1831f10554b460]),
        y_minus_x: FieldElement::from_limbs([0xb4e92c923a4dee, 0xc8b190cef04b69, 0xd552481eeabe21, 0x71620c14a0ef5e, 0xbbf8da17f6101d, 0xc09cdec6c56d06, 0xdca91afd5313f2, 0x722dce14ddf3cf]),
        t2d: FieldElement::from_limbs([0xf3be93bdaa12ed, 0xb5a26418cb8659, 0xb8642f5062006e, 0x52d35b0252b02f, 0xc9234296de1dff, 0xc333e7c43b2a98, 0xd4e5d607e6629d, 0x3a70743cfb7450]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xca5153c9dad941, 0x1c49e2b9351d9e, 0x9f4645511b2ef1, 0x61b7b9c7d8ed86, 0x80fae5d08f0c5b, 0xbd27cff9102393, 0xb75d835306fb00, 0xe500cd413db9e9]),
        y_minus_x: FieldElement::from_limbs([0x84403c6b43092b, 0xdf56e3110271a2, 0x89c2b29d93d637, 0xe3dd6eb56fdf19, 0xadfa636cfd783b, 0x5353af8a24d089, 0x482aac077d4d6b, 0xe352c94eebb9f2]),
        t2d: FieldElement::from_limbs([0xc51c7399b7fed2, 0xb15a8f1f0de51c, 0xd063c5515b80c2, 0x1c8250633fe248, 0xfb037591eb24cd, 0xd707e1a968c1e1, 0xfd9baf8a95608d, 0x04422a100dfde8]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xcf39cb463bdb33, 0x168e1b7f4408c3, 0xecc94ebfde2187, 0x87d285dbb33f95, 0x551807095576fb, 0xcd50a6be16eca7, 0xfab6147d3e1390, 0xe2888d65a6643f]),
        y_minus_x: FieldElement::from_limbs([0xc5f647548c6ba4, 0xe8d5d0dcd4ddf0, 0x1a329cd22feced, 0xd1eba7d5e479fd, 0x7aae420d831ecf, 0xe4cbbba5adba3c, 0xf3b44d5e54757d, 0x4ceb764edb8b69]),
        t2d: FieldElement::from_limbs([0x0960643892da78, 0x18faec2b01233f, 0xaaacc0b49aab9b, 0xabc63a5163fb56, 0x2fcd029de7402c, 0xc6067d02d21956, 0xbcf5407b615b5d, 0x63d22c2845049c]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x8f45931cc5066a, 0x61beccb637939e, 0xf3eadad0747365, 0x64e9182c87ce4a, 0xb19556dfae8fa6, 0xb648f4efe861f4, 0x2dd8a9e7cc019d, 0x093325faa93b4e]),
        y_minus_x: FieldElement::from_limbs([0xe0362efff311ad, 0x8f39fa334ee874, 0xf54cbf8c7854d4, 0x1039563b82a4e0, 0x392e464546bffa, 0x4eb4dfe8ab509d, 0x3c62d77321be0f, 0x337ef01f9b49bd]),
        t2d: FieldElement::from_limbs([0x4e5cb26d937c04, 0xedfa985a3c11fa, 0xc1fd5dc2891f48, 0xd2aca072ba4ddb, 0x69ffa3388df619, 0xe4fe288bc40e5a, 0x6495c77ec5be75, 0x68f87755fe5644]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xd6797c7e939e7b, 0xd4d87bafcd29db, 0x89af9ba031870e, 0x59da9209fe9dbe, 0xd9fb639c214b4b, 0x1e4ce6698632db, 0xf2f373fbe182fb, 0xa0116c8af08b38]),
        y_minus_x: FieldElement::from_limbs([0xc6a0dc21fd81c0, 0x48b204bb89faf3, 0xcb3d9efcd07ce4, 0x74978ce5769670, 0xb04332c8418420, 0x40673bafd2c138, 0xedffe16d675b50, 0x337a5192307511]),
        t2d: FieldElement::from_limbs([0x72a0477a886098, 0x9837721cd14ce3, 0x1e9f650a31d654, 0x8b750b4bffae61, 0x8b53f15bf26bb6, 0xd05eacbebb1b63, 0x02f38643fc1e8c, 0x1e5b84a9621adc]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x38f77f5f58189f, 0x4d99830158008c, 0x608db2483d4084, 0x172807821e00d3, 0x43a308f87145d5, 0x25b099721c4106, 0xfd4c903e109398, 0x12162cfd208f2b]),
        y_minus_x: FieldElement::from_limbs([0x490ee8cacb19ab, 0xb50ae6a52ec5d8, 0x0c8f0a4dcc2698, 0x1ea7b7edb71c27, 0x65171050800210, 0xa676babbdeba4b, 0xc9f22ab6f4d205, 0x67eb652c94be26]),
        t2d: FieldElement::from_limbs([0xdac940e1744958, 0x108fee495c4228, 0x3659caa10cdb15, 0x946a8e01f24f37, 0x929a04451f8dc3, 0xe56c0628ddac50, 0x9b266bc28b394c, 0x103b34224877a5]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x904c06d573c267, 0x561e73ba88f1b9, 0x0fb750c5480176, 0xa4d5ec1ffd0557, 0x603bb105a4e834, 0x9194e5b663d009, 0x6a3291f3890b89, 0x06ea76dc7a4a08]),
        y_minus_x: FieldElement::from_limbs([0x5141d7e303efa6, 0x5c48f02ec47ffd, 0x6d55d41c52bf10, 0x9d309952311e9e, 0x853629224a8245, 0x9cb19f65f40c76, 0x799477b736523c, 0xd0fbf40b6ad6a3]),
        t2d: FieldElement::from_limbs([0xac38030863ca81, 0x5694d4fa5e7ebd, 0x650d112d1f6ff1, 0x14c704bdcfe78e, 0x16767b738f4909, 0x28d501d64c6b1b, 0xd4acc79cae636f, 0x9db5f56edf7af3]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xa1f1000f004a74, 0x2b647e3639c050, 0xb01214980734be, 0x98346301f818fc, 0xbd8a0e4deb0831, 0x6046432dd92c98, 0xbaf30b30408e64, 0x7ba5c91c612fb2]),
        y_minus_x: FieldElement::from_limbs([0x818bf8e0dece1f, 0xcfcad0b5c05695, 0xf9f8bb563b85a6, 0x6a3cb6cca9cdb6, 0x4bfca4f5a01645, 0x399cc211fb32ed, 0x2c2ea7ca4d33c7, 0xe01d71693fabaa]),
        t2d: FieldElement::from_limbs([0x99feb7ea6e0a52, 0xa1f31b894fd4d4, 0x3f6135d8038daf, 0x9b3b3112c7058b, 0x1b004de6f42d49, 0xf121dd4dd7d20b, 0x6d77a5110462c4, 0x2bf06ef36b8c6c]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x4fc15dbcfd4643, 0x2c0324620c2d7e, 0x089efddf306e1f, 0xefbe17e831b61b, 0x8ddc2e8613c551, 0xe9e7a655715595, 0xd673e18dc81580, 0x8636b9ca80b243]),
        y_minus_x: FieldElement::from_limbs([0x919400c83d069f, 0x5eb8a666396913, 0x1e3398983832fb, 0xa56d9d2d75da81, 0x7a95ff508b4466, 0x3e5a34b79393a4, 0x2e932d87661f43, 0xc47d467c8813fc]),
        t2d: FieldElement::from_limbs([0xdbef60f584e8ae, 0x9b48b6d0840369, 0xb988dc961fa757, 0xbbab3bcd89aa80, 0xe5d8cde6f918cf, 0x3ba37355851106, 0x846b1f19206d95, 0xfaba4fd28a5644]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xec1ca64f2ff778, 0xd98a74f65b24f7, 0xda69c7557f8c60, 0x84a246ad994678, 0x9806d9ffb3e9bd, 0x8f04c2091a8909, 0xdc9a8816860d17, 0x7e704c17d07ebe]),
        y_minus_x: FieldElement::from_limbs([0x8b3e4a79c844c7, 0x7e24a2955385b8, 0x4e6c6ecdbcaa1e, 0x50538ba21a16bf, 0x2ca74160ea71f9, 0xe7cbda75da5d8c, 0x6c5f0010241346, 0x08f4955288fd4d]),
        t2d: FieldElement::from_limbs([0x5da5001be2c23c, 0x7e63381d000bc1, 0x0246c796ee5336, 0x58b9b769830f60, 0x61b337c792f0dc, 0xc13be7090ac9a5, 0xfdc389dfcd474c, 0x83da775c48b336]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x147f86cb806a37, 0x75ed8008684cd1, 0x3c57a20691bd03, 0x3deb850ce41573, 0xf4ec5dcf264b52, 0xbf8c6a50e1f4f8, 0x810f3e7677e431, 0xc2b94a065e72be]),
        y_minus_x: FieldElement::from_limbs([0xd6833acbb88135, 0x23c6644f8085a4, 0x1d7df4abfd2451, 0x485908892c678e, 0x80fa967357a824, 0x405f18fe7ea411, 0x37cb51158090e7, 0x7da451256d9708]),
        t2d: FieldElement::from_limbs([0x9ba87085216161, 0x63547b0476dba1, 0x2d3295fe1f346c, 0xd3438c1ec3fb65, 0xbc9408f36af8f4, 0x33fcb1fc0b49fe, 0xd3b23b7421090d, 0x96c6eede16df25]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xd115cd98342cd5, 0x9103b42969120a, 0xa88fcc18972208, 0x4ba63b7aac909f, 0xe3a81a6dec3194, 0x29d466633e12fa, 0x9cf897d2aa42d3, 0x16d6bff0da468d]),
        y_minus_x: FieldElement::from_limbs([0x0b4459b01a914d, 0x1e90d59b72c43b, 0xdec38641267043, 0xdb534846079c70, 0x8abbc0d0e79633, 0xfc65c5bf64576c, 0x5d74852df66f63, 0x75e16c9bc9475c]),
        t2d: FieldElement::from_limbs([0x132883579a30ff, 0x9293a592c26957, 0x59904ba7aae053, 0x95e2f597bdc568, 0x0a3d2d86c0dd0c, 0x717ba104c24c04, 0x427f4e0bc0bd03, 0xb13bfb2611f8c0]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xd07462216538cf, 0x84863b78154ad4, 0x793fe06810ba09, 0x47d417727f635b, 0x820a23e8982a80, 0x3619df6443fd0b, 0x9b8a342ba267d4, 0xf8ee9e0aba236b]),
        y_minus_x: FieldElement::from_limbs([0x8909f65c2b777c, 0xdda65a387cb472, 0xea5ce6370b3783, 0x1c10c82871e39e, 0xa888ed5e2c18a0, 0xb7e1e19c4477f2, 0xd7b00e077b6861, 0xf60bc5d0d1a6f6]),
        t2d: FieldElement::from_limbs([0x9fd083b2f22215, 0x25a42d38396b0a, 0xe4afe9f45a5aa6, 0xafacdbff919df8, 0xf3f89b53706784, 0x7f1e185f8f88a3, 0xfb33c39791b698, 0xbce92d3002183b]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x25803e4aaded0e, 0xc88394b7b3deb4, 0x9da97632671bee, 0x316be017c8429d, 0x21a832abd72bd3, 0x480c265093853d, 0x8faf56ce84a310, 0xd571a5f9a049a3]),
        y_minus_x: FieldElement::from_limbs([0x85aa47548dafb7, 0xa6e2f9179c754d, 0xabf08dc6549f2b, 0xbb6776a63a2c08, 0xda862b8329d10a, 0x38f0e76cf4469e, 0x8a22df9e0d18ba, 0xc9fe91cced07d5]),
        t2d: FieldElement::from_limbs([0x74b823b5196152, 0x6d2a6d1aafaa46, 0x669c46874d165d, 0x919e995f595029, 0x9159b42889b9a2, 0x93d6be5d64963c, 0xe8b1cfaac41466, 0xafc9553667529c]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x83faa566d6d7a2, 0xd86b652c6d507c, 0xe115cee87b5e30, 0x84b91921efce63, 0xd658bc13fd3b13, 0xc345eadfdbde7b, 0xb2e2094f61fe07, 0xd337dd5fed969c]),
        y_minus_x: FieldElement::from_limbs([0xe6063032a4bb6e, 0xfec55e6f06ec13, 0xb758d0875d0341, 0x151578d9ad65eb, 0x42fbc77f41962a, 0x9542b0ac758abf, 0x7224745a705261, 0x98446166cbf9a3]),
        t2d: FieldElement::from_limbs([0x17085b85c0563a, 0x1865f2b73f4554, 0xeaffc3bae2bdef, 0x8b296f0d6e6b08, 0x56d2307b7d5cc7, 0x8394ef40228531, 0x25b22cb1e80a37, 0xa27b920c8e69fe]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x7d73b5a4b0face, 0x607d170c78f0f1, 0xb9ba3748c80628, 0x9298d8995a5928, 0x24a3ad5716cc5a, 0x26a53814884821, 0x762d1301410c40, 0x43ea9c4eba76aa]),
        y_minus_x: FieldElement::from_limbs([0x158c9714434729, 0xbbfe5ad1a16b85, 0x7dac0f1ba63de0, 0x6b4074a2b3da23, 0x20c619f46fc0cd, 0xcca61236f94174, 0xe60929063da97f, 0x8d4d3639308430]),
        t2d: FieldElement::from_limbs([0xfca8d89acdfd64, 0x8aa167ad0856de, 0x06691350fdc694, 0x19b7f6a963fe4b, 0x11b7c8e944529c, 0x7ec0d6d20e55dc, 0x69193aff3dba18, 0x4d014841edafe8]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xf34f9fcd941072, 0xeb235f2b39b484, 0x0d77034d6e749b, 0x77b63395635172, 0x30d82fcfc7c275, 0x79f22e988c8335, 0xcb8c2cccbadc6c, 0x23c2b5155e4752]),
        y_minus_x: FieldElement::from_limbs([0xa39e7b9c6acf46, 0x40a31e58914d19, 0x9cff3b855970fb, 0x02c584b47d0ee7, 0x7c6ee4fecd342e, 0x50dfa503b60af6, 0x44948025b5a1ae, 0xde75456ed87294]),
        t2d: FieldElement::from_limbs([0x4739abc38a0d01, 0x88d399296ad1bf, 0x053c73a2c0c017, 0xbf2f78ea535595, 0x06ec3b73135619, 0x18b13cfd897f2b, 0x5948c4a8cc7fe1, 0xd11667c3df344a]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xcc0a3fc2d8f28b, 0xcc750915a45d17, 0x71d944eb8806a2, 0x2c1057c065395b, 0x09904bdc017da6, 0x5d2626ec36ceb7, 0x0cd2cf3c58b88f, 0x0a5ab2ba69de73]),
        y_minus_x: FieldElement::from_limbs([0x32aa025721d36c, 0x393400eb973a4a, 0xfc678b6d296edb, 0xcdf0ed71d3d50b, 0x0990cac7e455b6, 0x6ab749b90ba5fb, 0x249cb47568f63e, 0xb69d9d525129fc]),
        t2d: FieldElement::from_limbs([0x0ffef635832179, 0xb42c1bc155eda2, 0x7974ee29841c32, 0x444d8eb38d3e4c, 0x52c009810c2203, 0x44c2d89d3fbfa9, 0xdf05069859683c, 0x6ad61e98963164]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x87323d3a808ca4, 0x1e2031dfce1f70, 0x91cdb646051534, 0xc938700e1bd831, 0x9d5a02cd09c8f9, 0xad702d3e919525, 0xed495b9e1de97f, 0x6f27f9a6126396]),
        y_minus_x: FieldElement::from_limbs([0x1792b7acdecb09, 0xa546f835a8038b, 0xf704bd5fcc9f9c, 0x494c821b3d2ef6, 0x7ad073d58b2ffd, 0x9570c885c3e57c, 0xd699d22aed76dd, 0xcdb521b377361d]),
        t2d: FieldElement::from_limbs([0xbed6a186d4fc03, 0x519f303b64ccf4, 0x61e2bc9819bdb0, 0x604cf5289544d4, 0x0f5cd3076116c4, 0x2690a029112f02, 0xf730bd2f6775a7, 0x34685dc034a291]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x9651eb3e3da28a, 0x42bdbf6620e857, 0x44fe8bbcbe24da, 0x7eaf9fc92d8f6b, 0xb17a412ea5fa96, 0x31c506d7a1f909, 0x3e1e5eced1756a, 0x7478adcb6f2a6a]),
        y_minus_x: FieldElement::from_limbs([0x1eedbbcbaf2dfe, 0x737b3575e14022, 0x0ce5ab118e1f96, 0x6ad0ef72ecc308, 0x883d4cb5f81835, 0x1406ef4600ed4e, 0xa1ca73ed5e21b8, 0xeb935966542f6f]),
        t2d: FieldElement::from_limbs([0x7b58a025405753, 0xc37e7b565f3512, 0xb83935c7bd54f0, 0x6361b33699ea63, 0x2a5e8c9f950c08, 0x3cd4d228263c66, 0xc3ee5170b1c24b, 0x878a63a35d03a7]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xea52d919f9791e, 0x979e746d2c1362, 0xc7ecaf27cc0529, 0x23ffecd16dc831, 0x7552ccea81f579, 0x5f7810addb5902, 0xe30fb2b438ccfd, 0x5b27eabbc8e72d]),
        y_minus_x: FieldElement::from_limbs([0x933e0d6475dfc6, 0x0473c483d7adc6, 0x4c98a3aeb5140a, 0xe0ffe947dc7ad3, 0xc3b199c94bad38, 0xc2fd45284e409f, 0xc91bc2d7bf7bea, 0xcf792d4d2c826b]),
        t2d: FieldElement::from_limbs([0xa310f7a39d50d9, 0x52c42dda51ecf4, 0x07eeb6e781d0a2, 0x9544eb94c4ae21, 0x598054528cf861, 0x08119058df9352, 0xd7dda98bcbce23, 0xeb2496893c577c]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x9e6b7962726e8a, 0xa7bd352a44e7fa, 0x8557956f6c6108, 0x6af4c226e22afd, 0x21483462a8a059, 0x26d46755ffb6ba, 0x1767e731001421, 0xc63e2a7648c01b]),
        y_minus_x: FieldElement::from_limbs([0x7aaf4e73a9c9f5, 0xbd09dbd9722e57, 0x208281b0a9a75e, 0x1882d52ad74e04, 0xf1586fd6a0d0a7, 0xcaacc7dc5cc8c0, 0x01304365d53003, 0x829290c10f461b]),
        t2d: FieldElement::from_limbs([0xcfc524aed30dac, 0xe15082408b154a, 0x0a4b414687553e, 0x26017254df2e90, 0xd1106eb72f5384, 0xe04508c5c99c9e, 0xb032eafdad25d6, 0x8e4071ecf142ed]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xac890f0a0d0533, 0xe6e3f7cb972df7, 0x7d804dddcff366, 0x606c0f09bd126e, 0x1ae58006d1c449, 0x8455529c974ab8, 0x1acb71f7313f71, 0xe4b6796746c5fa]),
        y_minus_x: FieldElement::from_limbs([0x74d9629fe9d174, 0x7b5765b8a8a7ad, 0xdbb4f38f6e519a, 0xd7e70124bb125f, 0xe1d812c8c87308, 0xa202392fd48faf, 0xf53989ee7c4e1c, 0x9e52271bbfacf2]),
        t2d: FieldElement::from_limbs([0xf266050f8ab18e, 0xe303a3d1d40f4d, 0x67d24f6a83b732, 0x68cba8e27ca9a8, 0x14a91778d3e725, 0xe64a00ec73e18d, 0x4548189349b983, 0x3198ec9bb8d409]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x75d767cccadafd, 0x04722404399927, 0x58565e1c051acd, 0xe9299602861c44, 0xf6477d0ff2f5c3, 0x381aff1cddf45d, 0xe2dc168499856d, 0x6041dcf820d1d8]),
        y_minus_x: FieldElement::from_limbs([0xd9fcfbd95e098c, 0x3d2511e35ac3fc, 0x0c18a42747f195, 0xe3a6020e1e031c, 0xf9cf42e6cfaa31, 0x69c119a723d37f, 0x233e451bfbc31b, 0x1a71ba9bd5e325]),
        t2d: FieldElement::from_limbs([0x95bb17a88b6930, 0x1767c275ff89ce, 0xbfff71e573ed5a, 0xc3cfc0b9834128, 0xd4fae303a5c826, 0xf9d2fe6bc88b05, 0x0fb5394c129db7, 0x513b18140e643f]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xf03f403a6e9724, 0x53f699f37dd4f5, 0x8d91ce9ab53b4f, 0x946a9772668281, 0x21647d15862496, 0x64a8529a76a7bf, 0x6b01feddc4beed, 0x511d2034733d68]),
        y_minus_x: FieldElement::from_limbs([0xd5e8e0ffe3f99c, 0x369b11e5e617ba, 0x217560e13de773, 0x206a30a96f3852, 0xa77a41181cdf06, 0x723e55095bd624, 0x2faf39dea924df, 0x14e750eff73bc1]),
        t2d: FieldElement::from_limbs([0xf8c4e5c198a791, 0xcc7d529508a2fb, 0x2b4c68bb4a7733, 0x1a193cb60f2d64, 0x0424d77f4ee4ea, 0xca74876217e3a2, 0x4e8748f5f95ca5, 0x5c0c544d1c50a0]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x395e0d96fa36ac, 0x75929831878b4a, 0xa87923f4445b7d, 0xfcebf9b4f4d352, 0xf48275cead3ace, 0xef5bd1f680556c, 0x9788876e673b28, 0x416e12954b0f05]),
        y_minus_x: FieldElement::from_limbs([0x9d42cd2e9dee9a, 0x2df9ea71d79076, 0xcf21296fb1838d, 0x47895b7db3072d, 0x37d8789fb51433, 0xa1ba117d303bb4, 0xee2ee19043ab6e, 0x08068eeac31b21]),
        t2d: FieldElement::from_limbs([0xe45e9cf4448caa, 0x94d04e484fcd98, 0xde8079cc107677, 0x8c94a595ae7704, 0x915abd76c395f8, 0x06f39385a0bb8b, 0x9fc68f9219824a, 0xe210b6448ec50e]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xdeea03398b7d39, 0x0d2bce1e5b2b8d, 0xaa7db574803b76, 0x26635f7a00ed0d, 0x42377675ef1747, 0x2772f2163fc108, 0x940f1269d902f6, 0x688a457f089b93]),
        y_minus_x: FieldElement::from_limbs([0x4b1a39dc405015, 0xf5b4b69af02646, 0x950f27fbef548f, 0x760f78e9ddfff0, 0xd541ea8f1620a3, 0xc46c4a19a1ef13, 0xf9e4d31a868264, 0xa353b75601fa4b]),
        t2d: FieldElement::from_limbs([0xaabec857e3030c, 0xdcff76840ad692, 0x7b266b62deabe7, 0x9261a4b7d9d90e, 0xed4d54b69b4d7d, 0xeaaa341d5fcdda, 0x8c589d50578278, 0xb05a21343804e9]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xb62c9b52d045bc, 0x3f96962dc81e69, 0x711f8cf4d7097d, 0x8044b12b058eb3, 0xc4a43fd30678f0, 0x747beff055161b, 0xc0fa13e9acf103, 0x0a2c9e2e3308b4]),
        y_minus_x: FieldElement::from_limbs([0xb5ab051ee1ff06, 0xe99e00196956e4, 0xf628ef6eae0fe3, 0xc182dc5541701b, 0x7ebaf65f73f864, 0x35030a82d5c535, 0x45618dcc97f118, 0xcae3ae4c4e9f1f]),
        t2d: FieldElement::from_limbs([0x310be9af222fe9, 0x6e1c1f68334b12, 0x92d15cdbce344c, 0x34b011ac8c2077, 0x342165c426e8f9, 0xc18de211a18afb, 0x1840d343c3cc67, 0xd810e79e0253c9]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0xd6fedfff60a10a, 0xb51006a8ac5cc9, 0x82cf03044ebcaa, 0x2d0ea70e4a1596, 0x07ebe019be9cc5, 0x14750ce8e8d3a9, 0xeb808b6a0e85d9, 0x52381e6951be32]),
        y_minus_x: FieldElement::from_limbs([0xe993026b00b3b5, 0x7441daf6858c35, 0xdc4b313fda6611, 0x321340b0f1ff49, 0x114be8ba07161e, 0x248f4627201a8d, 0x932885ea833065, 0x982739e9b8a9cd]),
        t2d: FieldElement::from_limbs([0x6d6bf8c355d36b, 0xf5862ab1f965a8, 0xad55ff54686db0, 0x1a617ef478e3ed, 0x70e2276a6a20c6, 0xa6eee666969a70, 0x19218e8d564dc0, 0xc9d0aa014cdda9]),
    },
    AffineNiels {
        y_plus_x: FieldElement::from_limbs([0x9fe3bf4d55e2d3, 0x9b2141dae844c0, 0x18fdedc0d2f623, 0x2c7fe114c4cbf4, 0x9f3bacf6018a50, 0x8a17bd1d5fee61, 0xfa0eba9085a9ec, 0xe211c208604bf9]),
        y_minus_x: FieldElement::from_limbs([0x87810b5b648384, 0x201fafacf27f7f, 0x7e75e8abef71e1, 0xc51f02d87dd92a, 0xea45c58f669505, 0xbdd9baf5997054, 0x0c094641c25090, 0x298e7926c11ff5]),
        t2d: FieldElement::from_limbs([0x4d2ea4095769e7, 0x238b2318faec7a, 0x4f85da7d5fe25a, 0x10fd2c287cb042, 0xd8f3d314649660, 0xf4a32a113502fd, 0x6f205ba4833861, 0xe0eb1ef87222cf]),
    },
];
