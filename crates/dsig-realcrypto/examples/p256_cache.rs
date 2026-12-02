//! Regenerate the compiled descriptor images from canonical, pin-verified dCBOR.
use dsig_field::keccak::turboshake256;
use dsig_piop::{PiopDescriptor, ir::DCBOR_PIN_DOMAIN};
use dsig_realcrypto::pinned::Pinned;

fn main() {
    let out = std::env::args_os().nth(1).expect("output directory");
    for id in [Pinned::P256EcdsaALinked, Pinned::P256EcdsaAShared] {
        let (bytes, hash) = id.artifact();
        let pin =
            core::array::from_fn(|i| u8::from_str_radix(&hash[2 * i..2 * i + 2], 16).unwrap());
        let image = PiopDescriptor::from_canonical_dcbor(bytes, &pin)
            .unwrap()
            .cache_bytes();
        let mut digest = [0; 32];
        turboshake256(&image, DCBOR_PIN_DOMAIN, &mut digest);
        let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
        println!("{} {} {}", id.name(), image.len(), hex);
        std::fs::write(
            std::path::Path::new(&out).join(format!("{}.ir", id.name())),
            image,
        )
        .unwrap();
    }
}
