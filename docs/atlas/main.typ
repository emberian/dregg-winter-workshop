#import "style.typ": *
#import "p01-machine.typ": p01
#import "p02-vat-world.typ": p02
#import "p03-four-vats.typ": p03
#import "p04-refinement.typ": p04
#import "p05-substrates.typ": p05
#import "p06-c127-3pc.typ": p06
#import "p07-projection.typ": p07
#import "p08-payment.typ": p08
#import "p09-discovery-transport.typ": p09
#import "p10-pool-verifier.typ": p10
#import "p11-spine-vault.typ": p11
#import "p12-slashing.typ": p12
#import "p13-court.typ": p13
#import "p14-accounts.typ": p14
#import "p15-proofs.typ": p15
#import "p16-security.typ": p16
#import "p17-assurance.typ": p17
#import "p18-crates.typ": p18

#show: setup
#for (i, p) in (p01, p02, p03, p04, p05, p06, p07, p08, p09, p10, p11, p12, p13, p14, p15, p16, p17, p18).enumerate() {
  if i > 0 { pagebreak() }
  p
}
