#import "style.typ": *
#import "p01-system.typ": p01
#import "p02-actors.typ": p02
#import "p03-sequence.typ": p03
#import "p04-payment.typ": p04
#import "p05-slashing.typ": p05
#import "p06-court.typ": p06
#import "p07-accounts.typ": p07
#import "p08-anonpool.typ": p08
#import "p09-distribution.typ": p09
#import "p10-hfhss.typ": p10
#import "p11-proofs.typ": p11
#import "p12-security.typ": p12
#import "p13-findings.typ": p13

#show: setup
#for (i, p) in (p01, p02, p03, p04, p05, p06, p07, p08, p09, p10, p11, p12, p13).enumerate() {
  if i > 0 { pagebreak() }
  p
}
