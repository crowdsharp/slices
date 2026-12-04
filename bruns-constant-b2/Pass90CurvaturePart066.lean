import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4505375 4507423 12483659 12483795 :=
  .leaf 4505375 2048 12483659 12483795 (by decide +kernel)
private theorem cell1 : Ranges 4507423 4509471 11641263 11641389 :=
  .leaf 4507423 2048 11641263 11641389 (by decide +kernel)
private theorem cell2 : Ranges 4509471 4511519 11723556 11723683 :=
  .leaf 4509471 2048 11723556 11723683 (by decide +kernel)
private theorem cell3 : Ranges 4511519 4513567 11344914 11345038 :=
  .leaf 4511519 2048 11344914 11345038 (by decide +kernel)
private theorem cell4 : Ranges 4513567 4515615 12349180 12349314 :=
  .leaf 4513567 2048 12349180 12349314 (by decide +kernel)
private theorem cell5 : Ranges 4515615 4517663 11786364 11786493 :=
  .leaf 4515615 2048 11786364 11786493 (by decide +kernel)
private theorem cell6 : Ranges 4517663 4519711 12604284 12604422 :=
  .leaf 4517663 2048 12604284 12604422 (by decide +kernel)
private theorem cell7 : Ranges 4519711 4521759 12133965 12134098 :=
  .leaf 4519711 2048 12133965 12134098 (by decide +kernel)
private theorem cell8 : Ranges 4521759 4523807 11848138 11848267 :=
  .leaf 4521759 2048 11848138 11848267 (by decide +kernel)
private theorem cell9 : Ranges 4523807 4525855 11654317 11654444 :=
  .leaf 4523807 2048 11654317 11654444 (by decide +kernel)
private theorem cell10 : Ranges 4525855 4527903 12561599 12561738 :=
  .leaf 4525855 2048 12561599 12561738 (by decide +kernel)
private theorem cell11 : Ranges 4527903 4529951 12459294 12459431 :=
  .leaf 4527903 2048 12459294 12459431 (by decide +kernel)
private theorem cell12 : Ranges 4529951 4531999 12265630 12265767 :=
  .leaf 4529951 2048 12265630 12265767 (by decide +kernel)
private theorem cell13 : Ranges 4531999 4534047 11797827 11797956 :=
  .leaf 4531999 2048 11797827 11797956 (by decide +kernel)
private theorem cell14 : Ranges 4534047 4536095 11605194 11605321 :=
  .leaf 4534047 2048 11605194 11605321 (by decide +kernel)
private theorem cell15 : Ranges 4536095 4538143 11504220 11504346 :=
  .leaf 4536095 2048 11504220 11504346 (by decide +kernel)
private theorem cell16 : Ranges 4538143 4540191 12680095 12680234 :=
  .leaf 4538143 2048 12680095 12680234 (by decide +kernel)
private theorem cell17 : Ranges 4540191 4542239 11940499 11940632 :=
  .leaf 4540191 2048 11940499 11940632 (by decide +kernel)
private theorem cell18 : Ranges 4542239 4544287 11839375 11839505 :=
  .leaf 4542239 2048 11839375 11839505 (by decide +kernel)
private theorem cell19 : Ranges 4544287 4546335 13012291 13012434 :=
  .leaf 4544287 2048 13012291 13012434 (by decide +kernel)
private theorem cell20 : Ranges 4546335 4548383 12001434 12001567 :=
  .leaf 4546335 2048 12001434 12001567 (by decide +kernel)
private theorem cell21 : Ranges 4548383 4550431 11445806 11445933 :=
  .leaf 4548383 2048 11445806 11445933 (by decide +kernel)
private theorem cell22 : Ranges 4550431 4552479 11980916 11981049 :=
  .leaf 4550431 2048 11980916 11981049 (by decide +kernel)
private theorem cell23 : Ranges 4552479 4554527 13150022 13150167 :=
  .leaf 4552479 2048 13150022 13150167 (by decide +kernel)
private theorem cell24 : Ranges 4554527 4556575 12595572 12595712 :=
  .leaf 4554527 2048 12595572 12595712 (by decide +kernel)
private theorem cell25 : Ranges 4556575 4558623 10955311 10955432 :=
  .leaf 4556575 2048 10955311 10955432 (by decide +kernel)
private theorem cell26 : Ranges 4558623 4560671 11398338 11398464 :=
  .leaf 4558623 2048 11398338 11398464 (by decide +kernel)
private theorem cell27 : Ranges 4560671 4562719 12834802 12834945 :=
  .leaf 4560671 2048 12834802 12834945 (by decide +kernel)
private theorem cell28 : Ranges 4562719 4564767 13366114 13366262 :=
  .leaf 4562719 2048 13366114 13366262 (by decide +kernel)
private theorem cell29 : Ranges 4564767 4566815 11730527 11730658 :=
  .leaf 4564767 2048 11730527 11730658 (by decide +kernel)
private theorem cell30 : Ranges 4566815 4568863 13253258 13253406 :=
  .leaf 4566815 2048 13253258 13253406 (by decide +kernel)
private theorem cell31 : Ranges 4568863 4570911 11800701 11800832 :=
  .leaf 4568863 2048 11800701 11800832 (by decide +kernel)
theorem curvGroup66 : Ranges 4505375 4570911 387748465 387752734 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
