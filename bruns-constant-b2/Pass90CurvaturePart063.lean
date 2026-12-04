import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4308767 4310815 12966226 12966356 :=
  .leaf 4308767 2048 12966226 12966356 (by decide +kernel)
private theorem cell1 : Ranges 4310815 4312863 14460529 14460673 :=
  .leaf 4310815 2048 14460529 14460673 (by decide +kernel)
private theorem cell2 : Ranges 4312863 4314911 12542005 12542131 :=
  .leaf 4312863 2048 12542005 12542131 (by decide +kernel)
private theorem cell3 : Ranges 4314911 4316959 13232188 13232323 :=
  .leaf 4314911 2048 13232188 13232323 (by decide +kernel)
private theorem cell4 : Ranges 4316959 4319007 14723067 14723215 :=
  .leaf 4316959 2048 14723067 14723215 (by decide +kernel)
private theorem cell5 : Ranges 4319007 4321055 13209030 13209162 :=
  .leaf 4319007 2048 13209030 13209162 (by decide +kernel)
private theorem cell6 : Ranges 4321055 4323103 11597559 11597675 :=
  .leaf 4321055 2048 11597559 11597675 (by decide +kernel)
private theorem cell7 : Ranges 4323103 4325151 12686162 12686292 :=
  .leaf 4323103 2048 12686162 12686292 (by decide +kernel)
private theorem cell8 : Ranges 4325151 4327199 15069996 15070149 :=
  .leaf 4325151 2048 15069996 15070149 (by decide +kernel)
private theorem cell9 : Ranges 4327199 4329247 14059275 14059419 :=
  .leaf 4327199 2048 14059275 14059419 (by decide +kernel)
private theorem cell10 : Ranges 4329247 4331295 12353424 12353548 :=
  .leaf 4329247 2048 12353424 12353548 (by decide +kernel)
private theorem cell11 : Ranges 4331295 4333343 13935106 13935248 :=
  .leaf 4331295 2048 13935106 13935248 (by decide +kernel)
private theorem cell12 : Ranges 4333343 4335391 11933840 11933961 :=
  .leaf 4333343 2048 11933840 11933961 (by decide +kernel)
private theorem cell13 : Ranges 4335391 4337439 14705051 14705200 :=
  .leaf 4335391 2048 14705051 14705200 (by decide +kernel)
private theorem cell14 : Ranges 4337439 4339487 12806229 12806360 :=
  .leaf 4337439 2048 12806229 12806360 (by decide +kernel)
private theorem cell15 : Ranges 4339487 4341535 13985359 13985500 :=
  .leaf 4339487 2048 13985359 13985500 (by decide +kernel)
private theorem cell16 : Ranges 4341535 4343583 12288154 12288280 :=
  .leaf 4341535 2048 12288154 12288280 (by decide +kernel)
private theorem cell17 : Ranges 4343583 4345631 12970570 12970702 :=
  .leaf 4343583 2048 12970570 12970702 (by decide +kernel)
private theorem cell18 : Ranges 4345631 4347679 12662212 12662340 :=
  .leaf 4345631 2048 12662212 12662340 (by decide +kernel)
private theorem cell19 : Ranges 4347679 4349727 13343111 13343248 :=
  .leaf 4347679 2048 13343111 13343248 (by decide +kernel)
private theorem cell20 : Ranges 4349727 4351775 13133644 13133778 :=
  .leaf 4349727 2048 13133644 13133778 (by decide +kernel)
private theorem cell21 : Ranges 4351775 4353823 13516339 13516476 :=
  .leaf 4351775 2048 13516339 13516476 (by decide +kernel)
private theorem cell22 : Ranges 4353823 4355871 12223587 12223712 :=
  .leaf 4353823 2048 12223587 12223712 (by decide +kernel)
private theorem cell23 : Ranges 4355871 4357919 13197770 13197906 :=
  .leaf 4355871 2048 13197770 13197906 (by decide +kernel)
private theorem cell24 : Ranges 4357919 4359967 12300349 12300474 :=
  .leaf 4357919 2048 12300349 12300474 (by decide +kernel)
private theorem cell25 : Ranges 4359967 4362015 12879711 12879843 :=
  .leaf 4359967 2048 12879711 12879843 (by decide +kernel)
private theorem cell26 : Ranges 4362015 4364063 14047247 14047392 :=
  .leaf 4362015 2048 14047247 14047392 (by decide +kernel)
private theorem cell27 : Ranges 4364063 4366111 12170023 12170148 :=
  .leaf 4364063 2048 12170023 12170148 (by decide +kernel)
private theorem cell28 : Ranges 4366111 4368159 13041986 13042119 :=
  .leaf 4366111 2048 13041986 13042119 (by decide +kernel)
private theorem cell29 : Ranges 4368159 4370207 13520656 13520795 :=
  .leaf 4368159 2048 13520656 13520795 (by decide +kernel)
private theorem cell30 : Ranges 4370207 4372255 13214602 13214739 :=
  .leaf 4370207 2048 13214602 13214739 (by decide +kernel)
private theorem cell31 : Ranges 4372255 4374303 15355156 15355314 :=
  .leaf 4372255 2048 15355156 15355314 (by decide +kernel)
theorem curvGroup63 : Ranges 4308767 4374303 424130163 424134478 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
