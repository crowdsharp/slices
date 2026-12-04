import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3522335 3524383 18452268 18452395 :=
  .leaf 3522335 2048 18452268 18452395 (by decide +kernel)
private theorem cell1 : Ranges 3524383 3526431 19164007 19164138 :=
  .leaf 3524383 2048 19164007 19164138 (by decide +kernel)
private theorem cell2 : Ranges 3526431 3528479 19142058 19142189 :=
  .leaf 3526431 2048 19142058 19142189 (by decide +kernel)
private theorem cell3 : Ranges 3528479 3530527 17954634 17954757 :=
  .leaf 3528479 2048 17954634 17954757 (by decide +kernel)
private theorem cell4 : Ranges 3530527 3532575 21143485 21143630 :=
  .leaf 3530527 2048 21143485 21143630 (by decide +kernel)
private theorem cell5 : Ranges 3532575 3534623 20100846 20100984 :=
  .leaf 3532575 2048 20100846 20100984 (by decide +kernel)
private theorem cell6 : Ranges 3534623 3536671 20515850 20515991 :=
  .leaf 3534623 2048 20515850 20515991 (by decide +kernel)
private theorem cell7 : Ranges 3536671 3538719 18168064 18168189 :=
  .leaf 3536671 2048 18168064 18168189 (by decide +kernel)
private theorem cell8 : Ranges 3538719 3540767 19309299 19309432 :=
  .leaf 3538719 2048 19309299 19309432 (by decide +kernel)
private theorem cell9 : Ranges 3540767 3542815 18563242 18563370 :=
  .leaf 3540767 2048 18563242 18563370 (by decide +kernel)
private theorem cell10 : Ranges 3542815 3544863 18688774 18688904 :=
  .leaf 3542815 2048 18688774 18688904 (by decide +kernel)
private theorem cell11 : Ranges 3544863 3546911 21128828 21128974 :=
  .leaf 3544863 2048 21128828 21128974 (by decide +kernel)
private theorem cell12 : Ranges 3546911 3548959 19805165 19805302 :=
  .leaf 3546911 2048 19805165 19805302 (by decide +kernel)
private theorem cell13 : Ranges 3548959 3551007 18627952 18628081 :=
  .leaf 3548959 2048 18627952 18628081 (by decide +kernel)
private theorem cell14 : Ranges 3551007 3553055 19473197 19473333 :=
  .leaf 3551007 2048 19473197 19473333 (by decide +kernel)
private theorem cell15 : Ranges 3553055 3555103 19307873 19308009 :=
  .leaf 3553055 2048 19307873 19308009 (by decide +kernel)
private theorem cell16 : Ranges 3555103 3557151 20151456 20151596 :=
  .leaf 3555103 2048 20151456 20151596 (by decide +kernel)
private theorem cell17 : Ranges 3557151 3559199 19267046 19267180 :=
  .leaf 3557151 2048 19267046 19267180 (by decide +kernel)
private theorem cell18 : Ranges 3559199 3561247 20108626 20108766 :=
  .leaf 3559199 2048 20108626 20108766 (by decide +kernel)
private theorem cell19 : Ranges 3561247 3563295 18507940 18508069 :=
  .leaf 3561247 2048 18507940 18508069 (by decide +kernel)
private theorem cell20 : Ranges 3563295 3565343 20924721 20924867 :=
  .leaf 3563295 2048 20924721 20924867 (by decide +kernel)
private theorem cell21 : Ranges 3565343 3567391 19327446 19327582 :=
  .leaf 3565343 2048 19327446 19327582 (by decide +kernel)
private theorem cell22 : Ranges 3567391 3569439 19736414 19736552 :=
  .leaf 3567391 2048 19736414 19736552 (by decide +kernel)
private theorem cell23 : Ranges 3569439 3571487 20572080 20572224 :=
  .leaf 3569439 2048 20572080 20572224 (by decide +kernel)
private theorem cell24 : Ranges 3571487 3573535 17980970 17981096 :=
  .leaf 3571487 2048 17980970 17981096 (by decide +kernel)
private theorem cell25 : Ranges 3573535 3575583 17962017 17962143 :=
  .leaf 3573535 2048 17962017 17962143 (by decide +kernel)
private theorem cell26 : Ranges 3575583 3577631 19652171 19652309 :=
  .leaf 3575583 2048 19652171 19652309 (by decide +kernel)
private theorem cell27 : Ranges 3577631 3579679 18350637 18350766 :=
  .leaf 3577631 2048 18350637 18350766 (by decide +kernel)
private theorem cell28 : Ranges 3579679 3581727 19183246 19183382 :=
  .leaf 3579679 2048 19183246 19183382 (by decide +kernel)
private theorem cell29 : Ranges 3581727 3583775 19021264 19021398 :=
  .leaf 3581727 2048 19021264 19021398 (by decide +kernel)
private theorem cell30 : Ranges 3583775 3585823 19710204 19710343 :=
  .leaf 3583775 2048 19710204 19710343 (by decide +kernel)
private theorem cell31 : Ranges 3585823 3587871 21246325 21246476 :=
  .leaf 3585823 2048 21246325 21246476 (by decide +kernel)
theorem curvGroup51 : Ranges 3522335 3587871 621248105 621252427 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
