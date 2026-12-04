import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3260191 3262239 23010652 23010788 :=
  .leaf 3260191 2048 23010652 23010788 (by decide +kernel)
private theorem cell1 : Ranges 3262239 3264287 22982941 22983077 :=
  .leaf 3262239 2048 22982941 22983077 (by decide +kernel)
private theorem cell2 : Ranges 3264287 3266335 23799339 23799480 :=
  .leaf 3264287 2048 23799339 23799480 (by decide +kernel)
private theorem cell3 : Ranges 3266335 3268383 23266349 23266487 :=
  .leaf 3266335 2048 23266349 23266487 (by decide +kernel)
private theorem cell4 : Ranges 3268383 3270431 22397186 22397319 :=
  .leaf 3268383 2048 22397186 22397319 (by decide +kernel)
private theorem cell5 : Ranges 3270431 3272479 22370946 22371079 :=
  .leaf 3270431 2048 22370946 22371079 (by decide +kernel)
private theorem cell6 : Ranges 3272479 3274527 22512619 22512753 :=
  .leaf 3272479 2048 22512619 22512753 (by decide +kernel)
private theorem cell7 : Ranges 3274527 3276575 24667666 24667813 :=
  .leaf 3274527 2048 24667666 24667813 (by decide +kernel)
private theorem cell8 : Ranges 3276575 3278623 25141932 25142083 :=
  .leaf 3276575 2048 25141932 25142083 (by decide +kernel)
private theorem cell9 : Ranges 3278623 3280671 20926836 20926961 :=
  .leaf 3278623 2048 20926836 20926961 (by decide +kernel)
private theorem cell10 : Ranges 3280671 3282719 20903272 20903397 :=
  .leaf 3280671 2048 20903272 20903397 (by decide +kernel)
private theorem cell11 : Ranges 3282719 3284767 24052755 24052900 :=
  .leaf 3282719 2048 24052755 24052900 (by decide +kernel)
private theorem cell12 : Ranges 3284767 3286815 22355375 22355509 :=
  .leaf 3284767 2048 22355375 22355509 (by decide +kernel)
private theorem cell13 : Ranges 3286815 3288863 23329529 23329669 :=
  .leaf 3286815 2048 23329529 23329669 (by decide +kernel)
private theorem cell14 : Ranges 3288863 3290911 24134413 24134558 :=
  .leaf 3288863 2048 24134413 24134558 (by decide +kernel)
private theorem cell15 : Ranges 3290911 3292959 21945721 21945853 :=
  .leaf 3290911 2048 21945721 21945853 (by decide +kernel)
private theorem cell16 : Ranges 3292959 3295007 21753427 21753558 :=
  .leaf 3292959 2048 21753427 21753558 (by decide +kernel)
private theorem cell17 : Ranges 3295007 3297055 21728450 21728581 :=
  .leaf 3295007 2048 21728450 21728581 (by decide +kernel)
private theorem cell18 : Ranges 3297055 3299103 22864215 22864353 :=
  .leaf 3297055 2048 22864215 22864353 (by decide +kernel)
private theorem cell19 : Ranges 3299103 3301151 20189011 20189133 :=
  .leaf 3299103 2048 20189011 20189133 (by decide +kernel)
private theorem cell20 : Ranges 3301151 3303199 21157552 21157680 :=
  .leaf 3301151 2048 21157552 21157680 (by decide +kernel)
private theorem cell21 : Ranges 3303199 3305247 23279111 23279253 :=
  .leaf 3303199 2048 23279111 23279253 (by decide +kernel)
private theorem cell22 : Ranges 3305247 3307295 23417674 23417816 :=
  .leaf 3305247 2048 23417674 23417816 (by decide +kernel)
private theorem cell23 : Ranges 3307295 3309343 23224914 23225056 :=
  .leaf 3307295 2048 23224914 23225056 (by decide +kernel)
private theorem cell24 : Ranges 3309343 3311391 22047533 22047667 :=
  .leaf 3309343 2048 22047533 22047667 (by decide +kernel)
private theorem cell25 : Ranges 3311391 3313439 23501200 23501343 :=
  .leaf 3311391 2048 23501200 23501343 (by decide +kernel)
private theorem cell26 : Ranges 3313439 3315487 22980881 22981021 :=
  .leaf 3313439 2048 22980881 22981021 (by decide +kernel)
private theorem cell27 : Ranges 3315487 3317535 21479167 21479298 :=
  .leaf 3315487 2048 21479167 21479298 (by decide +kernel)
private theorem cell28 : Ranges 3317535 3319583 21454387 21454518 :=
  .leaf 3317535 2048 21454387 21454518 (by decide +kernel)
private theorem cell29 : Ranges 3319583 3321631 21756397 21756530 :=
  .leaf 3319583 2048 21756397 21756530 (by decide +kernel)
private theorem cell30 : Ranges 3321631 3323679 21896043 21896177 :=
  .leaf 3321631 2048 21896043 21896177 (by decide +kernel)
private theorem cell31 : Ranges 3323679 3325727 23665586 23665731 :=
  .leaf 3323679 2048 23665586 23665731 (by decide +kernel)
theorem curvGroup47 : Ranges 3260191 3325727 724193079 724197441 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
