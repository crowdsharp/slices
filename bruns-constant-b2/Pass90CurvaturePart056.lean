import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3850015 3852063 15256238 15256362 :=
  .leaf 3850015 2048 15256238 15256362 (by decide +kernel)
private theorem cell1 : Ranges 3852063 3854111 16728397 16728532 :=
  .leaf 3852063 2048 16728397 16728532 (by decide +kernel)
private theorem cell2 : Ranges 3854111 3856159 16216634 16216765 :=
  .leaf 3854111 2048 16216634 16216765 (by decide +kernel)
private theorem cell3 : Ranges 3856159 3858207 17066316 17066454 :=
  .leaf 3856159 2048 17066316 17066454 (by decide +kernel)
private theorem cell4 : Ranges 3858207 3860255 17172929 17173068 :=
  .leaf 3858207 2048 17172929 17173068 (by decide +kernel)
private theorem cell5 : Ranges 3860255 3862303 16908543 16908682 :=
  .leaf 3860255 2048 16908543 16908682 (by decide +kernel)
private theorem cell6 : Ranges 3862303 3864351 15535787 15535913 :=
  .leaf 3862303 2048 15535787 15535913 (by decide +kernel)
private theorem cell7 : Ranges 3864351 3866399 16013683 16013818 :=
  .leaf 3864351 2048 16013683 16013818 (by decide +kernel)
private theorem cell8 : Ranges 3866399 3868447 17350748 17350889 :=
  .leaf 3866399 2048 17350748 17350889 (by decide +kernel)
private theorem cell9 : Ranges 3868447 3870495 15121169 15121293 :=
  .leaf 3868447 2048 15121169 15121293 (by decide +kernel)
private theorem cell10 : Ranges 3870495 3872543 16088939 16089070 :=
  .leaf 3870495 2048 16088939 16089070 (by decide +kernel)
private theorem cell11 : Ranges 3872543 3874591 17176647 17176787 :=
  .leaf 3872543 2048 17176647 17176787 (by decide +kernel)
private theorem cell12 : Ranges 3874591 3876639 15934454 15934585 :=
  .leaf 3874591 2048 15934454 15934585 (by decide +kernel)
private theorem cell13 : Ranges 3876639 3878687 16163377 16163510 :=
  .leaf 3876639 2048 16163377 16163510 (by decide +kernel)
private theorem cell14 : Ranges 3878687 3880735 16881501 16881640 :=
  .leaf 3878687 2048 16881501 16881640 (by decide +kernel)
private theorem cell15 : Ranges 3880735 3882783 16131867 16131999 :=
  .leaf 3880735 2048 16131867 16131999 (by decide +kernel)
private theorem cell16 : Ranges 3882783 3884831 16116484 16116617 :=
  .leaf 3882783 2048 16116484 16116617 (by decide +kernel)
private theorem cell17 : Ranges 3884831 3886879 17685136 17685282 :=
  .leaf 3884831 2048 17685136 17685282 (by decide +kernel)
private theorem cell18 : Ranges 3886879 3888927 15840525 15840657 :=
  .leaf 3886879 2048 15840525 15840657 (by decide +kernel)
private theorem cell19 : Ranges 3888927 3890975 17285559 17285701 :=
  .leaf 3888927 2048 17285559 17285701 (by decide +kernel)
private theorem cell20 : Ranges 3890975 3893023 16782012 16782152 :=
  .leaf 3890975 2048 16782012 16782152 (by decide +kernel)
private theorem cell21 : Ranges 3893023 3895071 18467052 18467205 :=
  .leaf 3893023 2048 18467052 18467205 (by decide +kernel)
private theorem cell22 : Ranges 3895071 3897119 16020942 16021075 :=
  .leaf 3895071 2048 16020942 16021075 (by decide +kernel)
private theorem cell23 : Ranges 3897119 3899167 15641576 15641706 :=
  .leaf 3897119 2048 15641576 15641706 (by decide +kernel)
private theorem cell24 : Ranges 3899167 3901215 15989674 15989806 :=
  .leaf 3899167 2048 15989674 15989806 (by decide +kernel)
private theorem cell25 : Ranges 3901215 3903263 15006107 15006232 :=
  .leaf 3901215 2048 15006107 15006232 (by decide +kernel)
private theorem cell26 : Ranges 3903263 3905311 15837608 15837740 :=
  .leaf 3903263 2048 15837608 15837740 (by decide +kernel)
private theorem cell27 : Ranges 3905311 3907359 17391403 17391549 :=
  .leaf 3905311 2048 17391403 17391549 (by decide +kernel)
private theorem cell28 : Ranges 3907359 3909407 16771616 16771756 :=
  .leaf 3907359 2048 16771616 16771756 (by decide +kernel)
private theorem cell29 : Ranges 3909407 3911455 17478790 17478935 :=
  .leaf 3909407 2048 17478790 17478935 (by decide +kernel)
private theorem cell30 : Ranges 3911455 3913503 14932523 14932647 :=
  .leaf 3911455 2048 14932523 14932647 (by decide +kernel)
private theorem cell31 : Ranges 3913503 3915551 16240927 16241064 :=
  .leaf 3913503 2048 16240927 16241064 (by decide +kernel)
theorem curvGroup56 : Ranges 3850015 3915551 525235163 525239491 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
