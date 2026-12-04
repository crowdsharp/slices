import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5553951 5555999 7440906 7441025 :=
  .leaf 5553951 2048 7440906 7441025 (by decide +kernel)
private theorem cell1 : Ranges 5555999 5558047 8435456 8435591 :=
  .leaf 5555999 2048 8435456 8435591 (by decide +kernel)
private theorem cell2 : Ranges 5558047 5560095 8304747 8304880 :=
  .leaf 5558047 2048 8304747 8304880 (by decide +kernel)
private theorem cell3 : Ranges 5560095 5562143 8735730 8735870 :=
  .leaf 5560095 2048 8735730 8735870 (by decide +kernel)
private theorem cell4 : Ranges 5562143 5564191 7607432 7607554 :=
  .leaf 5562143 2048 7607432 7607554 (by decide +kernel)
private theorem cell5 : Ranges 5564191 5566239 7976000 7976128 :=
  .leaf 5564191 2048 7976000 7976128 (by decide +kernel)
private theorem cell6 : Ranges 5566239 5568287 9091529 9091675 :=
  .leaf 5566239 2048 9091529 9091675 (by decide +kernel)
private theorem cell7 : Ranges 5568287 5570335 8462897 8463033 :=
  .leaf 5568287 2048 8462897 8463033 (by decide +kernel)
private theorem cell8 : Ranges 5570335 5572383 8954724 8954868 :=
  .leaf 5570335 2048 8954724 8954868 (by decide +kernel)
private theorem cell9 : Ranges 5572383 5574431 7767837 7767962 :=
  .leaf 5572383 2048 7767837 7767962 (by decide +kernel)
private theorem cell10 : Ranges 5574431 5576479 7948673 7948801 :=
  .leaf 5574431 2048 7948673 7948801 (by decide +kernel)
private theorem cell11 : Ranges 5576479 5578527 7198631 7198747 :=
  .leaf 5576479 2048 7198631 7198747 (by decide +kernel)
private theorem cell12 : Ranges 5578527 5580575 8681712 8681852 :=
  .leaf 5578527 2048 8681712 8681852 (by decide +kernel)
private theorem cell13 : Ranges 5580575 5582623 7994352 7994481 :=
  .leaf 5580575 2048 7994352 7994481 (by decide +kernel)
private theorem cell14 : Ranges 5582623 5584671 8484193 8484330 :=
  .leaf 5582623 2048 8484193 8484330 (by decide +kernel)
private theorem cell15 : Ranges 5584671 5586719 7983537 7983666 :=
  .leaf 5584671 2048 7983537 7983666 (by decide +kernel)
private theorem cell16 : Ranges 5586719 5588767 8410865 8411001 :=
  .leaf 5586719 2048 8410865 8411001 (by decide +kernel)
private theorem cell17 : Ranges 5588767 5590815 7168824 7168940 :=
  .leaf 5588767 2048 7168824 7168940 (by decide +kernel)
private theorem cell18 : Ranges 5590815 5592863 8461108 8461245 :=
  .leaf 5590815 2048 8461108 8461245 (by decide +kernel)
private theorem cell19 : Ranges 5592863 5594911 8702078 8702219 :=
  .leaf 5592863 2048 8702078 8702219 (by decide +kernel)
private theorem cell20 : Ranges 5594911 5596959 7955944 7956073 :=
  .leaf 5594911 2048 7955944 7956073 (by decide +kernel)
private theorem cell21 : Ranges 5596959 5599007 8073722 8073853 :=
  .leaf 5596959 2048 8073722 8073853 (by decide +kernel)
private theorem cell22 : Ranges 5599007 5601055 8130014 8130146 :=
  .leaf 5599007 2048 8130014 8130146 (by decide +kernel)
private theorem cell23 : Ranges 5601055 5603103 8124293 8124425 :=
  .leaf 5601055 2048 8124293 8124425 (by decide +kernel)
private theorem cell24 : Ranges 5603103 5605151 7196259 7196376 :=
  .leaf 5603103 2048 7196259 7196376 (by decide +kernel)
private theorem cell25 : Ranges 5605151 5607199 7990301 7990431 :=
  .leaf 5605151 2048 7990301 7990431 (by decide +kernel)
private theorem cell26 : Ranges 5607199 5609247 8722068 8722210 :=
  .leaf 5607199 2048 8722068 8722210 (by decide +kernel)
private theorem cell27 : Ranges 5609247 5611295 8470443 8470581 :=
  .leaf 5609247 2048 8470443 8470581 (by decide +kernel)
private theorem cell28 : Ranges 5611295 5613343 7912750 7912879 :=
  .leaf 5611295 2048 7912750 7912879 (by decide +kernel)
private theorem cell29 : Ranges 5613343 5615391 7539486 7539609 :=
  .leaf 5613343 2048 7539486 7539609 (by decide +kernel)
private theorem cell30 : Ranges 5615391 5617439 8208230 8208364 :=
  .leaf 5615391 2048 8208230 8208364 (by decide +kernel)
private theorem cell31 : Ranges 5617439 5619487 8202527 8202661 :=
  .leaf 5617439 2048 8202527 8202661 (by decide +kernel)
theorem curvGroup82 : Ranges 5553951 5619487 260337268 260341476 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
