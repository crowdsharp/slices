import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 179999 182047 5580582900 5580583064 :=
  .leaf 179999 2048 5580582900 5580583064 (by decide +kernel)
private theorem cell1 : Ranges 182047 184095 6099752432 6099752612 :=
  .leaf 182047 2048 6099752432 6099752612 (by decide +kernel)
private theorem cell2 : Ranges 184095 186143 6076128546 6076128731 :=
  .leaf 184095 2048 6076128546 6076128731 (by decide +kernel)
private theorem cell3 : Ranges 186143 188191 5554599161 5554599332 :=
  .leaf 186143 2048 5554599161 5554599332 (by decide +kernel)
private theorem cell4 : Ranges 188191 190239 5543359696 5543359869 :=
  .leaf 188191 2048 5543359696 5543359869 (by decide +kernel)
private theorem cell5 : Ranges 190239 192287 5498386108 5498386282 :=
  .leaf 190239 2048 5498386108 5498386282 (by decide +kernel)
private theorem cell6 : Ranges 192287 194335 5425102342 5425102520 :=
  .leaf 192287 2048 5425102342 5425102520 (by decide +kernel)
private theorem cell7 : Ranges 194335 196383 5101383269 5101383437 :=
  .leaf 194335 2048 5101383269 5101383437 (by decide +kernel)
private theorem cell8 : Ranges 196383 198431 5187676214 5187676389 :=
  .leaf 196383 2048 5187676214 5187676389 (by decide +kernel)
private theorem cell9 : Ranges 198431 200479 5001230199 5001230379 :=
  .leaf 198431 2048 5001230199 5001230379 (by decide +kernel)
private theorem cell10 : Ranges 200479 202527 4760277126 4760277298 :=
  .leaf 200479 2048 4760277126 4760277298 (by decide +kernel)
private theorem cell11 : Ranges 202527 204575 4702754701 4702754873 :=
  .leaf 202527 2048 4702754701 4702754873 (by decide +kernel)
private theorem cell12 : Ranges 204575 206623 4870809129 4870809311 :=
  .leaf 204575 2048 4870809129 4870809311 (by decide +kernel)
private theorem cell13 : Ranges 206623 208671 4810193661 4810193843 :=
  .leaf 206623 2048 4810193661 4810193843 (by decide +kernel)
private theorem cell14 : Ranges 208671 210719 4779831944 4779832135 :=
  .leaf 208671 2048 4779831944 4779832135 (by decide +kernel)
private theorem cell15 : Ranges 210719 212767 4215088256 4215088437 :=
  .leaf 210719 2048 4215088256 4215088437 (by decide +kernel)
private theorem cell16 : Ranges 212767 214815 4586594627 4586594827 :=
  .leaf 212767 2048 4586594627 4586594827 (by decide +kernel)
private theorem cell17 : Ranges 214815 216863 3962425503 3962425684 :=
  .leaf 214815 2048 3962425503 3962425684 (by decide +kernel)
private theorem cell18 : Ranges 216863 218911 4200707464 4200707655 :=
  .leaf 216863 2048 4200707464 4200707655 (by decide +kernel)
private theorem cell19 : Ranges 218911 220959 4429623646 4429623858 :=
  .leaf 218911 2048 4429623646 4429623858 (by decide +kernel)
private theorem cell20 : Ranges 220959 223007 4009817023 4009817228 :=
  .leaf 220959 2048 4009817023 4009817228 (by decide +kernel)
private theorem cell21 : Ranges 223007 225055 3968357368 3968357583 :=
  .leaf 223007 2048 3968357368 3968357583 (by decide +kernel)
private theorem cell22 : Ranges 225055 227103 3903467285 3903467505 :=
  .leaf 225055 2048 3903467285 3903467505 (by decide +kernel)
private theorem cell23 : Ranges 227103 229151 4025035350 4025035596 :=
  .leaf 227103 2048 4025035350 4025035596 (by decide +kernel)
private theorem cell24 : Ranges 229151 231199 4053077727 4053078004 :=
  .leaf 229151 2048 4053077727 4053078004 (by decide +kernel)
private theorem cell25 : Ranges 231199 233247 3556501433 3556501678 :=
  .leaf 231199 2048 3556501433 3556501678 (by decide +kernel)
private theorem cell26 : Ranges 233247 235295 3676083896 3676084174 :=
  .leaf 233247 2048 3676083896 3676084174 (by decide +kernel)
private theorem cell27 : Ranges 235295 237343 3419799463 3419799735 :=
  .leaf 235295 2048 3419799463 3419799735 (by decide +kernel)
private theorem cell28 : Ranges 237343 239391 3452494312 3452494609 :=
  .leaf 237343 2048 3452494312 3452494609 (by decide +kernel)
private theorem cell29 : Ranges 239391 241439 3527187068 3527187391 :=
  .leaf 239391 2048 3527187068 3527187391 (by decide +kernel)
private theorem cell30 : Ranges 241439 243487 3515435924 3515436276 :=
  .leaf 241439 2048 3515435924 3515436276 (by decide +kernel)
private theorem cell31 : Ranges 243487 245535 3481079071 3481079448 :=
  .leaf 243487 2048 3481079071 3481079448 (by decide +kernel)
theorem curvGroup0 : Ranges 179999 245535 144974842844 144974849763 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
