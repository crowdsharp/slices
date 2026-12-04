import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5619487 5621535 7768606 7768733 :=
  .leaf 5619487 2048 7768606 7768733 (by decide +kernel)
private theorem cell1 : Ranges 5621535 5623583 7885391 7885520 :=
  .leaf 5621535 2048 7885391 7885520 (by decide +kernel)
private theorem cell2 : Ranges 5623583 5625631 7513838 7513961 :=
  .leaf 5623583 2048 7513838 7513961 (by decide +kernel)
private theorem cell3 : Ranges 5625631 5627679 8485400 8485539 :=
  .leaf 5625631 2048 8485400 8485539 (by decide +kernel)
private theorem cell4 : Ranges 5627679 5629727 7808755 7808883 :=
  .leaf 5627679 2048 7808755 7808883 (by decide +kernel)
private theorem cell5 : Ranges 5629727 5631775 8778653 8778797 :=
  .leaf 5629727 2048 8778653 8778797 (by decide +kernel)
private theorem cell6 : Ranges 5631775 5633823 7797890 7798018 :=
  .leaf 5631775 2048 7797890 7798018 (by decide +kernel)
private theorem cell7 : Ranges 5633823 5635871 8462298 8462437 :=
  .leaf 5633823 2048 8462298 8462437 (by decide +kernel)
private theorem cell8 : Ranges 5635871 5637919 7848152 7848281 :=
  .leaf 5635871 2048 7848152 7848281 (by decide +kernel)
private theorem cell9 : Ranges 5637919 5639967 7356547 7356668 :=
  .leaf 5637919 2048 7356547 7356668 (by decide +kernel)
private theorem cell10 : Ranges 5639967 5642015 7473118 7473241 :=
  .leaf 5639967 2048 7473118 7473241 (by decide +kernel)
private theorem cell11 : Ranges 5642015 5644063 7892964 7893094 :=
  .leaf 5642015 2048 7892964 7893094 (by decide +kernel)
private theorem cell12 : Ranges 5644063 5646111 7827001 7827130 :=
  .leaf 5644063 2048 7827001 7827130 (by decide +kernel)
private theorem cell13 : Ranges 5646111 5648159 8185226 8185361 :=
  .leaf 5646111 2048 8185226 8185361 (by decide +kernel)
private theorem cell14 : Ranges 5648159 5650207 7573821 7573946 :=
  .leaf 5648159 2048 7573821 7573946 (by decide +kernel)
private theorem cell15 : Ranges 5650207 5652255 8477093 8477233 :=
  .leaf 5650207 2048 8477093 8477233 (by decide +kernel)
private theorem cell16 : Ranges 5652255 5654303 7502995 7503119 :=
  .leaf 5652255 2048 7502995 7503119 (by decide +kernel)
private theorem cell17 : Ranges 5654303 5656351 8042355 8042488 :=
  .leaf 5654303 2048 8042355 8042488 (by decide +kernel)
private theorem cell18 : Ranges 5656351 5658399 7311621 7311742 :=
  .leaf 5656351 2048 7311621 7311742 (by decide +kernel)
private theorem cell19 : Ranges 5658399 5660447 8091846 8091980 :=
  .leaf 5658399 2048 8091846 8091980 (by decide +kernel)
private theorem cell20 : Ranges 5660447 5662495 8207017 8207153 :=
  .leaf 5660447 2048 8207017 8207153 (by decide +kernel)
private theorem cell21 : Ranges 5662495 5664543 8261791 8261928 :=
  .leaf 5662495 2048 8261791 8261928 (by decide +kernel)
private theorem cell22 : Ranges 5664543 5666591 7412340 7412463 :=
  .leaf 5664543 2048 7412340 7412463 (by decide +kernel)
private theorem cell23 : Ranges 5666591 5668639 7768706 7768835 :=
  .leaf 5666591 2048 7768706 7768835 (by decide +kernel)
private theorem cell24 : Ranges 5668639 5670687 7823514 7823644 :=
  .leaf 5668639 2048 7823514 7823644 (by decide +kernel)
private theorem cell25 : Ranges 5670687 5672735 8179073 8179209 :=
  .leaf 5670687 2048 8179073 8179209 (by decide +kernel)
private theorem cell26 : Ranges 5672735 5674783 7272254 7272375 :=
  .leaf 5672735 2048 7272254 7272375 (by decide +kernel)
private theorem cell27 : Ranges 5674783 5676831 8168341 8168477 :=
  .leaf 5674783 2048 8168341 8168477 (by decide +kernel)
private theorem cell28 : Ranges 5676831 5678879 7862731 7862862 :=
  .leaf 5676831 2048 7862731 7862862 (by decide +kernel)
private theorem cell29 : Ranges 5678879 5680927 7737329 7737458 :=
  .leaf 5678879 2048 7737329 7737458 (by decide +kernel)
private theorem cell30 : Ranges 5680927 5682975 7492230 7492355 :=
  .leaf 5680927 2048 7492230 7492355 (by decide +kernel)
private theorem cell31 : Ranges 5682975 5685023 8146113 8146249 :=
  .leaf 5682975 2048 8146113 8146249 (by decide +kernel)
theorem curvGroup83 : Ranges 5619487 5685023 252415009 252419179 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
