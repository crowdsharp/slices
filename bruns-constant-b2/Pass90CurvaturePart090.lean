import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 6078239 6080287 7341546 7341685 :=
  .leaf 6078239 2048 7341546 7341685 (by decide +kernel)
private theorem cell1 : Ranges 6080287 6082335 6703417 6703544 :=
  .leaf 6080287 2048 6703417 6703544 (by decide +kernel)
private theorem cell2 : Ranges 6082335 6084383 6646429 6646555 :=
  .leaf 6082335 2048 6646429 6646555 (by decide +kernel)
private theorem cell3 : Ranges 6084383 6086431 5956825 5956938 :=
  .leaf 6084383 2048 5956825 5956938 (by decide +kernel)
private theorem cell4 : Ranges 6086431 6088479 7480964 7481106 :=
  .leaf 6086431 2048 7480964 7481106 (by decide +kernel)
private theorem cell5 : Ranges 6088479 6090527 7055199 7055333 :=
  .leaf 6088479 2048 7055199 7055333 (by decide +kernel)
private theorem cell6 : Ranges 6090527 6092575 6998078 6998211 :=
  .leaf 6090527 2048 6998078 6998211 (by decide +kernel)
private theorem cell7 : Ranges 6092575 6094623 6520491 6520615 :=
  .leaf 6092575 2048 6520491 6520615 (by decide +kernel)
private theorem cell8 : Ranges 6094623 6096671 6831574 6831704 :=
  .leaf 6094623 2048 6831574 6831704 (by decide +kernel)
private theorem cell9 : Ranges 6096671 6098719 7037441 7037575 :=
  .leaf 6096671 2048 7037441 7037575 (by decide +kernel)
private theorem cell10 : Ranges 6098719 6100767 7348036 7348176 :=
  .leaf 6098719 2048 7348036 7348176 (by decide +kernel)
private theorem cell11 : Ranges 6100767 6102815 7290889 7291028 :=
  .leaf 6100767 2048 7290889 7291028 (by decide +kernel)
private theorem cell12 : Ranges 6102815 6104863 7076565 7076700 :=
  .leaf 6102815 2048 7076565 7076700 (by decide +kernel)
private theorem cell13 : Ranges 6104863 6106911 6548243 6548368 :=
  .leaf 6104863 2048 6548243 6548368 (by decide +kernel)
private theorem cell14 : Ranges 6106911 6108959 6648776 6648903 :=
  .leaf 6106911 2048 6648776 6648903 (by decide +kernel)
private theorem cell15 : Ranges 6108959 6111007 7168001 7168138 :=
  .leaf 6108959 2048 7168001 7168138 (by decide +kernel)
private theorem cell16 : Ranges 6111007 6113055 7058884 7059019 :=
  .leaf 6111007 2048 7058884 7059019 (by decide +kernel)
private theorem cell17 : Ranges 6113055 6115103 6636312 6636439 :=
  .leaf 6113055 2048 6636312 6636439 (by decide +kernel)
private theorem cell18 : Ranges 6115103 6117151 7049996 7050131 :=
  .leaf 6115103 2048 7049996 7050131 (by decide +kernel)
private theorem cell19 : Ranges 6117151 6119199 6941194 6941327 :=
  .leaf 6117151 2048 6941194 6941327 (by decide +kernel)
private theorem cell20 : Ranges 6119199 6121247 6206703 6206822 :=
  .leaf 6119199 2048 6206703 6206822 (by decide +kernel)
private theorem cell21 : Ranges 6121247 6123295 7140958 7141095 :=
  .leaf 6121247 2048 7140958 7141095 (by decide +kernel)
private theorem cell22 : Ranges 6123295 6125343 6823861 6823992 :=
  .leaf 6123295 2048 6823861 6823992 (by decide +kernel)
private theorem cell23 : Ranges 6125343 6127391 6351126 6351248 :=
  .leaf 6125343 2048 6351126 6351248 (by decide +kernel)
private theorem cell24 : Ranges 6127391 6129439 7387786 7387928 :=
  .leaf 6127391 2048 7387786 7387928 (by decide +kernel)
private theorem cell25 : Ranges 6129439 6131487 6343239 6343361 :=
  .leaf 6129439 2048 6343239 6343361 (by decide +kernel)
private theorem cell26 : Ranges 6131487 6133535 6858854 6858986 :=
  .leaf 6131487 2048 6858854 6858986 (by decide +kernel)
private theorem cell27 : Ranges 6133535 6135583 6698695 6698824 :=
  .leaf 6133535 2048 6698695 6698824 (by decide +kernel)
private theorem cell28 : Ranges 6135583 6137631 6746462 6746592 :=
  .leaf 6135583 2048 6746462 6746592 (by decide +kernel)
private theorem cell29 : Ranges 6137631 6139679 6846059 6846191 :=
  .leaf 6137631 2048 6846059 6846191 (by decide +kernel)
private theorem cell30 : Ranges 6139679 6141727 7101002 7101139 :=
  .leaf 6139679 2048 7101002 7101139 (by decide +kernel)
private theorem cell31 : Ranges 6141727 6143775 6733845 6733975 :=
  .leaf 6141727 2048 6733845 6733975 (by decide +kernel)
theorem curvGroup90 : Ranges 6078239 6143775 219577450 219581648 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
