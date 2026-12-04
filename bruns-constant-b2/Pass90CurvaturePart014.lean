import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1097503 1099551 179557885 179558047 :=
  .leaf 1097503 2048 179557885 179558047 (by decide +kernel)
private theorem cell1 : Ranges 1099551 1101599 189173992 189174155 :=
  .leaf 1099551 2048 189173992 189174155 (by decide +kernel)
private theorem cell2 : Ranges 1101599 1103647 198701004 198701177 :=
  .leaf 1101599 2048 198701004 198701177 (by decide +kernel)
private theorem cell3 : Ranges 1103647 1105695 192919575 192919740 :=
  .leaf 1103647 2048 192919575 192919740 (by decide +kernel)
private theorem cell4 : Ranges 1105695 1107743 178372822 178372977 :=
  .leaf 1105695 2048 178372822 178372977 (by decide +kernel)
private theorem cell5 : Ranges 1107743 1109791 197944900 197945080 :=
  .leaf 1107743 2048 197944900 197945080 (by decide +kernel)
private theorem cell6 : Ranges 1109791 1111839 194735056 194735227 :=
  .leaf 1109791 2048 194735056 194735227 (by decide +kernel)
private theorem cell7 : Ranges 1111839 1113887 189076002 189076169 :=
  .leaf 1111839 2048 189076002 189076169 (by decide +kernel)
private theorem cell8 : Ranges 1113887 1115935 188409487 188409651 :=
  .leaf 1113887 2048 188409487 188409651 (by decide +kernel)
private theorem cell9 : Ranges 1115935 1117983 177809120 177809272 :=
  .leaf 1115935 2048 177809120 177809272 (by decide +kernel)
private theorem cell10 : Ranges 1117983 1120031 164845721 164845861 :=
  .leaf 1117983 2048 164845721 164845861 (by decide +kernel)
private theorem cell11 : Ranges 1120031 1122079 185295107 185295271 :=
  .leaf 1120031 2048 185295107 185295271 (by decide +kernel)
private theorem cell12 : Ranges 1122079 1124127 174788551 174788705 :=
  .leaf 1122079 2048 174788551 174788705 (by decide +kernel)
private theorem cell13 : Ranges 1124127 1126175 169311859 169312004 :=
  .leaf 1124127 2048 169311859 169312004 (by decide +kernel)
private theorem cell14 : Ranges 1126175 1128223 182192398 182192558 :=
  .leaf 1126175 2048 182192398 182192558 (by decide +kernel)
private theorem cell15 : Ranges 1128223 1130271 186462960 186463119 :=
  .leaf 1128223 2048 186462960 186463119 (by decide +kernel)
private theorem cell16 : Ranges 1130271 1132319 180968649 180968805 :=
  .leaf 1130271 2048 180968649 180968805 (by decide +kernel)
private theorem cell17 : Ranges 1132319 1134367 186411404 186411569 :=
  .leaf 1132319 2048 186411404 186411569 (by decide +kernel)
private theorem cell18 : Ranges 1134367 1136415 183367601 183367760 :=
  .leaf 1134367 2048 183367601 183367760 (by decide +kernel)
private theorem cell19 : Ranges 1136415 1138463 165925292 165925444 :=
  .leaf 1136415 2048 165925292 165925444 (by decide +kernel)
private theorem cell20 : Ranges 1138463 1140511 171359847 171359995 :=
  .leaf 1138463 2048 171359847 171359995 (by decide +kernel)
private theorem cell21 : Ranges 1140511 1142559 173185459 173185614 :=
  .leaf 1140511 2048 173185459 173185614 (by decide +kernel)
private theorem cell22 : Ranges 1142559 1144607 171409124 171409275 :=
  .leaf 1142559 2048 171409124 171409275 (by decide +kernel)
private theorem cell23 : Ranges 1144607 1146655 155437455 155437595 :=
  .leaf 1144607 2048 155437455 155437595 (by decide +kernel)
private theorem cell24 : Ranges 1146655 1148703 178588420 178588581 :=
  .leaf 1146655 2048 178588420 178588581 (by decide +kernel)
private theorem cell25 : Ranges 1148703 1150751 177962207 177962367 :=
  .leaf 1148703 2048 177962207 177962367 (by decide +kernel)
private theorem cell26 : Ranges 1150751 1152799 176217003 176217154 :=
  .leaf 1150751 2048 176217003 176217154 (by decide +kernel)
private theorem cell27 : Ranges 1152799 1154847 166265177 166265323 :=
  .leaf 1152799 2048 166265177 166265323 (by decide +kernel)
private theorem cell28 : Ranges 1154847 1156895 180877386 180877549 :=
  .leaf 1154847 2048 180877386 180877549 (by decide +kernel)
private theorem cell29 : Ranges 1156895 1158943 177961197 177961358 :=
  .leaf 1156895 2048 177961197 177961358 (by decide +kernel)
private theorem cell30 : Ranges 1158943 1160991 164627246 164627390 :=
  .leaf 1158943 2048 164627246 164627390 (by decide +kernel)
private theorem cell31 : Ranges 1160991 1163039 191811893 191812063 :=
  .leaf 1160991 2048 191811893 191812063 (by decide +kernel)
theorem curvGroup14 : Ranges 1097503 1163039 5751971799 5751976855 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
