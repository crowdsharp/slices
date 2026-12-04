import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1228575 1230623 149818158 149818302 :=
  .leaf 1228575 2048 149818158 149818302 (by decide +kernel)
private theorem cell1 : Ranges 1230623 1232671 152471076 152471224 :=
  .leaf 1230623 2048 152471076 152471224 (by decide +kernel)
private theorem cell2 : Ranges 1232671 1234719 130287669 130287797 :=
  .leaf 1232671 2048 130287669 130287797 (by decide +kernel)
private theorem cell3 : Ranges 1234719 1236767 145349455 145349597 :=
  .leaf 1234719 2048 145349455 145349597 (by decide +kernel)
private theorem cell4 : Ranges 1236767 1238815 154142732 154142886 :=
  .leaf 1236767 2048 154142732 154142886 (by decide +kernel)
private theorem cell5 : Ranges 1238815 1240863 152648304 152648456 :=
  .leaf 1238815 2048 152648304 152648456 (by decide +kernel)
private theorem cell6 : Ranges 1240863 1242911 140946454 140946593 :=
  .leaf 1240863 2048 140946454 140946593 (by decide +kernel)
private theorem cell7 : Ranges 1242911 1244959 155783285 155783439 :=
  .leaf 1242911 2048 155783285 155783439 (by decide +kernel)
private theorem cell8 : Ranges 1244959 1247007 148195449 148195596 :=
  .leaf 1244959 2048 148195449 148195596 (by decide +kernel)
private theorem cell9 : Ranges 1247007 1249055 155851106 155851262 :=
  .leaf 1247007 2048 155851106 155851262 (by decide +kernel)
private theorem cell10 : Ranges 1249055 1251103 150339169 150339320 :=
  .leaf 1249055 2048 150339169 150339320 (by decide +kernel)
private theorem cell11 : Ranges 1251103 1253151 136791483 136791621 :=
  .leaf 1251103 2048 136791483 136791621 (by decide +kernel)
private theorem cell12 : Ranges 1253151 1255199 150405770 150405921 :=
  .leaf 1253151 2048 150405770 150405921 (by decide +kernel)
private theorem cell13 : Ranges 1255199 1257247 146961854 146962002 :=
  .leaf 1255199 2048 146961854 146962002 (by decide +kernel)
private theorem cell14 : Ranges 1257247 1259295 156486894 156487052 :=
  .leaf 1257247 2048 156486894 156487052 (by decide +kernel)
private theorem cell15 : Ranges 1259295 1261343 140116237 140116380 :=
  .leaf 1259295 2048 140116237 140116380 (by decide +kernel)
private theorem cell16 : Ranges 1261343 1263391 146622187 146622335 :=
  .leaf 1261343 2048 146622187 146622335 (by decide +kernel)
private theorem cell17 : Ranges 1263391 1265439 138286143 138286283 :=
  .leaf 1263391 2048 138286143 138286283 (by decide +kernel)
private theorem cell18 : Ranges 1265439 1267487 155617494 155617652 :=
  .leaf 1265439 2048 155617494 155617652 (by decide +kernel)
private theorem cell19 : Ranges 1267487 1269535 145316996 145317144 :=
  .leaf 1267487 2048 145316996 145317144 (by decide +kernel)
private theorem cell20 : Ranges 1269535 1271583 147813026 147813178 :=
  .leaf 1269535 2048 147813026 147813178 (by decide +kernel)
private theorem cell21 : Ranges 1271583 1273631 143474314 143474462 :=
  .leaf 1271583 2048 143474314 143474462 (by decide +kernel)
private theorem cell22 : Ranges 1273631 1275679 124565305 124565433 :=
  .leaf 1273631 2048 124565305 124565433 (by decide +kernel)
private theorem cell23 : Ranges 1275679 1277727 140693458 140693603 :=
  .leaf 1275679 2048 140693458 140693603 (by decide +kernel)
private theorem cell24 : Ranges 1277727 1279775 143163055 143163205 :=
  .leaf 1277727 2048 143163055 143163205 (by decide +kernel)
private theorem cell25 : Ranges 1279775 1281823 139840973 139841119 :=
  .leaf 1279775 2048 139840973 139841119 (by decide +kernel)
private theorem cell26 : Ranges 1281823 1283871 139441829 139441974 :=
  .leaf 1281823 2048 139441829 139441974 (by decide +kernel)
private theorem cell27 : Ranges 1283871 1285919 143804540 143804691 :=
  .leaf 1283871 2048 143804540 143804691 (by decide +kernel)
private theorem cell28 : Ranges 1285919 1287967 144338584 144338737 :=
  .leaf 1285919 2048 144338584 144338737 (by decide +kernel)
private theorem cell29 : Ranges 1287967 1290015 143925964 143926116 :=
  .leaf 1287967 2048 143925964 143926116 (by decide +kernel)
private theorem cell30 : Ranges 1290015 1292063 126393762 126393895 :=
  .leaf 1290015 2048 126393762 126393895 (by decide +kernel)
private theorem cell31 : Ranges 1292063 1294111 139282174 139282321 :=
  .leaf 1292063 2048 139282174 139282321 (by decide +kernel)
theorem curvGroup16 : Ranges 1228575 1294111 4629174899 4629179596 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
