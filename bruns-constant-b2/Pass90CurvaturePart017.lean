import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1294111 1296159 132255057 132255197 :=
  .leaf 1294111 2048 132255057 132255197 (by decide +kernel)
private theorem cell1 : Ranges 1296159 1298207 141294001 141294154 :=
  .leaf 1296159 2048 141294001 141294154 (by decide +kernel)
private theorem cell2 : Ranges 1298207 1300255 128657846 128657985 :=
  .leaf 1298207 2048 128657846 128657985 (by decide +kernel)
private theorem cell3 : Ranges 1300255 1302303 141400153 141400304 :=
  .leaf 1300255 2048 141400153 141400304 (by decide +kernel)
private theorem cell4 : Ranges 1302303 1304351 139115514 139115663 :=
  .leaf 1302303 2048 139115514 139115663 (by decide +kernel)
private theorem cell5 : Ranges 1304351 1306399 128465068 128465206 :=
  .leaf 1304351 2048 128465068 128465206 (by decide +kernel)
private theorem cell6 : Ranges 1306399 1308447 126253603 126253740 :=
  .leaf 1306399 2048 126253603 126253740 (by decide +kernel)
private theorem cell7 : Ranges 1308447 1310495 144390748 144390904 :=
  .leaf 1308447 2048 144390748 144390904 (by decide +kernel)
private theorem cell8 : Ranges 1310495 1312543 131980440 131980583 :=
  .leaf 1310495 2048 131980440 131980583 (by decide +kernel)
private theorem cell9 : Ranges 1312543 1314591 131592056 131592201 :=
  .leaf 1312543 2048 131592056 131592201 (by decide +kernel)
private theorem cell10 : Ranges 1314591 1316639 125701596 125701733 :=
  .leaf 1314591 2048 125701596 125701733 (by decide +kernel)
private theorem cell11 : Ranges 1316639 1318687 133589663 133589812 :=
  .leaf 1316639 2048 133589663 133589812 (by decide +kernel)
private theorem cell12 : Ranges 1318687 1320735 126825677 126825818 :=
  .leaf 1318687 2048 126825677 126825818 (by decide +kernel)
private theorem cell13 : Ranges 1320735 1322783 151001404 151001571 :=
  .leaf 1320735 2048 151001404 151001571 (by decide +kernel)
private theorem cell14 : Ranges 1322783 1324831 133342954 133343102 :=
  .leaf 1322783 2048 133342954 133343102 (by decide +kernel)
private theorem cell15 : Ranges 1324831 1326879 131137826 131137974 :=
  .leaf 1324831 2048 131137826 131137974 (by decide +kernel)
private theorem cell16 : Ranges 1326879 1328927 127152717 127152858 :=
  .leaf 1326879 2048 127152717 127152858 (by decide +kernel)
private theorem cell17 : Ranges 1328927 1330975 119603042 119603175 :=
  .leaf 1328927 2048 119603042 119603175 (by decide +kernel)
private theorem cell18 : Ranges 1330975 1333023 135402658 135402810 :=
  .leaf 1330975 2048 135402658 135402810 (by decide +kernel)
private theorem cell19 : Ranges 1333023 1335071 122504874 122505011 :=
  .leaf 1333023 2048 122504874 122505011 (by decide +kernel)
private theorem cell20 : Ranges 1335071 1337119 131063863 131064010 :=
  .leaf 1335071 2048 131063863 131064010 (by decide +kernel)
private theorem cell21 : Ranges 1337119 1339167 131578473 131578622 :=
  .leaf 1337119 2048 131578473 131578622 (by decide +kernel)
private theorem cell22 : Ranges 1339167 1341215 133866795 133866946 :=
  .leaf 1339167 2048 133866795 133866946 (by decide +kernel)
private theorem cell23 : Ranges 1341215 1343263 130837182 130837330 :=
  .leaf 1341215 2048 130837182 130837330 (by decide +kernel)
private theorem cell24 : Ranges 1343263 1345311 126943058 126943202 :=
  .leaf 1343263 2048 126943058 126943202 (by decide +kernel)
private theorem cell25 : Ranges 1345311 1347359 120427230 120427367 :=
  .leaf 1345311 2048 120427230 120427367 (by decide +kernel)
private theorem cell26 : Ranges 1347359 1349407 124470948 124471090 :=
  .leaf 1347359 2048 124470948 124471090 (by decide +kernel)
private theorem cell27 : Ranges 1349407 1351455 125852721 125852866 :=
  .leaf 1349407 2048 125852721 125852866 (by decide +kernel)
private theorem cell28 : Ranges 1351455 1353503 122896445 122896586 :=
  .leaf 1351455 2048 122896445 122896586 (by decide +kernel)
private theorem cell29 : Ranges 1353503 1355551 124290337 124290480 :=
  .leaf 1353503 2048 124290337 124290480 (by decide +kernel)
private theorem cell30 : Ranges 1355551 1357599 125696487 125696632 :=
  .leaf 1355551 2048 125696487 125696632 (by decide +kernel)
private theorem cell31 : Ranges 1357599 1359647 124467570 124467715 :=
  .leaf 1357599 2048 124467570 124467715 (by decide +kernel)
theorem curvGroup17 : Ranges 1294111 1359647 4174058006 4174062647 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
