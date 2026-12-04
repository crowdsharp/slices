import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1359647 1361695 126707489 126707636 :=
  .leaf 1359647 2048 126707489 126707636 (by decide +kernel)
private theorem cell1 : Ranges 1361695 1363743 123773518 123773662 :=
  .leaf 1361695 2048 123773518 123773662 (by decide +kernel)
private theorem cell2 : Ranges 1363743 1365791 125149512 125149658 :=
  .leaf 1363743 2048 125149512 125149658 (by decide +kernel)
private theorem cell3 : Ranges 1365791 1367839 122224201 122224345 :=
  .leaf 1365791 2048 122224201 122224345 (by decide +kernel)
private theorem cell4 : Ranges 1367839 1369887 127857149 127857299 :=
  .leaf 1367839 2048 127857149 127857299 (by decide +kernel)
private theorem cell5 : Ranges 1369887 1371935 119850099 119850241 :=
  .leaf 1369887 2048 119850099 119850241 (by decide +kernel)
private theorem cell6 : Ranges 1371935 1373983 116976178 116976316 :=
  .leaf 1371935 2048 116976178 116976316 (by decide +kernel)
private theorem cell7 : Ranges 1373983 1376031 126793252 126793402 :=
  .leaf 1373983 2048 126793252 126793402 (by decide +kernel)
private theorem cell8 : Ranges 1376031 1378079 129807471 129807625 :=
  .leaf 1376031 2048 129807471 129807625 (by decide +kernel)
private theorem cell9 : Ranges 1378079 1380127 126940423 126940575 :=
  .leaf 1378079 2048 126940423 126940575 (by decide +kernel)
private theorem cell10 : Ranges 1380127 1382175 127425566 127425718 :=
  .leaf 1380127 2048 127425566 127425718 (by decide +kernel)
private theorem cell11 : Ranges 1382175 1384223 107003943 107004071 :=
  .leaf 1382175 2048 107003943 107004071 (by decide +kernel)
private theorem cell12 : Ranges 1384223 1386271 127552915 127553068 :=
  .leaf 1384223 2048 127552915 127553068 (by decide +kernel)
private theorem cell13 : Ranges 1386271 1388319 116400465 116400605 :=
  .leaf 1386271 2048 116400465 116400605 (by decide +kernel)
private theorem cell14 : Ranges 1388319 1390367 116081556 116081696 :=
  .leaf 1388319 2048 116081556 116081696 (by decide +kernel)
private theorem cell15 : Ranges 1390367 1392415 116603255 116603396 :=
  .leaf 1390367 2048 116603255 116603396 (by decide +kernel)
private theorem cell16 : Ranges 1392415 1394463 123690358 123690509 :=
  .leaf 1392415 2048 123690358 123690509 (by decide +kernel)
private theorem cell17 : Ranges 1394463 1396511 120888664 120888811 :=
  .leaf 1394463 2048 120888664 120888811 (by decide +kernel)
private theorem cell18 : Ranges 1396511 1398559 136966995 136967162 :=
  .leaf 1396511 2048 136966995 136967162 (by decide +kernel)
private theorem cell19 : Ranges 1398559 1400607 123509529 123509680 :=
  .leaf 1398559 2048 123509529 123509680 (by decide +kernel)
private theorem cell20 : Ranges 1400607 1402655 110118579 110118714 :=
  .leaf 1400607 2048 110118579 110118714 (by decide +kernel)
private theorem cell21 : Ranges 1402655 1404703 111448459 111448597 :=
  .leaf 1402655 2048 111448459 111448597 (by decide +kernel)
private theorem cell22 : Ranges 1404703 1406751 110341678 110341814 :=
  .leaf 1404703 2048 110341678 110341814 (by decide +kernel)
private theorem cell23 : Ranges 1406751 1408799 120559508 120559657 :=
  .leaf 1406751 2048 120559508 120559657 (by decide +kernel)
private theorem cell24 : Ranges 1408799 1410847 117000637 117000782 :=
  .leaf 1408799 2048 117000637 117000782 (by decide +kernel)
private theorem cell25 : Ranges 1410847 1412895 125531127 125531283 :=
  .leaf 1410847 2048 125531127 125531283 (by decide +kernel)
private theorem cell26 : Ranges 1412895 1414943 101132614 101132740 :=
  .leaf 1412895 2048 101132614 101132740 (by decide +kernel)
private theorem cell27 : Ranges 1414943 1416991 106454855 106454988 :=
  .leaf 1414943 2048 106454855 106454988 (by decide +kernel)
private theorem cell28 : Ranges 1416991 1419039 109368023 109368160 :=
  .leaf 1416991 2048 109368023 109368160 (by decide +kernel)
private theorem cell29 : Ranges 1419039 1421087 115438389 115438534 :=
  .leaf 1419039 2048 115438389 115438534 (by decide +kernel)
private theorem cell30 : Ranges 1421087 1423135 108779965 108780102 :=
  .leaf 1421087 2048 108779965 108780102 (by decide +kernel)
private theorem cell31 : Ranges 1423135 1425183 121952980 121953134 :=
  .leaf 1423135 2048 121952980 121953134 (by decide +kernel)
theorem curvGroup18 : Ranges 1359647 1425183 3820329352 3820333980 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
