import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1425183 1427231 121623285 121623439 :=
  .leaf 1425183 2048 121623285 121623439 (by decide +kernel)
private theorem cell1 : Ranges 1427231 1429279 108699715 108699853 :=
  .leaf 1427231 2048 108699715 108699853 (by decide +kernel)
private theorem cell2 : Ranges 1429279 1431327 118618016 118618167 :=
  .leaf 1429279 2048 118618016 118618167 (by decide +kernel)
private theorem cell3 : Ranges 1431327 1433375 119088134 119088286 :=
  .leaf 1431327 2048 119088134 119088286 (by decide +kernel)
private theorem cell4 : Ranges 1433375 1435423 120330446 120330600 :=
  .leaf 1433375 2048 120330446 120330600 (by decide +kernel)
private theorem cell5 : Ranges 1435423 1437471 113779680 113779826 :=
  .leaf 1435423 2048 113779680 113779826 (by decide +kernel)
private theorem cell6 : Ranges 1437471 1439519 115032218 115032367 :=
  .leaf 1437471 2048 115032218 115032367 (by decide +kernel)
private theorem cell7 : Ranges 1439519 1441567 108522981 108523121 :=
  .leaf 1439519 2048 108522981 108523121 (by decide +kernel)
private theorem cell8 : Ranges 1441567 1443615 109787929 109788071 :=
  .leaf 1441567 2048 109787929 109788071 (by decide +kernel)
private theorem cell9 : Ranges 1443615 1445663 108722930 108723071 :=
  .leaf 1443615 2048 108722930 108723071 (by decide +kernel)
private theorem cell10 : Ranges 1445663 1447711 117673513 117673666 :=
  .leaf 1445663 2048 117673513 117673666 (by decide +kernel)
private theorem cell11 : Ranges 1447711 1449759 105086986 105087123 :=
  .leaf 1447711 2048 105086986 105087123 (by decide +kernel)
private theorem cell12 : Ranges 1449759 1451807 111705584 111705730 :=
  .leaf 1449759 2048 111705584 111705730 (by decide +kernel)
private theorem cell13 : Ranges 1451807 1453855 106830851 106830991 :=
  .leaf 1451807 2048 106830851 106830991 (by decide +kernel)
private theorem cell14 : Ranges 1453855 1455903 124056585 124056748 :=
  .leaf 1453855 2048 124056585 124056748 (by decide +kernel)
private theorem cell15 : Ranges 1455903 1457951 102478088 102478223 :=
  .leaf 1455903 2048 102478088 102478223 (by decide +kernel)
private theorem cell16 : Ranges 1457951 1459999 102970578 102970714 :=
  .leaf 1457951 2048 102970578 102970714 (by decide +kernel)
private theorem cell17 : Ranges 1459999 1462047 118552588 118552745 :=
  .leaf 1459999 2048 118552588 118552745 (by decide +kernel)
private theorem cell18 : Ranges 1462047 1464095 107707936 107708079 :=
  .leaf 1462047 2048 107707936 107708079 (by decide +kernel)
private theorem cell19 : Ranges 1464095 1466143 114184112 114184264 :=
  .leaf 1464095 2048 114184112 114184264 (by decide +kernel)
private theorem cell20 : Ranges 1466143 1468191 100413530 100413664 :=
  .leaf 1466143 2048 100413530 100413664 (by decide +kernel)
private theorem cell21 : Ranges 1468191 1470239 106119886 106120028 :=
  .leaf 1468191 2048 106119886 106120028 (by decide +kernel)
private theorem cell22 : Ranges 1470239 1472287 104350072 104350212 :=
  .leaf 1470239 2048 104350072 104350212 (by decide +kernel)
private theorem cell23 : Ranges 1472287 1474335 113006210 113006362 :=
  .leaf 1472287 2048 113006210 113006362 (by decide +kernel)
private theorem cell24 : Ranges 1474335 1476383 93430844 93430970 :=
  .leaf 1474335 2048 93430844 93430970 (by decide +kernel)
private theorem cell25 : Ranges 1476383 1478431 116863052 116863211 :=
  .leaf 1476383 2048 116863052 116863211 (by decide +kernel)
private theorem cell26 : Ranges 1478431 1480479 108449557 108449704 :=
  .leaf 1478431 2048 108449557 108449704 (by decide +kernel)
private theorem cell27 : Ranges 1480479 1482527 108169828 108169975 :=
  .leaf 1480479 2048 108169828 108169975 (by decide +kernel)
private theorem cell28 : Ranges 1482527 1484575 112292418 112292571 :=
  .leaf 1482527 2048 112292418 112292571 (by decide +kernel)
private theorem cell29 : Ranges 1484575 1486623 95895354 95895485 :=
  .leaf 1484575 2048 95895354 95895485 (by decide +kernel)
private theorem cell30 : Ranges 1486623 1488671 103690879 103691021 :=
  .leaf 1486623 2048 103690879 103691021 (by decide +kernel)
private theorem cell31 : Ranges 1488671 1490719 115078183 115078341 :=
  .leaf 1488671 2048 115078183 115078341 (by decide +kernel)
theorem curvGroup19 : Ranges 1425183 1490719 3533211968 3533216628 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
