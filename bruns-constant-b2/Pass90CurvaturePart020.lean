import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1490719 1492767 105336839 105336984 :=
  .leaf 1490719 2048 105336839 105336984 (by decide +kernel)
private theorem cell1 : Ranges 1492767 1494815 112314907 112315062 :=
  .leaf 1492767 2048 112314907 112315062 (by decide +kernel)
private theorem cell2 : Ranges 1494815 1496863 103352036 103352179 :=
  .leaf 1494815 2048 103352036 103352179 (by decide +kernel)
private theorem cell3 : Ranges 1496863 1498911 95165249 95165381 :=
  .leaf 1496863 2048 95165249 95165381 (by decide +kernel)
private theorem cell4 : Ranges 1498911 1500959 105701682 105701829 :=
  .leaf 1498911 2048 105701682 105701829 (by decide +kernel)
private theorem cell5 : Ranges 1500959 1503007 100418762 100418902 :=
  .leaf 1500959 2048 100418762 100418902 (by decide +kernel)
private theorem cell6 : Ranges 1503007 1505055 111612021 111612177 :=
  .leaf 1503007 2048 111612021 111612177 (by decide +kernel)
private theorem cell7 : Ranges 1505055 1507103 112048337 112048495 :=
  .leaf 1505055 2048 112048337 112048495 (by decide +kernel)
private theorem cell8 : Ranges 1507103 1509151 101786562 101786705 :=
  .leaf 1507103 2048 101786562 101786705 (by decide +kernel)
private theorem cell9 : Ranges 1509151 1511199 102248578 102248722 :=
  .leaf 1509151 2048 102248578 102248722 (by decide +kernel)
private theorem cell10 : Ranges 1511199 1513247 102703001 102703146 :=
  .leaf 1511199 2048 102703001 102703146 (by decide +kernel)
private theorem cell11 : Ranges 1513247 1515295 99625456 99625597 :=
  .leaf 1513247 2048 99625456 99625597 (by decide +kernel)
private theorem cell12 : Ranges 1515295 1517343 100775313 100775456 :=
  .leaf 1515295 2048 100775313 100775456 (by decide +kernel)
private theorem cell13 : Ranges 1517343 1519391 99122930 99123072 :=
  .leaf 1517343 2048 99122930 99123072 (by decide +kernel)
private theorem cell14 : Ranges 1519391 1521439 98172600 98172740 :=
  .leaf 1519391 2048 98172600 98172740 (by decide +kernel)
private theorem cell15 : Ranges 1521439 1523487 94425381 94425516 :=
  .leaf 1521439 2048 94425381 94425516 (by decide +kernel)
private theorem cell16 : Ranges 1523487 1525535 107453597 107453751 :=
  .leaf 1523487 2048 107453597 107453751 (by decide +kernel)
private theorem cell17 : Ranges 1525535 1527583 92565773 92565906 :=
  .leaf 1525535 2048 92565773 92565906 (by decide +kernel)
private theorem cell18 : Ranges 1527583 1529631 102745209 102745357 :=
  .leaf 1527583 2048 102745209 102745357 (by decide +kernel)
private theorem cell19 : Ranges 1529631 1531679 90719863 90719994 :=
  .leaf 1529631 2048 90719863 90719994 (by decide +kernel)
private theorem cell20 : Ranges 1531679 1533727 93253907 93254042 :=
  .leaf 1531679 2048 93253907 93254042 (by decide +kernel)
private theorem cell21 : Ranges 1533727 1535775 99913079 99913224 :=
  .leaf 1533727 2048 99913079 99913224 (by decide +kernel)
private theorem cell22 : Ranges 1535775 1537823 100359616 100359762 :=
  .leaf 1535775 2048 100359616 100359762 (by decide +kernel)
private theorem cell23 : Ranges 1537823 1539871 97370322 97370464 :=
  .leaf 1537823 2048 97370322 97370464 (by decide +kernel)
private theorem cell24 : Ranges 1539871 1541919 99864571 99864717 :=
  .leaf 1539871 2048 99864571 99864717 (by decide +kernel)
private theorem cell25 : Ranges 1541919 1543967 89386172 89386303 :=
  .leaf 1541919 2048 89386172 89386303 (by decide +kernel)
private theorem cell26 : Ranges 1543967 1546015 98687272 98687417 :=
  .leaf 1543967 2048 98687272 98687417 (by decide +kernel)
private theorem cell27 : Ranges 1546015 1548063 101160582 101160731 :=
  .leaf 1546015 2048 101160582 101160731 (by decide +kernel)
private theorem cell28 : Ranges 1548063 1550111 98206815 98206960 :=
  .leaf 1548063 2048 98206815 98206960 (by decide +kernel)
private theorem cell29 : Ranges 1550111 1552159 93914836 93914975 :=
  .leaf 1550111 2048 93914836 93914975 (by decide +kernel)
private theorem cell30 : Ranges 1552159 1554207 97727962 97728107 :=
  .leaf 1552159 2048 97727962 97728107 (by decide +kernel)
private theorem cell31 : Ranges 1554207 1556255 99499374 99499522 :=
  .leaf 1554207 2048 99499374 99499522 (by decide +kernel)
theorem curvGroup20 : Ranges 1490719 1556255 3207638604 3207643195 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
