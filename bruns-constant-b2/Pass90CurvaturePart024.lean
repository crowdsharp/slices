import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1752863 1754911 77949705 77949850 :=
  .leaf 1752863 2048 77949705 77949850 (by decide +kernel)
private theorem cell1 : Ranges 1754911 1756959 73485169 73485306 :=
  .leaf 1754911 2048 73485169 73485306 (by decide +kernel)
private theorem cell2 : Ranges 1756959 1759007 72791413 72791551 :=
  .leaf 1756959 2048 72791413 72791551 (by decide +kernel)
private theorem cell3 : Ranges 1759007 1761055 66225626 66225750 :=
  .leaf 1759007 2048 66225626 66225750 (by decide +kernel)
private theorem cell4 : Ranges 1761055 1763103 68747737 68747866 :=
  .leaf 1761055 2048 68747737 68747866 (by decide +kernel)
private theorem cell5 : Ranges 1763103 1765151 79768019 79768170 :=
  .leaf 1763103 2048 79768019 79768170 (by decide +kernel)
private theorem cell6 : Ranges 1765151 1767199 72164343 72164479 :=
  .leaf 1765151 2048 72164343 72164479 (by decide +kernel)
private theorem cell7 : Ranges 1767199 1769247 79425151 79425301 :=
  .leaf 1767199 2048 79425151 79425301 (by decide +kernel)
private theorem cell8 : Ranges 1769247 1771295 73967621 73967761 :=
  .leaf 1769247 2048 73967621 73967761 (by decide +kernel)
private theorem cell9 : Ranges 1771295 1773343 70645260 70645394 :=
  .leaf 1771295 2048 70645260 70645394 (by decide +kernel)
private theorem cell10 : Ranges 1773343 1775391 78918330 78918481 :=
  .leaf 1773343 2048 78918330 78918481 (by decide +kernel)
private theorem cell11 : Ranges 1775391 1777439 73498384 73498525 :=
  .leaf 1775391 2048 73498384 73498525 (by decide +kernel)
private theorem cell12 : Ranges 1777439 1779487 79100201 79100352 :=
  .leaf 1777439 2048 79100201 79100352 (by decide +kernel)
private theorem cell13 : Ranges 1779487 1781535 75795834 75795979 :=
  .leaf 1779487 2048 75795834 75795979 (by decide +kernel)
private theorem cell14 : Ranges 1781535 1783583 77195646 77195795 :=
  .leaf 1781535 2048 77195646 77195795 (by decide +kernel)
private theorem cell15 : Ranges 1783583 1785631 70786214 70786350 :=
  .leaf 1783583 2048 70786214 70786350 (by decide +kernel)
private theorem cell16 : Ranges 1785631 1787679 75827393 75827539 :=
  .leaf 1785631 2048 75827393 75827539 (by decide +kernel)
private theorem cell17 : Ranges 1787679 1789727 66857559 66857688 :=
  .leaf 1787679 2048 66857559 66857688 (by decide +kernel)
private theorem cell18 : Ranges 1789727 1791775 76022141 76022290 :=
  .leaf 1789727 2048 76022141 76022290 (by decide +kernel)
private theorem cell19 : Ranges 1791775 1793823 74316765 74316911 :=
  .leaf 1791775 2048 74316765 74316911 (by decide +kernel)
private theorem cell20 : Ranges 1793823 1795871 77244696 77244846 :=
  .leaf 1793823 2048 77244696 77244846 (by decide +kernel)
private theorem cell21 : Ranges 1795871 1797919 66805647 66805777 :=
  .leaf 1795871 2048 66805647 66805777 (by decide +kernel)
private theorem cell22 : Ranges 1797919 1799967 80000171 80000332 :=
  .leaf 1797919 2048 80000171 80000332 (by decide +kernel)
private theorem cell23 : Ranges 1799967 1802015 72664868 72665010 :=
  .leaf 1799967 2048 72664868 72665010 (by decide +kernel)
private theorem cell24 : Ranges 1802015 1804063 68425345 68425479 :=
  .leaf 1802015 2048 68425345 68425479 (by decide +kernel)
private theorem cell25 : Ranges 1804063 1806111 74901964 74902113 :=
  .leaf 1804063 2048 74901964 74902113 (by decide +kernel)
private theorem cell26 : Ranges 1806111 1808159 77288922 77289074 :=
  .leaf 1806111 2048 77288922 77289074 (by decide +kernel)
private theorem cell27 : Ranges 1808159 1810207 73063755 73063900 :=
  .leaf 1808159 2048 73063755 73063900 (by decide +kernel)
private theorem cell28 : Ranges 1810207 1812255 70383422 70383565 :=
  .leaf 1810207 2048 70383422 70383565 (by decide +kernel)
private theorem cell29 : Ranges 1812255 1814303 69728863 69729005 :=
  .leaf 1812255 2048 69728863 69729005 (by decide +kernel)
private theorem cell30 : Ranges 1814303 1816351 76641130 76641283 :=
  .leaf 1814303 2048 76641130 76641283 (by decide +kernel)
private theorem cell31 : Ranges 1816351 1818399 62390211 62390336 :=
  .leaf 1816351 2048 62390211 62390336 (by decide +kernel)
theorem curvGroup24 : Ranges 1752863 1818399 2353027505 2353032058 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
