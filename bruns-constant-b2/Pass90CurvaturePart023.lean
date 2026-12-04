import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1687327 1689375 77905662 77905797 :=
  .leaf 1687327 2048 77905662 77905797 (by decide +kernel)
private theorem cell1 : Ranges 1689375 1691423 81754802 81754944 :=
  .leaf 1689375 2048 81754802 81754944 (by decide +kernel)
private theorem cell2 : Ranges 1691423 1693471 81000697 81000838 :=
  .leaf 1691423 2048 81000697 81000838 (by decide +kernel)
private theorem cell3 : Ranges 1693471 1695519 81965804 81965947 :=
  .leaf 1693471 2048 81965804 81965947 (by decide +kernel)
private theorem cell4 : Ranges 1695519 1697567 83494197 83494343 :=
  .leaf 1695519 2048 83494197 83494343 (by decide +kernel)
private theorem cell5 : Ranges 1697567 1699615 85591169 85591319 :=
  .leaf 1697567 2048 85591169 85591319 (by decide +kernel)
private theorem cell6 : Ranges 1699615 1701663 87105049 87105202 :=
  .leaf 1699615 2048 87105049 87105202 (by decide +kernel)
private theorem cell7 : Ranges 1701663 1703711 78394239 78394378 :=
  .leaf 1701663 2048 78394239 78394378 (by decide +kernel)
private theorem cell8 : Ranges 1703711 1705759 76515660 76515795 :=
  .leaf 1703711 2048 76515660 76515795 (by decide +kernel)
private theorem cell9 : Ranges 1705759 1707807 81435043 81435187 :=
  .leaf 1705759 2048 81435043 81435187 (by decide +kernel)
private theorem cell10 : Ranges 1707807 1709855 80691015 80691158 :=
  .leaf 1707807 2048 80691015 80691158 (by decide +kernel)
private theorem cell11 : Ranges 1709855 1711903 81076152 81076296 :=
  .leaf 1709855 2048 81076152 81076296 (by decide +kernel)
private theorem cell12 : Ranges 1711903 1713951 75275688 75275822 :=
  .leaf 1711903 2048 75275688 75275822 (by decide +kernel)
private theorem cell13 : Ranges 1713951 1715999 81272412 81272557 :=
  .leaf 1713951 2048 81272412 81272557 (by decide +kernel)
private theorem cell14 : Ranges 1715999 1718047 77182327 77182467 :=
  .leaf 1715999 2048 77182327 77182467 (by decide +kernel)
private theorem cell15 : Ranges 1718047 1720095 80356514 80356658 :=
  .leaf 1718047 2048 80356514 80356658 (by decide +kernel)
private theorem cell16 : Ranges 1720095 1722143 81290671 81290817 :=
  .leaf 1720095 2048 81290671 81290817 (by decide +kernel)
private theorem cell17 : Ranges 1722143 1724191 68335083 68335206 :=
  .leaf 1722143 2048 68335083 68335206 (by decide +kernel)
private theorem cell18 : Ranges 1724191 1726239 81489816 81489963 :=
  .leaf 1724191 2048 81489816 81489963 (by decide +kernel)
private theorem cell19 : Ranges 1726239 1728287 84075017 84075169 :=
  .leaf 1726239 2048 84075017 84075169 (by decide +kernel)
private theorem cell20 : Ranges 1728287 1730335 75607562 75607699 :=
  .leaf 1728287 2048 75607562 75607699 (by decide +kernel)
private theorem cell21 : Ranges 1730335 1732383 75439564 75439702 :=
  .leaf 1730335 2048 75439564 75439702 (by decide +kernel)
private theorem cell22 : Ranges 1732383 1734431 79123547 79123691 :=
  .leaf 1732383 2048 79123547 79123691 (by decide +kernel)
private theorem cell23 : Ranges 1734431 1736479 75108153 75108290 :=
  .leaf 1734431 2048 75108153 75108290 (by decide +kernel)
private theorem cell24 : Ranges 1736479 1738527 73852279 73852414 :=
  .leaf 1736479 2048 73852279 73852414 (by decide +kernel)
private theorem cell25 : Ranges 1738527 1740575 86246737 86246896 :=
  .leaf 1738527 2048 86246737 86246896 (by decide +kernel)
private theorem cell26 : Ranges 1740575 1742623 72984664 72984799 :=
  .leaf 1740575 2048 72984664 72984799 (by decide +kernel)
private theorem cell27 : Ranges 1742623 1744671 77171604 77171746 :=
  .leaf 1742623 2048 77171604 77171746 (by decide +kernel)
private theorem cell28 : Ranges 1744671 1746719 78625383 78625528 :=
  .leaf 1744671 2048 78625383 78625528 (by decide +kernel)
private theorem cell29 : Ranges 1746719 1748767 78461651 78461798 :=
  .leaf 1746719 2048 78461651 78461798 (by decide +kernel)
private theorem cell30 : Ranges 1748767 1750815 85851833 85851992 :=
  .leaf 1748767 2048 85851833 85851992 (by decide +kernel)
private theorem cell31 : Ranges 1750815 1752863 79193191 79193340 :=
  .leaf 1750815 2048 79193191 79193340 (by decide +kernel)
theorem curvGroup23 : Ranges 1687327 1752863 2543873185 2543877758 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
