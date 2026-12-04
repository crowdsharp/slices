import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1621791 1623839 85097903 85098040 :=
  .leaf 1621791 2048 85097903 85098040 (by decide +kernel)
private theorem cell1 : Ranges 1623839 1625887 89235076 89235220 :=
  .leaf 1623839 2048 89235076 89235220 (by decide +kernel)
private theorem cell2 : Ranges 1625887 1627935 98301495 98301655 :=
  .leaf 1625887 2048 98301495 98301655 (by decide +kernel)
private theorem cell3 : Ranges 1627935 1629983 86355909 86356049 :=
  .leaf 1627935 2048 86355909 86356049 (by decide +kernel)
private theorem cell4 : Ranges 1629983 1632031 87382335 87382477 :=
  .leaf 1629983 2048 87382335 87382477 (by decide +kernel)
private theorem cell5 : Ranges 1632031 1634079 93930635 93930788 :=
  .leaf 1632031 2048 93930635 93930788 (by decide +kernel)
private theorem cell6 : Ranges 1634079 1636127 92490201 92490352 :=
  .leaf 1634079 2048 92490201 92490352 (by decide +kernel)
private theorem cell7 : Ranges 1636127 1638175 83108913 83109049 :=
  .leaf 1636127 2048 83108913 83109049 (by decide +kernel)
private theorem cell8 : Ranges 1638175 1640223 77419317 77419444 :=
  .leaf 1638175 2048 77419317 77419444 (by decide +kernel)
private theorem cell9 : Ranges 1640223 1642271 79680531 79680662 :=
  .leaf 1640223 2048 79680531 79680662 (by decide +kernel)
private theorem cell10 : Ranges 1642271 1644319 92240503 92240655 :=
  .leaf 1642271 2048 92240503 92240655 (by decide +kernel)
private theorem cell11 : Ranges 1644319 1646367 88389677 88389823 :=
  .leaf 1644319 2048 88389677 88389823 (by decide +kernel)
private theorem cell12 : Ranges 1646367 1648415 81549567 81549702 :=
  .leaf 1646367 2048 81549567 81549702 (by decide +kernel)
private theorem cell13 : Ranges 1648415 1650463 89186249 89186397 :=
  .leaf 1648415 2048 89186249 89186397 (by decide +kernel)
private theorem cell14 : Ranges 1650463 1652511 81171040 81171175 :=
  .leaf 1650463 2048 81171040 81171175 (by decide +kernel)
private theorem cell15 : Ranges 1652511 1654559 91184248 91184400 :=
  .leaf 1652511 2048 91184248 91184400 (by decide +kernel)
private theorem cell16 : Ranges 1654559 1656607 90972604 90972756 :=
  .leaf 1654559 2048 90972604 90972756 (by decide +kernel)
private theorem cell17 : Ranges 1656607 1658655 83002209 83002350 :=
  .leaf 1656607 2048 83002209 83002350 (by decide +kernel)
private theorem cell18 : Ranges 1658655 1660703 81018744 81018880 :=
  .leaf 1658655 2048 81018744 81018880 (by decide +kernel)
private theorem cell19 : Ranges 1660703 1662751 84989812 84989955 :=
  .leaf 1660703 2048 84989812 84989955 (by decide +kernel)
private theorem cell20 : Ranges 1662751 1664799 75912711 75912839 :=
  .leaf 1662751 2048 75912711 75912839 (by decide +kernel)
private theorem cell21 : Ranges 1664799 1666847 91706020 91706175 :=
  .leaf 1664799 2048 91706020 91706175 (by decide +kernel)
private theorem cell22 : Ranges 1666847 1668895 92089237 92089394 :=
  .leaf 1666847 2048 92089237 92089394 (by decide +kernel)
private theorem cell23 : Ranges 1668895 1670943 87756475 87756624 :=
  .leaf 1668895 2048 87756475 87756624 (by decide +kernel)
private theorem cell24 : Ranges 1670943 1672991 75801647 75801776 :=
  .leaf 1670943 2048 75801647 75801776 (by decide +kernel)
private theorem cell25 : Ranges 1672991 1675039 89112418 89112570 :=
  .leaf 1672991 2048 89112418 89112570 (by decide +kernel)
private theorem cell26 : Ranges 1675039 1677087 84233925 84234069 :=
  .leaf 1675039 2048 84233925 84234069 (by decide +kernel)
private theorem cell27 : Ranges 1677087 1679135 89873627 89873781 :=
  .leaf 1677087 2048 89873627 89873781 (by decide +kernel)
private theorem cell28 : Ranges 1679135 1681183 82686628 82686770 :=
  .leaf 1679135 2048 82686628 82686770 (by decide +kernel)
private theorem cell29 : Ranges 1681183 1683231 79016692 79016828 :=
  .leaf 1681183 2048 79016692 79016828 (by decide +kernel)
private theorem cell30 : Ranges 1683231 1685279 76511564 76511696 :=
  .leaf 1683231 2048 76511564 76511696 (by decide +kernel)
private theorem cell31 : Ranges 1685279 1687327 86179509 86179658 :=
  .leaf 1685279 2048 86179509 86179658 (by decide +kernel)
theorem curvGroup22 : Ranges 1621791 1687327 2747587421 2747592009 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
