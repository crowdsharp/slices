import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1556255 1558303 96581260 96581404 :=
  .leaf 1556255 2048 96581260 96581404 (by decide +kernel)
private theorem cell1 : Ranges 1558303 1560351 104371043 104371199 :=
  .leaf 1558303 2048 104371043 104371199 (by decide +kernel)
private theorem cell2 : Ranges 1560351 1562399 88094771 88094903 :=
  .leaf 1560351 2048 88094771 88094903 (by decide +kernel)
private theorem cell3 : Ranges 1562399 1564447 93865931 93866072 :=
  .leaf 1562399 2048 93865931 93866072 (by decide +kernel)
private theorem cell4 : Ranges 1564447 1566495 98956809 98956958 :=
  .leaf 1564447 2048 98956809 98956958 (by decide +kernel)
private theorem cell5 : Ranges 1566495 1568543 92093194 92093333 :=
  .leaf 1566495 2048 92093194 92093333 (by decide +kernel)
private theorem cell6 : Ranges 1568543 1570591 88561466 88561600 :=
  .leaf 1568543 2048 88561466 88561600 (by decide +kernel)
private theorem cell7 : Ranges 1570591 1572639 102854038 102854194 :=
  .leaf 1570591 2048 102854038 102854194 (by decide +kernel)
private theorem cell8 : Ranges 1572639 1574687 94709801 94709945 :=
  .leaf 1572639 2048 94709801 94709945 (by decide +kernel)
private theorem cell9 : Ranges 1574687 1576735 90544701 90544839 :=
  .leaf 1574687 2048 90544701 90544839 (by decide +kernel)
private theorem cell10 : Ranges 1576735 1578783 87718143 87718277 :=
  .leaf 1576735 2048 87718143 87718277 (by decide +kernel)
private theorem cell11 : Ranges 1578783 1580831 97947184 97947334 :=
  .leaf 1578783 2048 97947184 97947334 (by decide +kernel)
private theorem cell12 : Ranges 1580831 1582879 85338264 85338396 :=
  .leaf 1580831 2048 85338264 85338396 (by decide +kernel)
private theorem cell13 : Ranges 1582879 1584927 94880566 94880712 :=
  .leaf 1582879 2048 94880566 94880712 (by decide +kernel)
private theorem cell14 : Ranges 1584927 1586975 90761185 90761325 :=
  .leaf 1584927 2048 90761185 90761325 (by decide +kernel)
private theorem cell15 : Ranges 1586975 1589023 91826831 91826973 :=
  .leaf 1586975 2048 91826831 91826973 (by decide +kernel)
private theorem cell16 : Ranges 1589023 1591071 90976431 90976572 :=
  .leaf 1589023 2048 90976431 90976572 (by decide +kernel)
private theorem cell17 : Ranges 1591071 1593119 84958390 84958522 :=
  .leaf 1591071 2048 84958390 84958522 (by decide +kernel)
private theorem cell18 : Ranges 1593119 1595167 95029559 95029707 :=
  .leaf 1593119 2048 95029559 95029707 (by decide +kernel)
private theorem cell19 : Ranges 1595167 1597215 90325035 90325176 :=
  .leaf 1595167 2048 90325035 90325176 (by decide +kernel)
private theorem cell20 : Ranges 1597215 1599263 90109283 90109424 :=
  .leaf 1597215 2048 90109283 90109424 (by decide +kernel)
private theorem cell21 : Ranges 1599263 1601311 89887104 89887245 :=
  .leaf 1599263 2048 89887104 89887245 (by decide +kernel)
private theorem cell22 : Ranges 1601311 1603359 102397900 102398061 :=
  .leaf 1601311 2048 102397900 102398061 (by decide +kernel)
private theorem cell23 : Ranges 1603359 1605407 94547627 94547776 :=
  .leaf 1603359 2048 94547627 94547776 (by decide +kernel)
private theorem cell24 : Ranges 1605407 1607455 91151250 91151395 :=
  .leaf 1605407 2048 91151250 91151395 (by decide +kernel)
private theorem cell25 : Ranges 1607455 1609503 84625512 84625646 :=
  .leaf 1607455 2048 84625512 84625646 (by decide +kernel)
private theorem cell26 : Ranges 1609503 1611551 96389802 96389955 :=
  .leaf 1609503 2048 96389802 96389955 (by decide +kernel)
private theorem cell27 : Ranges 1611551 1613599 80451666 80451795 :=
  .leaf 1611551 2048 80451666 80451795 (by decide +kernel)
private theorem cell28 : Ranges 1613599 1615647 89037924 89038066 :=
  .leaf 1613599 2048 89037924 89038066 (by decide +kernel)
private theorem cell29 : Ranges 1615647 1617695 86956303 86956442 :=
  .leaf 1615647 2048 86956303 86956442 (by decide +kernel)
private theorem cell30 : Ranges 1617695 1619743 93615738 93615888 :=
  .leaf 1617695 2048 93615738 93615888 (by decide +kernel)
private theorem cell31 : Ranges 1619743 1621791 91522309 91522457 :=
  .leaf 1619743 2048 91522309 91522457 (by decide +kernel)
theorem curvGroup21 : Ranges 1556255 1621791 2951087020 2951091591 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
