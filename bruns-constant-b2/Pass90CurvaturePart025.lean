import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1818399 1820447 69792155 69792294 :=
  .leaf 1818399 2048 69792155 69792294 (by decide +kernel)
private theorem cell1 : Ranges 1820447 1822495 71653231 71653377 :=
  .leaf 1820447 2048 71653231 71653377 (by decide +kernel)
private theorem cell2 : Ranges 1822495 1824543 75998537 75998689 :=
  .leaf 1822495 2048 75998537 75998689 (by decide +kernel)
private theorem cell3 : Ranges 1824543 1826591 75842446 75842599 :=
  .leaf 1824543 2048 75842446 75842599 (by decide +kernel)
private theorem cell4 : Ranges 1826591 1828639 72694505 72694653 :=
  .leaf 1826591 2048 72694505 72694653 (by decide +kernel)
private theorem cell5 : Ranges 1828639 1830687 72542756 72542903 :=
  .leaf 1828639 2048 72542756 72542903 (by decide +kernel)
private theorem cell6 : Ranges 1830687 1832735 73385806 73385954 :=
  .leaf 1830687 2048 73385806 73385954 (by decide +kernel)
private theorem cell7 : Ranges 1832735 1834783 69766188 69766332 :=
  .leaf 1832735 2048 69766188 69766332 (by decide +kernel)
private theorem cell8 : Ranges 1834783 1836831 61232089 61232213 :=
  .leaf 1834783 2048 61232089 61232213 (by decide +kernel)
private theorem cell9 : Ranges 1836831 1838879 65539229 65539363 :=
  .leaf 1836831 2048 65539229 65539363 (by decide +kernel)
private theorem cell10 : Ranges 1838879 1840927 66385571 66385708 :=
  .leaf 1838879 2048 66385571 66385708 (by decide +kernel)
private theorem cell11 : Ranges 1840927 1842975 73116601 73116750 :=
  .leaf 1840927 2048 73116601 73116750 (by decide +kernel)
private theorem cell12 : Ranges 1842975 1845023 71500149 71500296 :=
  .leaf 1842975 2048 71500149 71500296 (by decide +kernel)
private theorem cell13 : Ranges 1845023 1847071 69396879 69397023 :=
  .leaf 1845023 2048 69396879 69397023 (by decide +kernel)
private theorem cell14 : Ranges 1847071 1849119 70229000 70229144 :=
  .leaf 1847071 2048 70229000 70229144 (by decide +kernel)
private theorem cell15 : Ranges 1849119 1851167 63760298 63760433 :=
  .leaf 1849119 2048 63760298 63760433 (by decide +kernel)
private theorem cell16 : Ranges 1851167 1853215 72859978 72860129 :=
  .leaf 1851167 2048 72859978 72860129 (by decide +kernel)
private theorem cell17 : Ranges 1853215 1855263 75126085 75126243 :=
  .leaf 1853215 2048 75126085 75126243 (by decide +kernel)
private theorem cell18 : Ranges 1855263 1857311 69171746 69171895 :=
  .leaf 1855263 2048 69171746 69171895 (by decide +kernel)
private theorem cell19 : Ranges 1857311 1859359 69992939 69993086 :=
  .leaf 1857311 2048 69992939 69993086 (by decide +kernel)
private theorem cell20 : Ranges 1859359 1861407 68887090 68887235 :=
  .leaf 1859359 2048 68887090 68887235 (by decide +kernel)
private theorem cell21 : Ranges 1861407 1863455 65860749 65860888 :=
  .leaf 1861407 2048 65860749 65860888 (by decide +kernel)
private theorem cell22 : Ranges 1863455 1865503 73401737 73401892 :=
  .leaf 1863455 2048 73401737 73401892 (by decide +kernel)
private theorem cell23 : Ranges 1865503 1867551 70383670 70383817 :=
  .leaf 1865503 2048 70383670 70383817 (by decide +kernel)
private theorem cell24 : Ranges 1867551 1869599 69761360 69761508 :=
  .leaf 1867551 2048 69761360 69761508 (by decide +kernel)
private theorem cell25 : Ranges 1869599 1871647 65798654 65798795 :=
  .leaf 1869599 2048 65798654 65798795 (by decide +kernel)
private theorem cell26 : Ranges 1871647 1873695 67094572 67094714 :=
  .leaf 1871647 2048 67094572 67094714 (by decide +kernel)
private theorem cell27 : Ranges 1873695 1875743 64105978 64106115 :=
  .leaf 1873695 2048 64105978 64106115 (by decide +kernel)
private theorem cell28 : Ranges 1875743 1877791 69195170 69195318 :=
  .leaf 1875743 2048 69195170 69195318 (by decide +kernel)
private theorem cell29 : Ranges 1877791 1879839 64799560 64799698 :=
  .leaf 1877791 2048 64799560 64799698 (by decide +kernel)
private theorem cell30 : Ranges 1879839 1881887 71743880 71744035 :=
  .leaf 1879839 2048 71743880 71744035 (by decide +kernel)
private theorem cell31 : Ranges 1881887 1883935 63122204 63122340 :=
  .leaf 1881887 2048 63122204 63122340 (by decide +kernel)
theorem curvGroup25 : Ranges 1818399 1883935 2224140812 2224145439 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
