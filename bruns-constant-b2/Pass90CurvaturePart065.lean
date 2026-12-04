import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4439839 4441887 13970595 13970742 :=
  .leaf 4439839 2048 13970595 13970742 (by decide +kernel)
private theorem cell1 : Ranges 4441887 4443935 13198965 13199104 :=
  .leaf 4441887 2048 13198965 13199104 (by decide +kernel)
private theorem cell2 : Ranges 4443935 4445983 12712925 12713059 :=
  .leaf 4443935 2048 12712925 12713059 (by decide +kernel)
private theorem cell3 : Ranges 4445983 4448031 12796763 12796898 :=
  .leaf 4445983 2048 12796763 12796898 (by decide +kernel)
private theorem cell4 : Ranges 4448031 4450079 12785628 12785764 :=
  .leaf 4448031 2048 12785628 12785764 (by decide +kernel)
private theorem cell5 : Ranges 4450079 4452127 12396620 12396752 :=
  .leaf 4450079 2048 12396620 12396752 (by decide +kernel)
private theorem cell6 : Ranges 4452127 4454175 13047600 13047740 :=
  .leaf 4452127 2048 13047600 13047740 (by decide +kernel)
private theorem cell7 : Ranges 4454175 4456223 12469846 12469978 :=
  .leaf 4454175 2048 12469846 12469978 (by decide +kernel)
private theorem cell8 : Ranges 4456223 4458271 12836487 12836625 :=
  .leaf 4456223 2048 12836487 12836625 (by decide +kernel)
private theorem cell9 : Ranges 4458271 4460319 12825386 12825522 :=
  .leaf 4458271 2048 12825386 12825522 (by decide +kernel)
private theorem cell10 : Ranges 4460319 4462367 13002813 13002953 :=
  .leaf 4460319 2048 13002813 13002953 (by decide +kernel)
private theorem cell11 : Ranges 4462367 4464415 11768102 11768227 :=
  .leaf 4462367 2048 11768102 11768227 (by decide +kernel)
private theorem cell12 : Ranges 4464415 4466463 12792545 12792682 :=
  .leaf 4464415 2048 12792545 12792682 (by decide +kernel)
private theorem cell13 : Ranges 4466463 4468511 12781646 12781782 :=
  .leaf 4466463 2048 12781646 12781782 (by decide +kernel)
private theorem cell14 : Ranges 4468511 4470559 12770744 12770882 :=
  .leaf 4468511 2048 12770744 12770882 (by decide +kernel)
private theorem cell15 : Ranges 4470559 4472607 12102934 12103063 :=
  .leaf 4470559 2048 12102934 12103063 (by decide +kernel)
private theorem cell16 : Ranges 4472607 4474655 12373843 12373975 :=
  .leaf 4472607 2048 12373843 12373975 (by decide +kernel)
private theorem cell17 : Ranges 4474655 4476703 12831516 12831653 :=
  .leaf 4474655 2048 12831516 12831653 (by decide +kernel)
private theorem cell18 : Ranges 4476703 4478751 12633656 12633791 :=
  .leaf 4476703 2048 12633656 12633791 (by decide +kernel)
private theorem cell19 : Ranges 4478751 4480799 12622634 12622770 :=
  .leaf 4478751 2048 12622634 12622770 (by decide +kernel)
private theorem cell20 : Ranges 4480799 4482847 12238186 12238318 :=
  .leaf 4480799 2048 12238186 12238318 (by decide +kernel)
private theorem cell21 : Ranges 4482847 4484895 13534235 13534380 :=
  .leaf 4482847 2048 13534235 13534380 (by decide +kernel)
private theorem cell22 : Ranges 4484895 4486943 13802689 13802838 :=
  .leaf 4484895 2048 13802689 13802838 (by decide +kernel)
private theorem cell23 : Ranges 4486943 4488991 12765864 12766002 :=
  .leaf 4486943 2048 12765864 12766002 (by decide +kernel)
private theorem cell24 : Ranges 4488991 4491039 12196412 12196543 :=
  .leaf 4488991 2048 12196412 12196543 (by decide +kernel)
private theorem cell25 : Ranges 4491039 4493087 12185975 12186106 :=
  .leaf 4491039 2048 12185975 12186106 (by decide +kernel)
private theorem cell26 : Ranges 4493087 4495135 12732889 12733026 :=
  .leaf 4493087 2048 12732889 12733026 (by decide +kernel)
private theorem cell27 : Ranges 4495135 4497183 12072117 12072247 :=
  .leaf 4495135 2048 12072117 12072247 (by decide +kernel)
private theorem cell28 : Ranges 4497183 4499231 11876416 11876545 :=
  .leaf 4497183 2048 11876416 11876545 (by decide +kernel)
private theorem cell29 : Ranges 4499231 4501279 12422579 12422714 :=
  .leaf 4499231 2048 12422579 12422714 (by decide +kernel)
private theorem cell30 : Ranges 4501279 4503327 12041577 12041707 :=
  .leaf 4501279 2048 12041577 12041707 (by decide +kernel)
private theorem cell31 : Ranges 4503327 4505375 13327202 13327346 :=
  .leaf 4503327 2048 13327202 13327346 (by decide +kernel)
theorem curvGroup65 : Ranges 4439839 4505375 405917389 405921734 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
