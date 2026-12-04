import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5095199 5097247 9771138 9771272 :=
  .leaf 5095199 2048 9771138 9771272 (by decide +kernel)
private theorem cell1 : Ranges 5097247 5099295 9690618 9690750 :=
  .leaf 5097247 2048 9690618 9690750 (by decide +kernel)
private theorem cell2 : Ranges 5099295 5101343 9316467 9316594 :=
  .leaf 5099295 2048 9316467 9316594 (by decide +kernel)
private theorem cell3 : Ranges 5101343 5103391 9456402 9456531 :=
  .leaf 5101343 2048 9456402 9456531 (by decide +kernel)
private theorem cell4 : Ranges 5103391 5105439 9595818 9595949 :=
  .leaf 5103391 2048 9595818 9595949 (by decide +kernel)
private theorem cell5 : Ranges 5105439 5107487 8856266 8856387 :=
  .leaf 5105439 2048 8856266 8856387 (by decide +kernel)
private theorem cell6 : Ranges 5107487 5109535 9947022 9947158 :=
  .leaf 5107487 2048 9947022 9947158 (by decide +kernel)
private theorem cell7 : Ranges 5109535 5111583 9647223 9647355 :=
  .leaf 5109535 2048 9647223 9647355 (by decide +kernel)
private theorem cell8 : Ranges 5111583 5113631 9931998 9932134 :=
  .leaf 5111583 2048 9931998 9932134 (by decide +kernel)
private theorem cell9 : Ranges 5113631 5115679 9559717 9559848 :=
  .leaf 5113631 2048 9559717 9559848 (by decide +kernel)
private theorem cell10 : Ranges 5115679 5117727 9042120 9042244 :=
  .leaf 5115679 2048 9042120 9042244 (by decide +kernel)
private theorem cell11 : Ranges 5117727 5119775 9399861 9399990 :=
  .leaf 5117727 2048 9399861 9399990 (by decide +kernel)
private theorem cell12 : Ranges 5119775 5121823 10048019 10048157 :=
  .leaf 5119775 2048 10048019 10048157 (by decide +kernel)
private theorem cell13 : Ranges 5121823 5123871 10549945 10550090 :=
  .leaf 5121823 2048 10549945 10550090 (by decide +kernel)
private theorem cell14 : Ranges 5123871 5125919 9596905 9597037 :=
  .leaf 5123871 2048 9596905 9597037 (by decide +kernel)
private theorem cell15 : Ranges 5125919 5127967 9517343 9517474 :=
  .leaf 5125919 2048 9517343 9517474 (by decide +kernel)
private theorem cell16 : Ranges 5127967 5130015 9292170 9292298 :=
  .leaf 5127967 2048 9292170 9292298 (by decide +kernel)
private theorem cell17 : Ranges 5130015 5132063 9430211 9430341 :=
  .leaf 5130015 2048 9430211 9430341 (by decide +kernel)
private theorem cell18 : Ranges 5132063 5134111 10800487 10800636 :=
  .leaf 5132063 2048 10800487 10800636 (by decide +kernel)
private theorem cell19 : Ranges 5134111 5136159 9705871 9706005 :=
  .leaf 5134111 2048 9705871 9706005 (by decide +kernel)
private theorem cell20 : Ranges 5136159 5138207 9264209 9264337 :=
  .leaf 5136159 2048 9264209 9264337 (by decide +kernel)
private theorem cell21 : Ranges 5138207 5140255 9835899 9836035 :=
  .leaf 5138207 2048 9835899 9836035 (by decide +kernel)
private theorem cell22 : Ranges 5140255 5142303 9684249 9684383 :=
  .leaf 5140255 2048 9684249 9684383 (by decide +kernel)
private theorem cell23 : Ranges 5142303 5144351 9171474 9171601 :=
  .leaf 5142303 2048 9171474 9171601 (by decide +kernel)
private theorem cell24 : Ranges 5144351 5146399 9670009 9670143 :=
  .leaf 5144351 2048 9670009 9670143 (by decide +kernel)
private theorem cell25 : Ranges 5146399 5148447 8941686 8941810 :=
  .leaf 5146399 2048 8941686 8941810 (by decide +kernel)
private theorem cell26 : Ranges 5148447 5150495 9655331 9655465 :=
  .leaf 5148447 2048 9655331 9655465 (by decide +kernel)
private theorem cell27 : Ranges 5150495 5152543 9936096 9936234 :=
  .leaf 5150495 2048 9936096 9936234 (by decide +kernel)
private theorem cell28 : Ranges 5152543 5154591 9281185 9281314 :=
  .leaf 5152543 2048 9281185 9281314 (by decide +kernel)
private theorem cell29 : Ranges 5154591 5156639 9346271 9346401 :=
  .leaf 5154591 2048 9346271 9346401 (by decide +kernel)
private theorem cell30 : Ranges 5156639 5158687 9411085 9411216 :=
  .leaf 5156639 2048 9411085 9411216 (by decide +kernel)
private theorem cell31 : Ranges 5158687 5160735 9547737 9547870 :=
  .leaf 5158687 2048 9547737 9547870 (by decide +kernel)
theorem curvGroup75 : Ranges 5095199 5160735 306900832 306905059 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
