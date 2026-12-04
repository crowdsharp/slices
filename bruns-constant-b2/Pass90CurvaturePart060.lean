import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4112159 4114207 14257907 14258041 :=
  .leaf 4112159 2048 14257907 14258041 (by decide +kernel)
private theorem cell1 : Ranges 4114207 4116255 14244266 14244397 :=
  .leaf 4114207 2048 14244266 14244397 (by decide +kernel)
private theorem cell2 : Ranges 4116255 4118303 14122280 14122412 :=
  .leaf 4116255 2048 14122280 14122412 (by decide +kernel)
private theorem cell3 : Ranges 4118303 4120351 13561575 13561702 :=
  .leaf 4118303 2048 13561575 13561702 (by decide +kernel)
private theorem cell4 : Ranges 4120351 4122399 14423752 14423884 :=
  .leaf 4120351 2048 14423752 14423884 (by decide +kernel)
private theorem cell5 : Ranges 4122399 4124447 14082355 14082485 :=
  .leaf 4122399 2048 14082355 14082485 (by decide +kernel)
private theorem cell6 : Ranges 4124447 4126495 14833301 14833439 :=
  .leaf 4124447 2048 14833301 14833439 (by decide +kernel)
private theorem cell7 : Ranges 4126495 4128543 15037252 15037392 :=
  .leaf 4126495 2048 15037252 15037392 (by decide +kernel)
private theorem cell8 : Ranges 4128543 4130591 14261440 14261571 :=
  .leaf 4128543 2048 14261440 14261571 (by decide +kernel)
private theorem cell9 : Ranges 4130591 4132639 13595323 13595448 :=
  .leaf 4130591 2048 13595323 13595448 (by decide +kernel)
private theorem cell10 : Ranges 4132639 4134687 13691276 13691403 :=
  .leaf 4132639 2048 13691276 13691403 (by decide +kernel)
private theorem cell11 : Ranges 4134687 4136735 13895695 13895827 :=
  .leaf 4134687 2048 13895695 13895827 (by decide +kernel)
private theorem cell12 : Ranges 4136735 4138783 14100051 14100181 :=
  .leaf 4136735 2048 14100051 14100181 (by decide +kernel)
private theorem cell13 : Ranges 4138783 4140831 14737453 14737591 :=
  .leaf 4138783 2048 14737453 14737591 (by decide +kernel)
private theorem cell14 : Ranges 4140831 4142879 14615824 14615961 :=
  .leaf 4140831 2048 14615824 14615961 (by decide +kernel)
private theorem cell15 : Ranges 4142879 4144927 15251207 15251349 :=
  .leaf 4142879 2048 15251207 15251349 (by decide +kernel)
private theorem cell16 : Ranges 4144927 4146975 12967840 12967961 :=
  .leaf 4144927 2048 12967840 12967961 (by decide +kernel)
private theorem cell17 : Ranges 4146975 4149023 15978313 15978464 :=
  .leaf 4146975 2048 15978313 15978464 (by decide +kernel)
private theorem cell18 : Ranges 4149023 4151071 15424222 15424365 :=
  .leaf 4149023 2048 15424222 15424365 (by decide +kernel)
private theorem cell19 : Ranges 4151071 4153119 13578241 13578368 :=
  .leaf 4151071 2048 13578241 13578368 (by decide +kernel)
private theorem cell20 : Ranges 4153119 4155167 14857534 14857672 :=
  .leaf 4153119 2048 14857534 14857672 (by decide +kernel)
private theorem cell21 : Ranges 4155167 4157215 15274291 15274434 :=
  .leaf 4155167 2048 15274291 15274434 (by decide +kernel)
private theorem cell22 : Ranges 4157215 4159263 13970620 13970753 :=
  .leaf 4157215 2048 13970620 13970753 (by decide +kernel)
private theorem cell23 : Ranges 4159263 4161311 15031521 15031662 :=
  .leaf 4159263 2048 15031521 15031662 (by decide +kernel)
private theorem cell24 : Ranges 4161311 4163359 16090585 16090737 :=
  .leaf 4161311 2048 16090585 16090737 (by decide +kernel)
private theorem cell25 : Ranges 4163359 4165407 14789492 14789633 :=
  .leaf 4163359 2048 14789492 14789633 (by decide +kernel)
private theorem cell26 : Ranges 4165407 4167455 14561910 14562049 :=
  .leaf 4165407 2048 14561910 14562049 (by decide +kernel)
private theorem cell27 : Ranges 4167455 4169503 13050920 13051044 :=
  .leaf 4167455 2048 13050920 13051044 (by decide +kernel)
private theorem cell28 : Ranges 4169503 4171551 14535145 14535284 :=
  .leaf 4169503 2048 14535145 14535284 (by decide +kernel)
private theorem cell29 : Ranges 4171551 4173599 13774124 13774255 :=
  .leaf 4171551 2048 13774124 13774255 (by decide +kernel)
private theorem cell30 : Ranges 4173599 4175647 13975088 13975222 :=
  .leaf 4173599 2048 13975088 13975222 (by decide +kernel)
private theorem cell31 : Ranges 4175647 4177695 13216572 13216698 :=
  .leaf 4175647 2048 13216572 13216698 (by decide +kernel)
theorem curvGroup60 : Ranges 4112159 4177695 459787375 459791684 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
