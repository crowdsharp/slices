import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4374303 4376351 12019101 12019224 :=
  .leaf 4374303 2048 12019101 12019224 (by decide +kernel)
private theorem cell1 : Ranges 4376351 4378399 12691935 12692065 :=
  .leaf 4376351 2048 12691935 12692065 (by decide +kernel)
private theorem cell2 : Ranges 4378399 4380447 13753335 13753476 :=
  .leaf 4378399 2048 13753335 13753476 (by decide +kernel)
private theorem cell3 : Ranges 4380447 4382495 13059289 13059426 :=
  .leaf 4380447 2048 13059289 13059426 (by decide +kernel)
private theorem cell4 : Ranges 4382495 4384543 13437740 13437878 :=
  .leaf 4382495 2048 13437740 13437878 (by decide +kernel)
private theorem cell5 : Ranges 4384543 4386591 12161492 12161618 :=
  .leaf 4384543 2048 12161492 12161618 (by decide +kernel)
private theorem cell6 : Ranges 4386591 4388639 12928689 12928822 :=
  .leaf 4386591 2048 12928689 12928822 (by decide +kernel)
private theorem cell7 : Ranges 4388639 4390687 13111153 13111289 :=
  .leaf 4388639 2048 13111153 13111289 (by decide +kernel)
private theorem cell8 : Ranges 4390687 4392735 13293804 13293941 :=
  .leaf 4390687 2048 13293804 13293941 (by decide +kernel)
private theorem cell9 : Ranges 4392735 4394783 11731143 11731264 :=
  .leaf 4392735 2048 11731143 11731264 (by decide +kernel)
private theorem cell10 : Ranges 4394783 4396831 13464205 13464345 :=
  .leaf 4394783 2048 13464205 13464345 (by decide +kernel)
private theorem cell11 : Ranges 4396831 4398879 11904185 11904308 :=
  .leaf 4396831 2048 11904185 11904308 (by decide +kernel)
private theorem cell12 : Ranges 4398879 4400927 12957452 12957588 :=
  .leaf 4398879 2048 12957452 12957588 (by decide +kernel)
private theorem cell13 : Ranges 4400927 4402975 13042616 13042751 :=
  .leaf 4400927 2048 13042616 13042751 (by decide +kernel)
private theorem cell14 : Ranges 4402975 4405023 13031500 13031636 :=
  .leaf 4402975 2048 13031500 13031636 (by decide +kernel)
private theorem cell15 : Ranges 4405023 4407071 12441672 12441801 :=
  .leaf 4405023 2048 12441672 12441801 (by decide +kernel)
private theorem cell16 : Ranges 4407071 4409119 12334214 12334342 :=
  .leaf 4407071 2048 12334214 12334342 (by decide +kernel)
private theorem cell17 : Ranges 4409119 4411167 13286195 13286334 :=
  .leaf 4409119 2048 13286195 13286334 (by decide +kernel)
private theorem cell18 : Ranges 4411167 4413215 13178336 13178475 :=
  .leaf 4411167 2048 13178336 13178475 (by decide +kernel)
private theorem cell19 : Ranges 4413215 4415263 12687317 12687449 :=
  .leaf 4413215 2048 12687317 12687449 (by decide +kernel)
private theorem cell20 : Ranges 4415263 4417311 13444132 13444272 :=
  .leaf 4415263 2048 13444132 13444272 (by decide +kernel)
private theorem cell21 : Ranges 4417311 4419359 13048686 13048823 :=
  .leaf 4417311 2048 13048686 13048823 (by decide +kernel)
private theorem cell22 : Ranges 4419359 4421407 13133474 13133613 :=
  .leaf 4419359 2048 13133474 13133613 (by decide +kernel)
private theorem cell23 : Ranges 4421407 4423455 14175520 14175668 :=
  .leaf 4421407 2048 14175520 14175668 (by decide +kernel)
private theorem cell24 : Ranges 4423455 4425503 12918984 12919119 :=
  .leaf 4423455 2048 12918984 12919119 (by decide +kernel)
private theorem cell25 : Ranges 4425503 4427551 13099266 13099404 :=
  .leaf 4425503 2048 13099266 13099404 (by decide +kernel)
private theorem cell26 : Ranges 4427551 4429599 14043068 14043216 :=
  .leaf 4427551 2048 14043068 14043216 (by decide +kernel)
private theorem cell27 : Ranges 4429599 4431647 12026694 12026821 :=
  .leaf 4429599 2048 12026694 12026821 (by decide +kernel)
private theorem cell28 : Ranges 4431647 4433695 12969973 12970109 :=
  .leaf 4431647 2048 12969973 12970109 (by decide +kernel)
private theorem cell29 : Ranges 4433695 4435743 12196298 12196427 :=
  .leaf 4433695 2048 12196298 12196427 (by decide +kernel)
private theorem cell30 : Ranges 4435743 4437791 13613687 13613830 :=
  .leaf 4435743 2048 13613687 13613830 (by decide +kernel)
private theorem cell31 : Ranges 4437791 4439839 13126670 13126809 :=
  .leaf 4437791 2048 13126670 13126809 (by decide +kernel)
theorem curvGroup64 : Ranges 4374303 4439839 414311825 414316143 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
