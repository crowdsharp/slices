import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2801439 2803487 31879804 31879946 :=
  .leaf 2801439 2048 31879804 31879946 (by decide +kernel)
private theorem cell1 : Ranges 2803487 2805535 33631145 33631295 :=
  .leaf 2803487 2048 33631145 33631295 (by decide +kernel)
private theorem cell2 : Ranges 2805535 2807583 29106999 29107129 :=
  .leaf 2805535 2048 29106999 29107129 (by decide +kernel)
private theorem cell3 : Ranges 2807583 2809631 33090406 33090554 :=
  .leaf 2807583 2048 33090406 33090554 (by decide +kernel)
private theorem cell4 : Ranges 2809631 2811679 34386149 34386303 :=
  .leaf 2809631 2048 34386149 34386303 (by decide +kernel)
private theorem cell5 : Ranges 2811679 2813727 32777258 32777405 :=
  .leaf 2811679 2048 32777258 32777405 (by decide +kernel)
private theorem cell6 : Ranges 2813727 2815775 29171447 29171578 :=
  .leaf 2813727 2048 29171447 29171578 (by decide +kernel)
private theorem cell7 : Ranges 2815775 2817823 32243908 32244053 :=
  .leaf 2815775 2048 32243908 32244053 (by decide +kernel)
private theorem cell8 : Ranges 2817823 2819871 30645730 30645868 :=
  .leaf 2817823 2048 30645730 30645868 (by decide +kernel)
private theorem cell9 : Ranges 2819871 2821919 31714096 31714239 :=
  .leaf 2819871 2048 31714096 31714239 (by decide +kernel)
private theorem cell10 : Ranges 2821919 2823967 31893015 31893159 :=
  .leaf 2821919 2048 31893015 31893159 (by decide +kernel)
private theorem cell11 : Ranges 2823967 2826015 29859285 29859420 :=
  .leaf 2823967 2048 29859285 29859420 (by decide +kernel)
private theorem cell12 : Ranges 2826015 2828063 25622685 25622801 :=
  .leaf 2826015 2048 25622685 25622801 (by decide +kernel)
private theorem cell13 : Ranges 2828063 2830111 31983862 31984007 :=
  .leaf 2828063 2048 31983862 31984007 (by decide +kernel)
private theorem cell14 : Ranges 2830111 2832159 31279928 31280070 :=
  .leaf 2830111 2048 31279928 31280070 (by decide +kernel)
private theorem cell15 : Ranges 2832159 2834207 33437104 33437256 :=
  .leaf 2832159 2048 33437104 33437256 (by decide +kernel)
private theorem cell16 : Ranges 2834207 2836255 30098863 30099000 :=
  .leaf 2834207 2048 30098863 30099000 (by decide +kernel)
private theorem cell17 : Ranges 2836255 2838303 34225656 34225812 :=
  .leaf 2836255 2048 34225656 34225812 (by decide +kernel)
private theorem cell18 : Ranges 2838303 2840351 29796484 29796620 :=
  .leaf 2838303 2048 29796484 29796620 (by decide +kernel)
private theorem cell19 : Ranges 2840351 2842399 28006092 28006220 :=
  .leaf 2840351 2048 28006092 28006220 (by decide +kernel)
private theorem cell20 : Ranges 2842399 2844447 32121715 32121862 :=
  .leaf 2842399 2048 32121715 32121862 (by decide +kernel)
private theorem cell21 : Ranges 2844447 2846495 25531076 25531193 :=
  .leaf 2844447 2048 25531076 25531193 (by decide +kernel)
private theorem cell22 : Ranges 2846495 2848543 32035485 32035632 :=
  .leaf 2846495 2048 32035485 32035632 (by decide +kernel)
private theorem cell23 : Ranges 2848543 2850591 31774806 31774952 :=
  .leaf 2848543 2048 31774806 31774952 (by decide +kernel)
private theorem cell24 : Ranges 2850591 2852639 28254623 28254753 :=
  .leaf 2850591 2048 28254623 28254753 (by decide +kernel)
private theorem cell25 : Ranges 2852639 2854687 30821169 30821311 :=
  .leaf 2852639 2048 30821169 30821311 (by decide +kernel)
private theorem cell26 : Ranges 2854687 2856735 27963514 27963643 :=
  .leaf 2854687 2048 27963514 27963643 (by decide +kernel)
private theorem cell27 : Ranges 2856735 2858783 29872839 29872977 :=
  .leaf 2856735 2048 29872839 29872977 (by decide +kernel)
private theorem cell28 : Ranges 2858783 2860831 28967028 28967162 :=
  .leaf 2858783 2048 28967028 28967162 (by decide +kernel)
private theorem cell29 : Ranges 2860831 2862879 28714135 28714268 :=
  .leaf 2860831 2048 28714135 28714268 (by decide +kernel)
private theorem cell30 : Ranges 2862879 2864927 30400513 30400654 :=
  .leaf 2862879 2048 30400513 30400654 (by decide +kernel)
private theorem cell31 : Ranges 2864927 2866975 32296951 32297101 :=
  .leaf 2864927 2048 32296951 32297101 (by decide +kernel)
theorem curvGroup40 : Ranges 2801439 2866975 983603770 983608243 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
