import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2932511 2934559 26181982 26182109 :=
  .leaf 2932511 2048 26181982 26182109 (by decide +kernel)
private theorem cell1 : Ranges 2934559 2936607 30265354 30265501 :=
  .leaf 2934559 2048 30265354 30265501 (by decide +kernel)
private theorem cell2 : Ranges 2936607 2938655 30020555 30020701 :=
  .leaf 2936607 2048 30020555 30020701 (by decide +kernel)
private theorem cell3 : Ranges 2938655 2940703 28134253 28134390 :=
  .leaf 2938655 2048 28134253 28134390 (by decide +kernel)
private theorem cell4 : Ranges 2940703 2942751 25635616 25635741 :=
  .leaf 2940703 2048 25635616 25635741 (by decide +kernel)
private theorem cell5 : Ranges 2942751 2944799 27444602 27444736 :=
  .leaf 2942751 2048 27444602 27444736 (by decide +kernel)
private theorem cell6 : Ranges 2944799 2946847 27410423 27410557 :=
  .leaf 2944799 2048 27410423 27410557 (by decide +kernel)
private theorem cell7 : Ranges 2946847 2948895 26557502 26557632 :=
  .leaf 2946847 2048 26557502 26557632 (by decide +kernel)
private theorem cell8 : Ranges 2948895 2950943 29788142 29788288 :=
  .leaf 2948895 2048 29788142 29788288 (by decide +kernel)
private theorem cell9 : Ranges 2950943 2952991 29749371 29749517 :=
  .leaf 2950943 2048 29749371 29749517 (by decide +kernel)
private theorem cell10 : Ranges 2952991 2955039 25640193 25640319 :=
  .leaf 2952991 2048 25640193 25640319 (by decide +kernel)
private theorem cell11 : Ranges 2955039 2957087 26014986 26015114 :=
  .leaf 2955039 2048 26014986 26015114 (by decide +kernel)
private theorem cell12 : Ranges 2957087 2959135 26588989 26589120 :=
  .leaf 2957087 2048 26588989 26589120 (by decide +kernel)
private theorem cell13 : Ranges 2959135 2961183 28987198 28987341 :=
  .leaf 2959135 2048 28987198 28987341 (by decide +kernel)
private theorem cell14 : Ranges 2961183 2963231 28747612 28747754 :=
  .leaf 2961183 2048 28747612 28747754 (by decide +kernel)
private theorem cell15 : Ranges 2963231 2965279 28710644 28710786 :=
  .leaf 2963231 2048 28710644 28710786 (by decide +kernel)
private theorem cell16 : Ranges 2965279 2967327 27866248 27866386 :=
  .leaf 2965279 2048 27866248 27866386 (by decide +kernel)
private theorem cell17 : Ranges 2967327 2969375 29040631 29040775 :=
  .leaf 2967327 2048 29040631 29040775 (by decide +kernel)
private theorem cell18 : Ranges 2969375 2971423 27794343 27794482 :=
  .leaf 2969375 2048 27794343 27794482 (by decide +kernel)
private theorem cell19 : Ranges 2971423 2973471 26550701 26550833 :=
  .leaf 2971423 2048 26550701 26550833 (by decide +kernel)
private theorem cell20 : Ranges 2973471 2975519 27922688 27922827 :=
  .leaf 2973471 2048 27922688 27922827 (by decide +kernel)
private theorem cell21 : Ranges 2975519 2977567 25480399 25480526 :=
  .leaf 2975519 2048 25480399 25480526 (by decide +kernel)
private theorem cell22 : Ranges 2977567 2979615 27651965 27652103 :=
  .leaf 2977567 2048 27651965 27652103 (by decide +kernel)
private theorem cell23 : Ranges 2979615 2981663 29617716 29617864 :=
  .leaf 2979615 2048 29617716 29617864 (by decide +kernel)
private theorem cell24 : Ranges 2981663 2983711 28779820 28779964 :=
  .leaf 2981663 2048 28779820 28779964 (by decide +kernel)
private theorem cell25 : Ranges 2983711 2985759 28542837 28542980 :=
  .leaf 2983711 2048 28542837 28542980 (by decide +kernel)
private theorem cell26 : Ranges 2985759 2987807 25916164 25916294 :=
  .leaf 2985759 2048 25916164 25916294 (by decide +kernel)
private theorem cell27 : Ranges 2987807 2989855 25485201 25485329 :=
  .leaf 2987807 2048 25485201 25485329 (by decide +kernel)
private theorem cell28 : Ranges 2989855 2991903 27240478 27240615 :=
  .leaf 2989855 2048 27240478 27240615 (by decide +kernel)
private theorem cell29 : Ranges 2991903 2993951 28199456 28199598 :=
  .leaf 2991903 2048 28199456 28199598 (by decide +kernel)
private theorem cell30 : Ranges 2993951 2995999 26378354 26378487 :=
  .leaf 2993951 2048 26378354 26378487 (by decide +kernel)
private theorem cell31 : Ranges 2995999 2998047 29117471 29117618 :=
  .leaf 2995999 2048 29117471 29117618 (by decide +kernel)
theorem curvGroup42 : Ranges 2932511 2998047 887461894 887466287 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
