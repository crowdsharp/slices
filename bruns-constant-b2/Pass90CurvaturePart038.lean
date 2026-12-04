import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2670367 2672415 33139380 33139515 :=
  .leaf 2670367 2048 33139380 33139515 (by decide +kernel)
private theorem cell1 : Ranges 2672415 2674463 32846812 32846946 :=
  .leaf 2672415 2048 32846812 32846946 (by decide +kernel)
private theorem cell2 : Ranges 2674463 2676511 35493482 35493627 :=
  .leaf 2674463 2048 35493482 35493627 (by decide +kernel)
private theorem cell3 : Ranges 2676511 2678559 32265782 32265914 :=
  .leaf 2676511 2048 32265782 32265914 (by decide +kernel)
private theorem cell4 : Ranges 2678559 2680607 34416263 34416404 :=
  .leaf 2678559 2048 34416263 34416404 (by decide +kernel)
private theorem cell5 : Ranges 2680607 2682655 33880229 33880368 :=
  .leaf 2680607 2048 33880229 33880368 (by decide +kernel)
private theorem cell6 : Ranges 2682655 2684703 32858109 32858244 :=
  .leaf 2682655 2048 32858109 32858244 (by decide +kernel)
private theorem cell7 : Ranges 2684703 2686751 33542001 33542139 :=
  .leaf 2684703 2048 33542001 33542139 (by decide +kernel)
private theorem cell8 : Ranges 2686751 2688799 34464635 34464777 :=
  .leaf 2686751 2048 34464635 34464777 (by decide +kernel)
private theorem cell9 : Ranges 2688799 2690847 36111962 36112111 :=
  .leaf 2688799 2048 36111962 36112111 (by decide +kernel)
private theorem cell10 : Ranges 2690847 2692895 33155581 33155718 :=
  .leaf 2690847 2048 33155581 33155718 (by decide +kernel)
private theorem cell11 : Ranges 2692895 2694943 35283038 35283184 :=
  .leaf 2692895 2048 35283038 35283184 (by decide +kernel)
private theorem cell12 : Ranges 2694943 2696991 32096296 32096429 :=
  .leaf 2694943 2048 32096296 32096429 (by decide +kernel)
private theorem cell13 : Ranges 2696991 2699039 34943436 34943581 :=
  .leaf 2696991 2048 34943436 34943581 (by decide +kernel)
private theorem cell14 : Ranges 2699039 2701087 32968989 32969126 :=
  .leaf 2699039 2048 32968989 32969126 (by decide +kernel)
private theorem cell15 : Ranges 2701087 2703135 31240875 31241005 :=
  .leaf 2701087 2048 31240875 31241005 (by decide +kernel)
private theorem cell16 : Ranges 2703135 2705183 35753220 35753369 :=
  .leaf 2703135 2048 35753220 35753369 (by decide +kernel)
private theorem cell17 : Ranges 2705183 2707231 32829029 32829166 :=
  .leaf 2705183 2048 32829029 32829166 (by decide +kernel)
private theorem cell18 : Ranges 2707231 2709279 34457648 34457792 :=
  .leaf 2707231 2048 34457648 34457792 (by decide +kernel)
private theorem cell19 : Ranges 2709279 2711327 31542292 31542424 :=
  .leaf 2709279 2048 31542292 31542424 (by decide +kernel)
private theorem cell20 : Ranges 2711327 2713375 34360947 34361091 :=
  .leaf 2711327 2048 34360947 34361091 (by decide +kernel)
private theorem cell21 : Ranges 2713375 2715423 32644476 32644613 :=
  .leaf 2713375 2048 32644476 32644613 (by decide +kernel)
private theorem cell22 : Ranges 2715423 2717471 34501881 34502027 :=
  .leaf 2715423 2048 34501881 34502027 (by decide +kernel)
private theorem cell23 : Ranges 2717471 2719519 36828989 36829144 :=
  .leaf 2717471 2048 36828989 36829144 (by decide +kernel)
private theorem cell24 : Ranges 2719519 2721567 29896694 29896820 :=
  .leaf 2719519 2048 29896694 29896820 (by decide +kernel)
private theorem cell25 : Ranges 2721567 2723615 31275129 31275261 :=
  .leaf 2721567 2048 31275129 31275261 (by decide +kernel)
private theorem cell26 : Ranges 2723615 2725663 30761154 30761284 :=
  .leaf 2723615 2048 30761154 30761284 (by decide +kernel)
private theorem cell27 : Ranges 2725663 2727711 30008715 30008842 :=
  .leaf 2725663 2048 30008715 30008842 (by decide +kernel)
private theorem cell28 : Ranges 2727711 2729759 33976531 33976675 :=
  .leaf 2727711 2048 33976531 33976675 (by decide +kernel)
private theorem cell29 : Ranges 2729759 2731807 31807886 31808021 :=
  .leaf 2729759 2048 31807886 31808021 (by decide +kernel)
private theorem cell30 : Ranges 2731807 2733855 32706586 32706725 :=
  .leaf 2731807 2048 32706586 32706725 (by decide +kernel)
private theorem cell31 : Ranges 2733855 2735903 29605737 29605863 :=
  .leaf 2733855 2048 29605737 29605863 (by decide +kernel)
theorem curvGroup38 : Ranges 2670367 2735903 1061663784 1061668205 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
