import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2604831 2606879 33169375 33169505 :=
  .leaf 2604831 2048 33169375 33169505 (by decide +kernel)
private theorem cell1 : Ranges 2606879 2608927 34917474 34917610 :=
  .leaf 2606879 2048 34917474 34917610 (by decide +kernel)
private theorem cell2 : Ranges 2608927 2610975 35123012 35123149 :=
  .leaf 2608927 2048 35123012 35123149 (by decide +kernel)
private theorem cell3 : Ranges 2610975 2613023 36607606 36607749 :=
  .leaf 2610975 2048 36607606 36607749 (by decide +kernel)
private theorem cell4 : Ranges 2613023 2615071 35787177 35787317 :=
  .leaf 2613023 2048 35787177 35787317 (by decide +kernel)
private theorem cell5 : Ranges 2615071 2617119 37778038 37778186 :=
  .leaf 2615071 2048 37778038 37778186 (by decide +kernel)
private theorem cell6 : Ranges 2617119 2619167 34919700 34919837 :=
  .leaf 2617119 2048 34919700 34919837 (by decide +kernel)
private theorem cell7 : Ranges 2619167 2621215 32831159 32831288 :=
  .leaf 2619167 2048 32831159 32831288 (by decide +kernel)
private theorem cell8 : Ranges 2621215 2623263 35070106 35070244 :=
  .leaf 2621215 2048 35070106 35070244 (by decide +kernel)
private theorem cell9 : Ranges 2623263 2625311 36796359 36796504 :=
  .leaf 2623263 2048 36796359 36796504 (by decide +kernel)
private theorem cell10 : Ranges 2625311 2627359 32181267 32181394 :=
  .leaf 2625311 2048 32181267 32181394 (by decide +kernel)
private theorem cell11 : Ranges 2627359 2629407 32894611 32894741 :=
  .leaf 2627359 2048 32894611 32894741 (by decide +kernel)
private theorem cell12 : Ranges 2629407 2631455 39163571 39163726 :=
  .leaf 2629407 2048 39163571 39163726 (by decide +kernel)
private theorem cell13 : Ranges 2631455 2633503 39610262 39610419 :=
  .leaf 2631455 2048 39610262 39610419 (by decide +kernel)
private theorem cell14 : Ranges 2633503 2635551 31995868 31995995 :=
  .leaf 2633503 2048 31995868 31995995 (by decide +kernel)
private theorem cell15 : Ranges 2635551 2637599 33709885 33710019 :=
  .leaf 2635551 2048 33709885 33710019 (by decide +kernel)
private theorem cell16 : Ranges 2637599 2639647 33158289 33158421 :=
  .leaf 2637599 2048 33158289 33158421 (by decide +kernel)
private theorem cell17 : Ranges 2639647 2641695 37373316 37373466 :=
  .leaf 2639647 2048 37373316 37373466 (by decide +kernel)
private theorem cell18 : Ranges 2641695 2643743 34564412 34564550 :=
  .leaf 2641695 2048 34564412 34564550 (by decide +kernel)
private theorem cell19 : Ranges 2643743 2645791 36015205 36015349 :=
  .leaf 2643743 2048 36015205 36015349 (by decide +kernel)
private theorem cell20 : Ranges 2645791 2647839 34466021 34466159 :=
  .leaf 2645791 2048 34466021 34466159 (by decide +kernel)
private theorem cell21 : Ranges 2647839 2649887 34915657 34915797 :=
  .leaf 2647839 2048 34915657 34915797 (by decide +kernel)
private theorem cell22 : Ranges 2649887 2651935 35860520 35860664 :=
  .leaf 2649887 2048 35860520 35860664 (by decide +kernel)
private theorem cell23 : Ranges 2651935 2653983 33073555 33073688 :=
  .leaf 2651935 2048 33073555 33073688 (by decide +kernel)
private theorem cell24 : Ranges 2653983 2656031 35757702 35757846 :=
  .leaf 2653983 2048 35757702 35757846 (by decide +kernel)
private theorem cell25 : Ranges 2656031 2658079 36947138 36947287 :=
  .leaf 2656031 2048 36947138 36947287 (by decide +kernel)
private theorem cell26 : Ranges 2658079 2660127 34912847 34912988 :=
  .leaf 2658079 2048 34912847 34912988 (by decide +kernel)
private theorem cell27 : Ranges 2660127 2662175 33377954 33378089 :=
  .leaf 2660127 2048 33377954 33378089 (by decide +kernel)
private theorem cell28 : Ranges 2662175 2664223 32588353 32588485 :=
  .leaf 2662175 2048 32588353 32588485 (by decide +kernel)
private theorem cell29 : Ranges 2664223 2666271 36489730 36489878 :=
  .leaf 2664223 2048 36489730 36489878 (by decide +kernel)
private theorem cell30 : Ranges 2666271 2668319 32987926 32988060 :=
  .leaf 2666271 2048 32987926 32988060 (by decide +kernel)
private theorem cell31 : Ranges 2668319 2670367 29747092 29747213 :=
  .leaf 2668319 2048 29747092 29747213 (by decide +kernel)
theorem curvGroup37 : Ranges 2604831 2670367 1114791187 1114795623 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
