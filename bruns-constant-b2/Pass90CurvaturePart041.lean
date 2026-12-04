import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2866975 2869023 28169397 28169528 :=
  .leaf 2866975 2048 28169397 28169528 (by decide +kernel)
private theorem cell1 : Ranges 2869023 2871071 27701386 27701515 :=
  .leaf 2869023 2048 27701386 27701515 (by decide +kernel)
private theorem cell2 : Ranges 2871071 2873119 29380070 29380207 :=
  .leaf 2871071 2048 29380070 29380207 (by decide +kernel)
private theorem cell3 : Ranges 2873119 2875167 29985076 29985216 :=
  .leaf 2873119 2048 29985076 29985216 (by decide +kernel)
private theorem cell4 : Ranges 2875167 2877215 26949397 26949523 :=
  .leaf 2875167 2048 26949397 26949523 (by decide +kernel)
private theorem cell5 : Ranges 2877215 2879263 28409733 28409866 :=
  .leaf 2877215 2048 28409733 28409866 (by decide +kernel)
private theorem cell6 : Ranges 2879263 2881311 29224672 29224809 :=
  .leaf 2879263 2048 29224672 29224809 (by decide +kernel)
private theorem cell7 : Ranges 2881311 2883359 29400171 29400309 :=
  .leaf 2881311 2048 29400171 29400309 (by decide +kernel)
private theorem cell8 : Ranges 2883359 2885407 29998316 29998457 :=
  .leaf 2883359 2048 29998316 29998457 (by decide +kernel)
private theorem cell9 : Ranges 2885407 2887455 28472023 28472157 :=
  .leaf 2885407 2048 28472023 28472157 (by decide +kernel)
private theorem cell10 : Ranges 2887455 2889503 30343892 30344035 :=
  .leaf 2887455 2048 30343892 30344035 (by decide +kernel)
private theorem cell11 : Ranges 2889503 2891551 29456026 29456165 :=
  .leaf 2889503 2048 29456026 29456165 (by decide +kernel)
private theorem cell12 : Ranges 2891551 2893599 27722948 27723079 :=
  .leaf 2891551 2048 27722948 27723079 (by decide +kernel)
private theorem cell13 : Ranges 2893599 2895647 28321571 28321705 :=
  .leaf 2893599 2048 28321571 28321705 (by decide +kernel)
private theorem cell14 : Ranges 2895647 2897695 27651272 27651404 :=
  .leaf 2895647 2048 27651272 27651404 (by decide +kernel)
private theorem cell15 : Ranges 2897695 2899743 28457207 28457342 :=
  .leaf 2897695 2048 28457207 28457342 (by decide +kernel)
private theorem cell16 : Ranges 2899743 2901791 31368410 31368559 :=
  .leaf 2899743 2048 31368410 31368559 (by decide +kernel)
private theorem cell17 : Ranges 2901791 2903839 27331297 27331427 :=
  .leaf 2901791 2048 27331297 27331427 (by decide +kernel)
private theorem cell18 : Ranges 2903839 2905887 29815584 29815726 :=
  .leaf 2903839 2048 29815584 29815726 (by decide +kernel)
private theorem cell19 : Ranges 2905887 2907935 29146980 29147119 :=
  .leaf 2905887 2048 29146980 29147119 (by decide +kernel)
private theorem cell20 : Ranges 2907935 2909983 29737236 29737378 :=
  .leaf 2907935 2048 29737236 29737378 (by decide +kernel)
private theorem cell21 : Ranges 2909983 2912031 27607104 27607236 :=
  .leaf 2909983 2048 27607104 27607236 (by decide +kernel)
private theorem cell22 : Ranges 2912031 2914079 27570603 27570735 :=
  .leaf 2912031 2048 27570603 27570735 (by decide +kernel)
private theorem cell23 : Ranges 2914079 2916127 27951940 27952074 :=
  .leaf 2914079 2048 27951940 27952074 (by decide +kernel)
private theorem cell24 : Ranges 2916127 2918175 27915685 27915819 :=
  .leaf 2916127 2048 27915685 27915819 (by decide +kernel)
private theorem cell25 : Ranges 2918175 2920223 31208281 31208431 :=
  .leaf 2918175 2048 31208281 31208431 (by decide +kernel)
private theorem cell26 : Ranges 2920223 2922271 28673758 28673896 :=
  .leaf 2920223 2048 28673758 28673896 (by decide +kernel)
private theorem cell27 : Ranges 2922271 2924319 29051606 29051746 :=
  .leaf 2922271 2048 29051606 29051746 (by decide +kernel)
private theorem cell28 : Ranges 2924319 2926367 29634345 29634488 :=
  .leaf 2924319 2048 29634345 29634488 (by decide +kernel)
private theorem cell29 : Ranges 2926367 2928415 26077344 26077470 :=
  .leaf 2926367 2048 26077344 26077470 (by decide +kernel)
private theorem cell30 : Ranges 2928415 2930463 28523190 28523328 :=
  .leaf 2928415 2048 28523190 28523328 (by decide +kernel)
private theorem cell31 : Ranges 2930463 2932511 28074060 28074196 :=
  .leaf 2930463 2048 28074060 28074196 (by decide +kernel)
theorem curvGroup41 : Ranges 2866975 2932511 919330580 919334945 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
