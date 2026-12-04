import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3129119 3131167 25753662 25753803 :=
  .leaf 3129119 2048 25753662 25753803 (by decide +kernel)
private theorem cell1 : Ranges 3131167 3133215 23898987 23899118 :=
  .leaf 3131167 2048 23898987 23899118 (by decide +kernel)
private theorem cell2 : Ranges 3133215 3135263 25327392 25327531 :=
  .leaf 3133215 2048 25327392 25327531 (by decide +kernel)
private theorem cell3 : Ranges 3135263 3137311 24204295 24204428 :=
  .leaf 3135263 2048 24204295 24204428 (by decide +kernel)
private theorem cell4 : Ranges 3137311 3139359 23447163 23447292 :=
  .leaf 3137311 2048 23447163 23447292 (by decide +kernel)
private theorem cell5 : Ranges 3139359 3141407 25598058 25598199 :=
  .leaf 3139359 2048 25598058 25598199 (by decide +kernel)
private theorem cell6 : Ranges 3141407 3143455 24478035 24478170 :=
  .leaf 3141407 2048 24478035 24478170 (by decide +kernel)
private theorem cell7 : Ranges 3143455 3145503 23723868 23723999 :=
  .leaf 3143455 2048 23723868 23723999 (by decide +kernel)
private theorem cell8 : Ranges 3145503 3147551 24419549 24419684 :=
  .leaf 3145503 2048 24419549 24419684 (by decide +kernel)
private theorem cell9 : Ranges 3147551 3149599 24751184 24751322 :=
  .leaf 3147551 2048 24751184 24751322 (by decide +kernel)
private theorem cell10 : Ranges 3149599 3151647 25623162 25623304 :=
  .leaf 3149599 2048 25623162 25623304 (by decide +kernel)
private theorem cell11 : Ranges 3151647 3153695 26493184 26493331 :=
  .leaf 3151647 2048 26493184 26493331 (by decide +kernel)
private theorem cell12 : Ranges 3153695 3155743 25021700 25021839 :=
  .leaf 3153695 2048 25021700 25021839 (by decide +kernel)
private theorem cell13 : Ranges 3155743 3157791 26249250 26249396 :=
  .leaf 3155743 2048 26249250 26249396 (by decide +kernel)
private theorem cell14 : Ranges 3157791 3159839 22086738 22086861 :=
  .leaf 3157791 2048 22086738 22086861 (by decide +kernel)
private theorem cell15 : Ranges 3159839 3161887 23495833 23495964 :=
  .leaf 3159839 2048 23495833 23495964 (by decide +kernel)
private theorem cell16 : Ranges 3161887 3163935 24002991 24003125 :=
  .leaf 3161887 2048 24002991 24003125 (by decide +kernel)
private theorem cell17 : Ranges 3163935 3165983 26300952 26301099 :=
  .leaf 3163935 2048 26300952 26301099 (by decide +kernel)
private theorem cell18 : Ranges 3165983 3168031 26627442 26627591 :=
  .leaf 3165983 2048 26627442 26627591 (by decide +kernel)
private theorem cell19 : Ranges 3168031 3170079 21952988 21953111 :=
  .leaf 3168031 2048 21952988 21953111 (by decide +kernel)
private theorem cell20 : Ranges 3170079 3172127 26562199 26562348 :=
  .leaf 3170079 2048 26562199 26562348 (by decide +kernel)
private theorem cell21 : Ranges 3172127 3174175 24572731 24572869 :=
  .leaf 3172127 2048 24572731 24572869 (by decide +kernel)
private theorem cell22 : Ranges 3174175 3176223 23831285 23831419 :=
  .leaf 3174175 2048 23831285 23831419 (by decide +kernel)
private theorem cell23 : Ranges 3176223 3178271 23446779 23446911 :=
  .leaf 3176223 2048 23446779 23446911 (by decide +kernel)
private theorem cell24 : Ranges 3178271 3180319 22177663 22177788 :=
  .leaf 3178271 2048 22177663 22177788 (by decide +kernel)
private theorem cell25 : Ranges 3180319 3182367 24808600 24808740 :=
  .leaf 3180319 2048 24808600 24808740 (by decide +kernel)
private theorem cell26 : Ranges 3182367 3184415 27080088 27080241 :=
  .leaf 3182367 2048 27080088 27080241 (by decide +kernel)
private theorem cell27 : Ranges 3184415 3186463 23687643 23687778 :=
  .leaf 3184415 2048 23687643 23687778 (by decide +kernel)
private theorem cell28 : Ranges 3186463 3188511 23836344 23836479 :=
  .leaf 3186463 2048 23836344 23836479 (by decide +kernel)
private theorem cell29 : Ranges 3188511 3190559 25748502 25748648 :=
  .leaf 3188511 2048 25748502 25748648 (by decide +kernel)
private theorem cell30 : Ranges 3190559 3192607 23955389 23955525 :=
  .leaf 3190559 2048 23955389 23955525 (by decide +kernel)
private theorem cell31 : Ranges 3192607 3194655 25158284 25158427 :=
  .leaf 3192607 2048 25158284 25158427 (by decide +kernel)
theorem curvGroup45 : Ranges 3129119 3194655 788321940 788326340 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
