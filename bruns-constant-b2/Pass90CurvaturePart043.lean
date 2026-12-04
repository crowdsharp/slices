import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2998047 3000095 27696505 27696645 :=
  .leaf 2998047 2048 27696505 27696645 (by decide +kernel)
private theorem cell1 : Ranges 3000095 3002143 25882419 25882550 :=
  .leaf 3000095 2048 25882419 25882550 (by decide +kernel)
private theorem cell2 : Ranges 3002143 3004191 29599315 29599465 :=
  .leaf 3002143 2048 29599315 29599465 (by decide +kernel)
private theorem cell3 : Ranges 3004191 3006239 25817604 25817735 :=
  .leaf 3004191 2048 25817604 25817735 (by decide +kernel)
private theorem cell4 : Ranges 3006239 3008287 27751872 27752013 :=
  .leaf 3006239 2048 27751872 27752013 (by decide +kernel)
private theorem cell5 : Ranges 3008287 3010335 25161692 25161820 :=
  .leaf 3008287 2048 25161692 25161820 (by decide +kernel)
private theorem cell6 : Ranges 3010335 3012383 29841696 29841848 :=
  .leaf 3010335 2048 29841696 29841848 (by decide +kernel)
private theorem cell7 : Ranges 3012383 3014431 26274594 26274728 :=
  .leaf 3012383 2048 26274594 26274728 (by decide +kernel)
private theorem cell8 : Ranges 3014431 3016479 25066815 25066943 :=
  .leaf 3014431 2048 25066815 25066943 (by decide +kernel)
private theorem cell9 : Ranges 3016479 3018527 26599213 26599349 :=
  .leaf 3016479 2048 26599213 26599349 (by decide +kernel)
private theorem cell10 : Ranges 3018527 3020575 25783290 25783422 :=
  .leaf 3018527 2048 25783290 25783422 (by decide +kernel)
private theorem cell11 : Ranges 3020575 3022623 26337550 26337685 :=
  .leaf 3020575 2048 26337550 26337685 (by decide +kernel)
private theorem cell12 : Ranges 3022623 3024671 25134594 25134723 :=
  .leaf 3022623 2048 25134594 25134723 (by decide +kernel)
private theorem cell13 : Ranges 3024671 3026719 27827530 27827673 :=
  .leaf 3024671 2048 27827530 27827673 (by decide +kernel)
private theorem cell14 : Ranges 3026719 3028767 28180730 28180875 :=
  .leaf 3026719 2048 28180730 28180875 (by decide +kernel)
private theorem cell15 : Ranges 3028767 3030815 25038825 25038954 :=
  .leaf 3028767 2048 25038825 25038954 (by decide +kernel)
private theorem cell16 : Ranges 3030815 3032863 25977067 25977201 :=
  .leaf 3030815 2048 25977067 25977201 (by decide +kernel)
private theorem cell17 : Ranges 3032863 3034911 27299710 27299851 :=
  .leaf 3032863 2048 27299710 27299851 (by decide +kernel)
private theorem cell18 : Ranges 3034911 3036959 23591018 23591140 :=
  .leaf 3034911 2048 23591018 23591140 (by decide +kernel)
private theorem cell19 : Ranges 3036959 3039007 27231350 27231491 :=
  .leaf 3036959 2048 27231350 27231491 (by decide +kernel)
private theorem cell20 : Ranges 3039007 3041055 25846087 25846221 :=
  .leaf 3039007 2048 25846087 25846221 (by decide +kernel)
private theorem cell21 : Ranges 3041055 3043103 26969692 26969832 :=
  .leaf 3041055 2048 26969692 26969832 (by decide +kernel)
private theorem cell22 : Ranges 3043103 3045151 27321931 27322073 :=
  .leaf 3043103 2048 27321931 27322073 (by decide +kernel)
private theorem cell23 : Ranges 3045151 3047199 25364809 25364941 :=
  .leaf 3045151 2048 25364809 25364941 (by decide +kernel)
private theorem cell24 : Ranges 3047199 3049247 25334357 25334489 :=
  .leaf 3047199 2048 25334357 25334489 (by decide +kernel)
private theorem cell25 : Ranges 3049247 3051295 26068499 26068635 :=
  .leaf 3049247 2048 26068499 26068635 (by decide +kernel)
private theorem cell26 : Ranges 3051295 3053343 26800184 26800324 :=
  .leaf 3051295 2048 26800184 26800324 (by decide +kernel)
private theorem cell27 : Ranges 3053343 3055391 24856306 24856436 :=
  .leaf 3053343 2048 24856306 24856436 (by decide +kernel)
private theorem cell28 : Ranges 3055391 3057439 25016329 25016460 :=
  .leaf 3055391 2048 25016329 25016460 (by decide +kernel)
private theorem cell29 : Ranges 3057439 3059487 28035502 28035649 :=
  .leaf 3057439 2048 28035502 28035649 (by decide +kernel)
private theorem cell30 : Ranges 3059487 3061535 25714234 25714369 :=
  .leaf 3059487 2048 25714234 25714369 (by decide +kernel)
private theorem cell31 : Ranges 3061535 3063583 25683598 25683733 :=
  .leaf 3061535 2048 25683598 25683733 (by decide +kernel)
theorem curvGroup43 : Ranges 2998047 3063583 845104917 845109273 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
