import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2735903 2737951 29095292 29095416 :=
  .leaf 2735903 2048 29095292 29095416 (by decide +kernel)
private theorem cell1 : Ranges 2737951 2739999 34443886 34444033 :=
  .leaf 2737951 2048 34443886 34444033 (by decide +kernel)
private theorem cell2 : Ranges 2739999 2742047 34161016 34161162 :=
  .leaf 2739999 2048 34161016 34161162 (by decide +kernel)
private theorem cell3 : Ranges 2742047 2744095 32946439 32946580 :=
  .leaf 2742047 2048 32946439 32946580 (by decide +kernel)
private theorem cell4 : Ranges 2744095 2746143 30333944 30334075 :=
  .leaf 2744095 2048 30333944 30334075 (by decide +kernel)
private theorem cell5 : Ranges 2746143 2748191 34484923 34485071 :=
  .leaf 2746143 2048 34484923 34485071 (by decide +kernel)
private theorem cell6 : Ranges 2748191 2750239 28155002 28155123 :=
  .leaf 2748191 2048 28155002 28155123 (by decide +kernel)
private theorem cell7 : Ranges 2750239 2752287 34156784 34156931 :=
  .leaf 2750239 2048 34156784 34156931 (by decide +kernel)
private theorem cell8 : Ranges 2752287 2754335 29701396 29701524 :=
  .leaf 2752287 2048 29701396 29701524 (by decide +kernel)
private theorem cell9 : Ranges 2754335 2756383 30586677 30586809 :=
  .leaf 2754335 2048 30586677 30586809 (by decide +kernel)
private theorem cell10 : Ranges 2756383 2758431 32859476 32859618 :=
  .leaf 2756383 2048 32859476 32859618 (by decide +kernel)
private theorem cell11 : Ranges 2758431 2760479 32581526 32581667 :=
  .leaf 2758431 2048 32581526 32581667 (by decide +kernel)
private theorem cell12 : Ranges 2760479 2762527 34382538 34382687 :=
  .leaf 2760479 2048 34382538 34382687 (by decide +kernel)
private theorem cell13 : Ranges 2762527 2764575 31109923 31110058 :=
  .leaf 2762527 2048 31109923 31110058 (by decide +kernel)
private theorem cell14 : Ranges 2764575 2766623 31296591 31296727 :=
  .leaf 2764575 2048 31296591 31296727 (by decide +kernel)
private theorem cell15 : Ranges 2766623 2768671 34010825 34010973 :=
  .leaf 2766623 2048 34010825 34010973 (by decide +kernel)
private theorem cell16 : Ranges 2768671 2770719 28227662 28227785 :=
  .leaf 2768671 2048 28227662 28227785 (by decide +kernel)
private theorem cell17 : Ranges 2770719 2772767 33459838 33459984 :=
  .leaf 2770719 2048 33459838 33459984 (by decide +kernel)
private theorem cell18 : Ranges 2772767 2774815 32039371 32039511 :=
  .leaf 2772767 2048 32039371 32039511 (by decide +kernel)
private theorem cell19 : Ranges 2774815 2776863 29482411 29482540 :=
  .leaf 2774815 2048 29482411 29482540 (by decide +kernel)
private theorem cell20 : Ranges 2776863 2778911 32408659 32408801 :=
  .leaf 2776863 2048 32408659 32408801 (by decide +kernel)
private theorem cell21 : Ranges 2778911 2780959 29856207 29856338 :=
  .leaf 2778911 2048 29856207 29856338 (by decide +kernel)
private theorem cell22 : Ranges 2780959 2783007 31409153 31409291 :=
  .leaf 2780959 2048 31409153 31409291 (by decide +kernel)
private theorem cell23 : Ranges 2783007 2785055 33864811 33864960 :=
  .leaf 2783007 2048 33864811 33864960 (by decide +kernel)
private theorem cell24 : Ranges 2785055 2787103 30641418 30641553 :=
  .leaf 2785055 2048 30641418 30641553 (by decide +kernel)
private theorem cell25 : Ranges 2787103 2789151 29240788 29240917 :=
  .leaf 2787103 2048 29240788 29240917 (by decide +kernel)
private theorem cell26 : Ranges 2789151 2791199 29199478 29199607 :=
  .leaf 2789151 2048 29199478 29199607 (by decide +kernel)
private theorem cell27 : Ranges 2791199 2793247 33454361 33454509 :=
  .leaf 2791199 2048 33454361 33454509 (by decide +kernel)
private theorem cell28 : Ranges 2793247 2795295 29570982 29571113 :=
  .leaf 2793247 2048 29570982 29571113 (by decide +kernel)
private theorem cell29 : Ranges 2795295 2797343 29080597 29080726 :=
  .leaf 2795295 2048 29080597 29080726 (by decide +kernel)
private theorem cell30 : Ranges 2797343 2799391 33317476 33317624 :=
  .leaf 2797343 2048 33317476 33317624 (by decide +kernel)
private theorem cell31 : Ranges 2799391 2801439 31924534 31924677 :=
  .leaf 2799391 2048 31924534 31924677 (by decide +kernel)
theorem curvGroup39 : Ranges 2735903 2801439 1011483984 1011488390 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
