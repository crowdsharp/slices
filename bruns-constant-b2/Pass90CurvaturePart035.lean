import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2473759 2475807 36518220 36518349 :=
  .leaf 2473759 2048 36518220 36518349 (by decide +kernel)
private theorem cell1 : Ranges 2475807 2477855 39572423 39572563 :=
  .leaf 2475807 2048 39572423 39572563 (by decide +kernel)
private theorem cell2 : Ranges 2477855 2479903 39228021 39228160 :=
  .leaf 2477855 2048 39228021 39228160 (by decide +kernel)
private theorem cell3 : Ranges 2479903 2481951 38604666 38604803 :=
  .leaf 2479903 2048 38604666 38604803 (by decide +kernel)
private theorem cell4 : Ranges 2481951 2483999 36857992 36858123 :=
  .leaf 2481951 2048 36857992 36858123 (by decide +kernel)
private theorem cell5 : Ranges 2483999 2486047 40452798 40452943 :=
  .leaf 2483999 2048 40452798 40452943 (by decide +kernel)
private theorem cell6 : Ranges 2486047 2488095 42635155 42635307 :=
  .leaf 2486047 2048 42635155 42635307 (by decide +kernel)
private theorem cell7 : Ranges 2488095 2490143 38089010 38089146 :=
  .leaf 2488095 2048 38089010 38089146 (by decide +kernel)
private theorem cell8 : Ranges 2490143 2492191 37750907 37751042 :=
  .leaf 2490143 2048 37750907 37751042 (by decide +kernel)
private theorem cell9 : Ranges 2492191 2494239 36574757 36574888 :=
  .leaf 2492191 2048 36574757 36574888 (by decide +kernel)
private theorem cell10 : Ranges 2494239 2496287 39587233 39587377 :=
  .leaf 2494239 2048 39587233 39587377 (by decide +kernel)
private theorem cell11 : Ranges 2496287 2498335 40082363 40082507 :=
  .leaf 2496287 2048 40082363 40082507 (by decide +kernel)
private theorem cell12 : Ranges 2498335 2500383 38075517 38075654 :=
  .leaf 2498335 2048 38075517 38075654 (by decide +kernel)
private theorem cell13 : Ranges 2500383 2502431 40235500 40235645 :=
  .leaf 2500383 2048 40235500 40235645 (by decide +kernel)
private theorem cell14 : Ranges 2502431 2504479 37682106 37682242 :=
  .leaf 2502431 2048 37682106 37682242 (by decide +kernel)
private theorem cell15 : Ranges 2504479 2506527 39009818 39009959 :=
  .leaf 2504479 2048 39009818 39009959 (by decide +kernel)
private theorem cell16 : Ranges 2506527 2508575 38121246 38121384 :=
  .leaf 2506527 2048 38121246 38121384 (by decide +kernel)
private theorem cell17 : Ranges 2508575 2510623 37786121 37786259 :=
  .leaf 2508575 2048 37786121 37786259 (by decide +kernel)
private theorem cell18 : Ranges 2510623 2512671 39381486 39381629 :=
  .leaf 2510623 2048 39381486 39381629 (by decide +kernel)
private theorem cell19 : Ranges 2512671 2514719 39596764 39596909 :=
  .leaf 2512671 2048 39596764 39596909 (by decide +kernel)
private theorem cell20 : Ranges 2514719 2516767 35145928 35146056 :=
  .leaf 2514719 2048 35145928 35146056 (by decide +kernel)
private theorem cell21 : Ranges 2516767 2518815 35639315 35639445 :=
  .leaf 2516767 2048 35639315 35639445 (by decide +kernel)
private theorem cell22 : Ranges 2518815 2520863 38870702 38870844 :=
  .leaf 2518815 2048 38870702 38870844 (by decide +kernel)
private theorem cell23 : Ranges 2520863 2522911 37716467 37716605 :=
  .leaf 2520863 2048 37716467 37716605 (by decide +kernel)
private theorem cell24 : Ranges 2522911 2524959 43664046 43664206 :=
  .leaf 2522911 2048 43664046 43664206 (by decide +kernel)
private theorem cell25 : Ranges 2524959 2527007 38693726 38693868 :=
  .leaf 2524959 2048 38693726 38693868 (by decide +kernel)
private theorem cell26 : Ranges 2527007 2529055 34824828 34824957 :=
  .leaf 2527007 2048 34824828 34824957 (by decide +kernel)
private theorem cell27 : Ranges 2529055 2531103 42924201 42924359 :=
  .leaf 2529055 2048 42924201 42924359 (by decide +kernel)
private theorem cell28 : Ranges 2531103 2533151 36348924 36349058 :=
  .leaf 2531103 2048 36348924 36349058 (by decide +kernel)
private theorem cell29 : Ranges 2533151 2535199 37917400 37917540 :=
  .leaf 2533151 2048 37917400 37917540 (by decide +kernel)
private theorem cell30 : Ranges 2535199 2537247 34886616 34886745 :=
  .leaf 2535199 2048 34886616 34886745 (by decide +kernel)
private theorem cell31 : Ranges 2537247 2539295 37533905 37534044 :=
  .leaf 2537247 2048 37533905 37534044 (by decide +kernel)
theorem curvGroup35 : Ranges 2473759 2539295 1230008161 1230012616 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
