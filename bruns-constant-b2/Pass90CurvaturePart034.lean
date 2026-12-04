import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2408223 2410271 37500209 37500335 :=
  .leaf 2408223 2048 37500209 37500335 (by decide +kernel)
private theorem cell1 : Ranges 2410271 2412319 41007561 41007699 :=
  .leaf 2410271 2048 41007561 41007699 (by decide +kernel)
private theorem cell2 : Ranges 2412319 2414367 44797623 44797774 :=
  .leaf 2412319 2048 44797623 44797774 (by decide +kernel)
private theorem cell3 : Ranges 2414367 2416415 42060019 42060162 :=
  .leaf 2414367 2048 42060019 42060162 (by decide +kernel)
private theorem cell4 : Ranges 2416415 2418463 42585082 42585226 :=
  .leaf 2416415 2048 42585082 42585226 (by decide +kernel)
private theorem cell5 : Ranges 2418463 2420511 39566629 39566763 :=
  .leaf 2418463 2048 39566629 39566763 (by decide +kernel)
private theorem cell6 : Ranges 2420511 2422559 44220020 44220172 :=
  .leaf 2420511 2048 44220020 44220172 (by decide +kernel)
private theorem cell7 : Ranges 2422559 2424607 37382506 37382633 :=
  .leaf 2422559 2048 37382506 37382633 (by decide +kernel)
private theorem cell8 : Ranges 2424607 2426655 42023624 42023768 :=
  .leaf 2424607 2048 42023624 42023768 (by decide +kernel)
private theorem cell9 : Ranges 2426655 2428703 40785339 40785479 :=
  .leaf 2426655 2048 40785339 40785479 (by decide +kernel)
private theorem cell10 : Ranges 2428703 2430751 38670483 38670615 :=
  .leaf 2428703 2048 38670483 38670615 (by decide +kernel)
private theorem cell11 : Ranges 2430751 2432799 40072537 40072674 :=
  .leaf 2430751 2048 40072537 40072674 (by decide +kernel)
private theorem cell12 : Ranges 2432799 2434847 40591670 40591810 :=
  .leaf 2432799 2048 40591670 40591810 (by decide +kernel)
private theorem cell13 : Ranges 2434847 2436895 39947679 39947816 :=
  .leaf 2434847 2048 39947679 39947816 (by decide +kernel)
private theorem cell14 : Ranges 2436895 2438943 37555250 37555379 :=
  .leaf 2436895 2048 37555250 37555379 (by decide +kernel)
private theorem cell15 : Ranges 2438943 2440991 42145460 42145606 :=
  .leaf 2438943 2048 42145460 42145606 (by decide +kernel)
private theorem cell16 : Ranges 2440991 2443039 39760298 39760435 :=
  .leaf 2440991 2048 39760298 39760435 (by decide +kernel)
private theorem cell17 : Ranges 2443039 2445087 41434870 41435014 :=
  .leaf 2443039 2048 41434870 41435014 (by decide +kernel)
private theorem cell18 : Ranges 2445087 2447135 39637330 39637467 :=
  .leaf 2445087 2048 39637330 39637467 (by decide +kernel)
private theorem cell19 : Ranges 2447135 2449183 41594767 41594911 :=
  .leaf 2447135 2048 41594767 41594911 (by decide +kernel)
private theorem cell20 : Ranges 2449183 2451231 37783093 37783224 :=
  .leaf 2449183 2048 37783093 37783224 (by decide +kernel)
private theorem cell21 : Ranges 2451231 2453279 44922620 44922776 :=
  .leaf 2451231 2048 44922620 44922776 (by decide +kernel)
private theorem cell22 : Ranges 2453279 2455327 38815987 38816122 :=
  .leaf 2453279 2048 38815987 38816122 (by decide +kernel)
private theorem cell23 : Ranges 2455327 2457375 39902485 39902624 :=
  .leaf 2455327 2048 39902485 39902624 (by decide +kernel)
private theorem cell24 : Ranges 2457375 2459423 41558887 41559032 :=
  .leaf 2457375 2048 41558887 41559032 (by decide +kernel)
private theorem cell25 : Ranges 2459423 2461471 42067582 42067730 :=
  .leaf 2459423 2048 42067582 42067730 (by decide +kernel)
private theorem cell26 : Ranges 2461471 2463519 36573329 36573457 :=
  .leaf 2461471 2048 36573329 36573457 (by decide +kernel)
private theorem cell27 : Ranges 2463519 2465567 43079064 43079215 :=
  .leaf 2463519 2048 43079064 43079215 (by decide +kernel)
private theorem cell28 : Ranges 2465567 2467615 38168818 38168952 :=
  .leaf 2465567 2048 38168818 38168952 (by decide +kernel)
private theorem cell29 : Ranges 2467615 2469663 36972399 36972529 :=
  .leaf 2467615 2048 36972399 36972529 (by decide +kernel)
private theorem cell30 : Ranges 2469663 2471711 40038940 40039081 :=
  .leaf 2469663 2048 40038940 40039081 (by decide +kernel)
private theorem cell31 : Ranges 2471711 2473759 39127357 39127495 :=
  .leaf 2471711 2048 39127357 39127495 (by decide +kernel)
theorem curvGroup34 : Ranges 2408223 2473759 1292349517 1292353975 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
