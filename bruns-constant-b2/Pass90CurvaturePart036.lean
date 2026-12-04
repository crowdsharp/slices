import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2539295 2541343 35322130 35322262 :=
  .leaf 2539295 2048 35322130 35322262 (by decide +kernel)
private theorem cell1 : Ranges 2541343 2543391 36614257 36614393 :=
  .leaf 2541343 2048 36614257 36614393 (by decide +kernel)
private theorem cell2 : Ranges 2543391 2545439 37635149 37635289 :=
  .leaf 2543391 2048 37635149 37635289 (by decide +kernel)
private theorem cell3 : Ranges 2545439 2547487 34896219 34896351 :=
  .leaf 2545439 2048 34896219 34896351 (by decide +kernel)
private theorem cell4 : Ranges 2547487 2549535 39397233 39397380 :=
  .leaf 2547487 2048 39397233 39397380 (by decide +kernel)
private theorem cell5 : Ranges 2549535 2551583 34522305 34522434 :=
  .leaf 2549535 2048 34522305 34522434 (by decide +kernel)
private theorem cell6 : Ranges 2551583 2553631 39547167 39547315 :=
  .leaf 2551583 2048 39547167 39547315 (by decide +kernel)
private theorem cell7 : Ranges 2553631 2555679 38154202 38154346 :=
  .leaf 2553631 2048 38154202 38154346 (by decide +kernel)
private theorem cell8 : Ranges 2555679 2557727 33835246 33835373 :=
  .leaf 2555679 2048 33835246 33835373 (by decide +kernel)
private theorem cell9 : Ranges 2557727 2559775 37774424 37774566 :=
  .leaf 2557727 2048 37774424 37774566 (by decide +kernel)
private theorem cell10 : Ranges 2559775 2561823 38780557 38780703 :=
  .leaf 2559775 2048 38780557 38780703 (by decide +kernel)
private theorem cell11 : Ranges 2561823 2563871 36866298 36866437 :=
  .leaf 2561823 2048 36866298 36866437 (by decide +kernel)
private theorem cell12 : Ranges 2563871 2565919 33370584 33370710 :=
  .leaf 2563871 2048 33370584 33370710 (by decide +kernel)
private theorem cell13 : Ranges 2565919 2567967 38872358 38872505 :=
  .leaf 2565919 2048 38872358 38872505 (by decide +kernel)
private theorem cell14 : Ranges 2567967 2570015 35647537 35647673 :=
  .leaf 2567967 2048 35647537 35647673 (by decide +kernel)
private theorem cell15 : Ranges 2570015 2572063 36912391 36912532 :=
  .leaf 2570015 2048 36912391 36912532 (by decide +kernel)
private theorem cell16 : Ranges 2572063 2574111 36595742 36595881 :=
  .leaf 2572063 2048 36595742 36595881 (by decide +kernel)
private theorem cell17 : Ranges 2574111 2576159 39168603 39168752 :=
  .leaf 2574111 2048 39168603 39168752 (by decide +kernel)
private theorem cell18 : Ranges 2576159 2578207 40159698 40159851 :=
  .leaf 2576159 2048 40159698 40159851 (by decide +kernel)
private theorem cell19 : Ranges 2578207 2580255 34073000 34073131 :=
  .leaf 2578207 2048 34073000 34073131 (by decide +kernel)
private theorem cell20 : Ranges 2580255 2582303 41088788 41088945 :=
  .leaf 2580255 2048 41088788 41088945 (by decide +kernel)
private theorem cell21 : Ranges 2582303 2584351 37107539 37107681 :=
  .leaf 2582303 2048 37107539 37107681 (by decide +kernel)
private theorem cell22 : Ranges 2584351 2586399 34964924 34965058 :=
  .leaf 2584351 2048 34964924 34965058 (by decide +kernel)
private theorem cell23 : Ranges 2586399 2588447 36736896 36737037 :=
  .leaf 2586399 2048 36736896 36737037 (by decide +kernel)
private theorem cell24 : Ranges 2588447 2590495 36682868 36683009 :=
  .leaf 2588447 2048 36682868 36683009 (by decide +kernel)
private theorem cell25 : Ranges 2590495 2592543 33251593 33251721 :=
  .leaf 2590495 2048 33251593 33251721 (by decide +kernel)
private theorem cell26 : Ranges 2592543 2594591 35537673 35537811 :=
  .leaf 2592543 2048 35537673 35537811 (by decide +kernel)
private theorem cell27 : Ranges 2594591 2596639 37817681 37817827 :=
  .leaf 2594591 2048 37817681 37817827 (by decide +kernel)
private theorem cell28 : Ranges 2596639 2598687 35434445 35434583 :=
  .leaf 2596639 2048 35434445 35434583 (by decide +kernel)
private theorem cell29 : Ranges 2598687 2600735 36414821 36414963 :=
  .leaf 2598687 2048 36414821 36414963 (by decide +kernel)
private theorem cell30 : Ranges 2600735 2602783 34812447 34812582 :=
  .leaf 2600735 2048 34812447 34812582 (by decide +kernel)
private theorem cell31 : Ranges 2602783 2604831 34246157 34246290 :=
  .leaf 2602783 2048 34246157 34246290 (by decide +kernel)
theorem curvGroup36 : Ranges 2539295 2604831 1172240932 1172245391 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
