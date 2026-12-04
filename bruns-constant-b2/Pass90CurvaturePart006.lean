import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 573215 575263 656967930 656968112 :=
  .leaf 573215 2048 656967930 656968112 (by decide +kernel)
private theorem cell1 : Ranges 575263 577311 652673553 652673739 :=
  .leaf 575263 2048 652673553 652673739 (by decide +kernel)
private theorem cell2 : Ranges 577311 579359 648466610 648466793 :=
  .leaf 577311 2048 648466610 648466793 (by decide +kernel)
private theorem cell3 : Ranges 579359 581407 669266289 669266468 :=
  .leaf 579359 2048 669266289 669266468 (by decide +kernel)
private theorem cell4 : Ranges 581407 583455 639991090 639991268 :=
  .leaf 581407 2048 639991090 639991268 (by decide +kernel)
private theorem cell5 : Ranges 583455 585503 627602220 627602386 :=
  .leaf 583455 2048 627602220 627602386 (by decide +kernel)
private theorem cell6 : Ranges 585503 587551 697368395 697368581 :=
  .leaf 585503 2048 697368395 697368581 (by decide +kernel)
private theorem cell7 : Ranges 587551 589599 623736318 623736483 :=
  .leaf 587551 2048 623736318 623736483 (by decide +kernel)
private theorem cell8 : Ranges 589599 591647 571074547 571074702 :=
  .leaf 589599 2048 571074547 571074702 (by decide +kernel)
private theorem cell9 : Ranges 591647 593695 659876198 659876372 :=
  .leaf 591647 2048 659876198 659876372 (by decide +kernel)
private theorem cell10 : Ranges 593695 595743 623687242 623687406 :=
  .leaf 593695 2048 623687242 623687406 (by decide +kernel)
private theorem cell11 : Ranges 595743 597791 611803837 611804000 :=
  .leaf 595743 2048 611803837 611804000 (by decide +kernel)
private theorem cell12 : Ranges 597791 599839 576383341 576383496 :=
  .leaf 597791 2048 576383341 576383496 (by decide +kernel)
private theorem cell13 : Ranges 599839 601887 604197789 604197953 :=
  .leaf 599839 2048 604197789 604197953 (by decide +kernel)
private theorem cell14 : Ranges 601887 603935 635450049 635450222 :=
  .leaf 601887 2048 635450049 635450222 (by decide +kernel)
private theorem cell15 : Ranges 603935 605983 577228769 577228927 :=
  .leaf 603935 2048 577228769 577228927 (by decide +kernel)
private theorem cell16 : Ranges 605983 608031 592918503 592918663 :=
  .leaf 605983 2048 592918503 592918663 (by decide +kernel)
private theorem cell17 : Ranges 608031 610079 604559963 604560130 :=
  .leaf 608031 2048 604559963 604560130 (by decide +kernel)
private theorem cell18 : Ranges 610079 612127 589321701 589321862 :=
  .leaf 610079 2048 589321701 589321862 (by decide +kernel)
private theorem cell19 : Ranges 612127 614175 581954973 581955132 :=
  .leaf 612127 2048 581954973 581955132 (by decide +kernel)
private theorem cell20 : Ranges 614175 616223 582052979 582053138 :=
  .leaf 614175 2048 582052979 582053138 (by decide +kernel)
private theorem cell21 : Ranges 616223 618271 604769594 604769764 :=
  .leaf 616223 2048 604769594 604769764 (by decide +kernel)
private theorem cell22 : Ranges 618271 620319 541634787 541634937 :=
  .leaf 618271 2048 541634787 541634937 (by decide +kernel)
private theorem cell23 : Ranges 620319 622367 571554480 571554639 :=
  .leaf 620319 2048 571554480 571554639 (by decide +kernel)
private theorem cell24 : Ranges 622367 624415 549680173 549680332 :=
  .leaf 622367 2048 549680173 549680332 (by decide +kernel)
private theorem cell25 : Ranges 624415 626463 521011415 521011563 :=
  .leaf 624415 2048 521011415 521011563 (by decide +kernel)
private theorem cell26 : Ranges 626463 628511 543156925 543157079 :=
  .leaf 626463 2048 543156925 543157079 (by decide +kernel)
private theorem cell27 : Ranges 628511 630559 514647789 514647937 :=
  .leaf 628511 2048 514647789 514647937 (by decide +kernel)
private theorem cell28 : Ranges 630559 632607 572368223 572368394 :=
  .leaf 630559 2048 572368223 572368394 (by decide +kernel)
private theorem cell29 : Ranges 632607 634655 547599075 547599235 :=
  .leaf 632607 2048 547599075 547599235 (by decide +kernel)
private theorem cell30 : Ranges 634655 636703 547961077 547961236 :=
  .leaf 634655 2048 547961077 547961236 (by decide +kernel)
private theorem cell31 : Ranges 636703 638751 502603254 502603400 :=
  .leaf 636703 2048 502603254 502603400 (by decide +kernel)
theorem curvGroup6 : Ranges 573215 638751 19043569088 19043574349 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
