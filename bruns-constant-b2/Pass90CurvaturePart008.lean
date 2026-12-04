import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 704287 706335 460780134 460780292 :=
  .leaf 704287 2048 460780134 460780292 (by decide +kernel)
private theorem cell1 : Ranges 706335 708383 466938702 466938863 :=
  .leaf 706335 2048 466938702 466938863 (by decide +kernel)
private theorem cell2 : Ranges 708383 710431 418318546 418318691 :=
  .leaf 708383 2048 418318546 418318691 (by decide +kernel)
private theorem cell3 : Ranges 710431 712479 453491750 453491908 :=
  .leaf 710431 2048 453491750 453491908 (by decide +kernel)
private theorem cell4 : Ranges 712479 714527 411129554 411129699 :=
  .leaf 712479 2048 411129554 411129699 (by decide +kernel)
private theorem cell5 : Ranges 714527 716575 440134035 440134190 :=
  .leaf 714527 2048 440134035 440134190 (by decide +kernel)
private theorem cell6 : Ranges 716575 718623 398275310 398275451 :=
  .leaf 716575 2048 398275310 398275451 (by decide +kernel)
private theorem cell7 : Ranges 718623 720671 415807541 415807689 :=
  .leaf 718623 2048 415807541 415807689 (by decide +kernel)
private theorem cell8 : Ranges 720671 722719 444448042 444448201 :=
  .leaf 720671 2048 444448042 444448201 (by decide +kernel)
private theorem cell9 : Ranges 722719 724767 450410195 450410357 :=
  .leaf 722719 2048 450410195 450410357 (by decide +kernel)
private theorem cell10 : Ranges 724767 726815 414842412 414842563 :=
  .leaf 724767 2048 414842412 414842563 (by decide +kernel)
private theorem cell11 : Ranges 726815 728863 407205810 407205959 :=
  .leaf 726815 2048 407205810 407205959 (by decide +kernel)
private theorem cell12 : Ranges 728863 730911 421529986 421530140 :=
  .leaf 728863 2048 421529986 421530140 (by decide +kernel)
private theorem cell13 : Ranges 730911 732959 408444050 408444200 :=
  .leaf 730911 2048 408444050 408444200 (by decide +kernel)
private theorem cell14 : Ranges 732959 735007 414444625 414444778 :=
  .leaf 732959 2048 414444625 414444778 (by decide +kernel)
private theorem cell15 : Ranges 735007 737055 409678169 409678321 :=
  .leaf 735007 2048 409678169 409678321 (by decide +kernel)
private theorem cell16 : Ranges 737055 739103 410209562 410209716 :=
  .leaf 737055 2048 410209562 410209716 (by decide +kernel)
private theorem cell17 : Ranges 739103 741151 410803617 410803771 :=
  .leaf 739103 2048 410803617 410803771 (by decide +kernel)
private theorem cell18 : Ranges 741151 743199 392717873 392718021 :=
  .leaf 741151 2048 392717873 392718021 (by decide +kernel)
private theorem cell19 : Ranges 743199 745247 348484399 348484531 :=
  .leaf 743199 2048 348484399 348484531 (by decide +kernel)
private theorem cell20 : Ranges 745247 747295 373001741 373001883 :=
  .leaf 745247 2048 373001741 373001883 (by decide +kernel)
private theorem cell21 : Ranges 747295 749343 410301973 410302130 :=
  .leaf 747295 2048 410301973 410302130 (by decide +kernel)
private theorem cell22 : Ranges 749343 751391 392590049 392590200 :=
  .leaf 749343 2048 392590049 392590200 (by decide +kernel)
private theorem cell23 : Ranges 751391 753439 385522238 385522387 :=
  .leaf 751391 2048 385522238 385522387 (by decide +kernel)
private theorem cell24 : Ranges 753439 755487 419599177 419599341 :=
  .leaf 753439 2048 419599177 419599341 (by decide +kernel)
private theorem cell25 : Ranges 755487 757535 345765983 345766118 :=
  .leaf 755487 2048 345765983 345766118 (by decide +kernel)
private theorem cell26 : Ranges 757535 759583 392454897 392455051 :=
  .leaf 757535 2048 392454897 392455051 (by decide +kernel)
private theorem cell27 : Ranges 759583 761631 418392556 418392722 :=
  .leaf 759583 2048 418392556 418392722 (by decide +kernel)
private theorem cell28 : Ranges 761631 763679 370878064 370878211 :=
  .leaf 761631 2048 370878064 370878211 (by decide +kernel)
private theorem cell29 : Ranges 763679 765727 391672478 391672636 :=
  .leaf 763679 2048 391672478 391672636 (by decide +kernel)
private theorem cell30 : Ranges 765727 767775 389766948 389767104 :=
  .leaf 765727 2048 389766948 389767104 (by decide +kernel)
private theorem cell31 : Ranges 767775 769823 377876726 377876879 :=
  .leaf 767775 2048 377876726 377876879 (by decide +kernel)
theorem curvGroup8 : Ranges 704287 769823 13065917142 13065922003 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
