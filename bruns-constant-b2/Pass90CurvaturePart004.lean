import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 442143 444191 1225618485 1225618672 :=
  .leaf 442143 2048 1225618485 1225618672 (by decide +kernel)
private theorem cell1 : Ranges 444191 446239 1017402166 1017402325 :=
  .leaf 444191 2048 1017402166 1017402325 (by decide +kernel)
private theorem cell2 : Ranges 446239 448287 988337055 988337209 :=
  .leaf 446239 2048 988337055 988337209 (by decide +kernel)
private theorem cell3 : Ranges 448287 450335 1060406568 1060406741 :=
  .leaf 448287 2048 1060406568 1060406741 (by decide +kernel)
private theorem cell4 : Ranges 450335 452383 1085307753 1085307929 :=
  .leaf 450335 2048 1085307753 1085307929 (by decide +kernel)
private theorem cell5 : Ranges 452383 454431 943830847 943831006 :=
  .leaf 452383 2048 943830847 943831006 (by decide +kernel)
private theorem cell6 : Ranges 454431 456479 1008236762 1008236928 :=
  .leaf 454431 2048 1008236762 1008236928 (by decide +kernel)
private theorem cell7 : Ranges 456479 458527 987217885 987218056 :=
  .leaf 456479 2048 987217885 987218056 (by decide +kernel)
private theorem cell8 : Ranges 458527 460575 972607066 972607236 :=
  .leaf 458527 2048 972607066 972607236 (by decide +kernel)
private theorem cell9 : Ranges 460575 462623 958115399 958115568 :=
  .leaf 460575 2048 958115399 958115568 (by decide +kernel)
private theorem cell10 : Ranges 462623 464671 1013478757 1013478936 :=
  .leaf 462623 2048 1013478757 1013478936 (by decide +kernel)
private theorem cell11 : Ranges 464671 466719 980498498 980498678 :=
  .leaf 464671 2048 980498498 980498678 (by decide +kernel)
private theorem cell12 : Ranges 466719 468767 1040676213 1040676409 :=
  .leaf 466719 2048 1040676213 1040676409 (by decide +kernel)
private theorem cell13 : Ranges 468767 470815 995255824 995256013 :=
  .leaf 468767 2048 995255824 995256013 (by decide +kernel)
private theorem cell14 : Ranges 470815 472863 981359877 981360063 :=
  .leaf 470815 2048 981359877 981360063 (by decide +kernel)
private theorem cell15 : Ranges 472863 474911 955144403 955144590 :=
  .leaf 472863 2048 955144403 955144590 (by decide +kernel)
private theorem cell16 : Ranges 474911 476959 1008139603 1008139803 :=
  .leaf 474911 2048 1008139603 1008139803 (by decide +kernel)
private theorem cell17 : Ranges 476959 479007 939902025 939902217 :=
  .leaf 476959 2048 939902025 939902217 (by decide +kernel)
private theorem cell18 : Ranges 479007 481055 914887302 914887492 :=
  .leaf 479007 2048 914887302 914887492 (by decide +kernel)
private theorem cell19 : Ranges 481055 483103 937301173 937301372 :=
  .leaf 481055 2048 937301173 937301372 (by decide +kernel)
private theorem cell20 : Ranges 483103 485151 859935173 859935360 :=
  .leaf 483103 2048 859935173 859935360 (by decide +kernel)
private theorem cell21 : Ranges 485151 487199 858671862 858672054 :=
  .leaf 485151 2048 858671862 858672054 (by decide +kernel)
private theorem cell22 : Ranges 487199 489247 950147113 950147335 :=
  .leaf 487199 2048 950147113 950147335 (by decide +kernel)
private theorem cell23 : Ranges 489247 491295 891438813 891439011 :=
  .leaf 489247 2048 891438813 891439011 (by decide +kernel)
private theorem cell24 : Ranges 491295 493343 890231369 890231591 :=
  .leaf 491295 2048 890231369 890231591 (by decide +kernel)
private theorem cell25 : Ranges 493343 495391 911444062 911444286 :=
  .leaf 493343 2048 911444062 911444286 (by decide +kernel)
private theorem cell26 : Ranges 495391 497439 865657464 865657672 :=
  .leaf 495391 2048 865657464 865657672 (by decide +kernel)
private theorem cell27 : Ranges 497439 499487 881154887 881155110 :=
  .leaf 497439 2048 881154887 881155110 (by decide +kernel)
private theorem cell28 : Ranges 499487 501535 902042253 902042494 :=
  .leaf 499487 2048 902042253 902042494 (by decide +kernel)
private theorem cell29 : Ranges 501535 503583 758716871 758717085 :=
  .leaf 501535 2048 758716871 758717085 (by decide +kernel)
private theorem cell30 : Ranges 503583 505631 899284120 899284380 :=
  .leaf 503583 2048 899284120 899284380 (by decide +kernel)
private theorem cell31 : Ranges 505631 507679 811992586 811992818 :=
  .leaf 505631 2048 811992586 811992818 (by decide +kernel)
theorem curvGroup4 : Ranges 442143 507679 30494440234 30494446439 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
