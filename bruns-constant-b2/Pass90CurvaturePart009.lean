import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 769823 771871 378505604 378505757 :=
  .leaf 769823 2048 378505604 378505757 (by decide +kernel)
private theorem cell1 : Ranges 771871 773919 369247295 369247445 :=
  .leaf 771871 2048 369247295 369247445 (by decide +kernel)
private theorem cell2 : Ranges 773919 775967 355223758 355223904 :=
  .leaf 773919 2048 355223758 355223904 (by decide +kernel)
private theorem cell3 : Ranges 775967 778015 360772869 360773018 :=
  .leaf 775967 2048 360772869 360773018 (by decide +kernel)
private theorem cell4 : Ranges 778015 780063 380873137 380873295 :=
  .leaf 778015 2048 380873137 380873295 (by decide +kernel)
private theorem cell5 : Ranges 780063 782111 374128521 374128676 :=
  .leaf 780063 2048 374128521 374128676 (by decide +kernel)
private theorem cell6 : Ranges 782111 784159 348349293 348349439 :=
  .leaf 782111 2048 348349293 348349439 (by decide +kernel)
private theorem cell7 : Ranges 784159 786207 375379825 375379982 :=
  .leaf 784159 2048 375379825 375379982 (by decide +kernel)
private theorem cell8 : Ranges 786207 788255 349726831 349726978 :=
  .leaf 786207 2048 349726831 349726978 (by decide +kernel)
private theorem cell9 : Ranges 788255 790303 357577140 357577291 :=
  .leaf 788255 2048 357577140 357577291 (by decide +kernel)
private theorem cell10 : Ranges 790303 792351 367615659 367615815 :=
  .leaf 790303 2048 367615659 367615815 (by decide +kernel)
private theorem cell11 : Ranges 792351 794399 368189759 368189916 :=
  .leaf 792351 2048 368189759 368189916 (by decide +kernel)
private theorem cell12 : Ranges 794399 796447 347764231 347764381 :=
  .leaf 794399 2048 347764231 347764381 (by decide +kernel)
private theorem cell13 : Ranges 796447 798495 364726453 364726610 :=
  .leaf 796447 2048 364726453 364726610 (by decide +kernel)
private theorem cell14 : Ranges 798495 800543 344430758 344430909 :=
  .leaf 798495 2048 344430758 344430909 (by decide +kernel)
private theorem cell15 : Ranges 800543 802591 333701305 333701451 :=
  .leaf 800543 2048 333701305 333701451 (by decide +kernel)
private theorem cell16 : Ranges 802591 804639 341221789 341221939 :=
  .leaf 802591 2048 341221789 341221939 (by decide +kernel)
private theorem cell17 : Ranges 804639 806687 355632385 355632541 :=
  .leaf 804639 2048 355632385 355632541 (by decide +kernel)
private theorem cell18 : Ranges 806687 808735 319870762 319870903 :=
  .leaf 806687 2048 319870762 319870903 (by decide +kernel)
private theorem cell19 : Ranges 808735 810783 354502718 354502877 :=
  .leaf 808735 2048 354502718 354502877 (by decide +kernel)
private theorem cell20 : Ranges 810783 812831 337125189 337125342 :=
  .leaf 810783 2048 337125189 337125342 (by decide +kernel)
private theorem cell21 : Ranges 812831 814879 328837203 328837351 :=
  .leaf 812831 2048 328837203 328837351 (by decide +kernel)
private theorem cell22 : Ranges 814879 816927 331759012 331759163 :=
  .leaf 814879 2048 331759012 331759163 (by decide +kernel)
private theorem cell23 : Ranges 816927 818975 310332844 310332984 :=
  .leaf 816927 2048 310332844 310332984 (by decide +kernel)
private theorem cell24 : Ranges 818975 821023 355213509 355213670 :=
  .leaf 818975 2048 355213509 355213670 (by decide +kernel)
private theorem cell25 : Ranges 821023 823071 351332833 351332996 :=
  .leaf 821023 2048 351332833 351332996 (by decide +kernel)
private theorem cell26 : Ranges 823071 825119 340977160 340977317 :=
  .leaf 823071 2048 340977160 340977317 (by decide +kernel)
private theorem cell27 : Ranges 825119 827167 343783930 343784089 :=
  .leaf 825119 2048 343783930 343784089 (by decide +kernel)
private theorem cell28 : Ranges 827167 829215 309694465 309694610 :=
  .leaf 827167 2048 309694465 309694610 (by decide +kernel)
private theorem cell29 : Ranges 829215 831263 314748779 314748927 :=
  .leaf 829215 2048 314748779 314748927 (by decide +kernel)
private theorem cell30 : Ranges 831263 833311 351969843 351970008 :=
  .leaf 831263 2048 351969843 351970008 (by decide +kernel)
private theorem cell31 : Ranges 833311 835359 288418482 288418619 :=
  .leaf 833311 2048 288418482 288418619 (by decide +kernel)
theorem curvGroup9 : Ranges 769823 835359 11111633341 11111638203 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
