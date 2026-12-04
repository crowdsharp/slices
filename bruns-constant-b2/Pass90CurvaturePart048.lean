import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3325727 3327775 22334511 22334648 :=
  .leaf 3325727 2048 22334511 22334648 (by decide +kernel)
private theorem cell1 : Ranges 3327775 3329823 23610513 23610658 :=
  .leaf 3327775 2048 23610513 23610658 (by decide +kernel)
private theorem cell2 : Ranges 3329823 3331871 20168185 20168309 :=
  .leaf 3329823 2048 20168185 20168309 (by decide +kernel)
private theorem cell3 : Ranges 3331871 3333919 21931920 21932056 :=
  .leaf 3331871 2048 21931920 21932056 (by decide +kernel)
private theorem cell4 : Ranges 3333919 3335967 21095014 21095144 :=
  .leaf 3333919 2048 21095014 21095144 (by decide +kernel)
private theorem cell5 : Ranges 3335967 3338015 21881069 21881204 :=
  .leaf 3335967 2048 21881069 21881204 (by decide +kernel)
private theorem cell6 : Ranges 3338015 3340063 22018615 22018751 :=
  .leaf 3338015 2048 22018615 22018751 (by decide +kernel)
private theorem cell7 : Ranges 3340063 3342111 23772785 23772932 :=
  .leaf 3340063 2048 23772785 23772932 (by decide +kernel)
private theorem cell8 : Ranges 3342111 3344159 21646548 21646682 :=
  .leaf 3342111 2048 21646548 21646682 (by decide +kernel)
private theorem cell9 : Ranges 3344159 3346207 21137231 21137362 :=
  .leaf 3344159 2048 21137231 21137362 (by decide +kernel)
private theorem cell10 : Ranges 3346207 3348255 22401637 22401776 :=
  .leaf 3346207 2048 22401637 22401776 (by decide +kernel)
private theorem cell11 : Ranges 3348255 3350303 21893715 21893851 :=
  .leaf 3348255 2048 21893715 21893851 (by decide +kernel)
private theorem cell12 : Ranges 3350303 3352351 21226020 21226153 :=
  .leaf 3350303 2048 21226020 21226153 (by decide +kernel)
private theorem cell13 : Ranges 3352351 3354399 21040190 21040322 :=
  .leaf 3352351 2048 21040190 21040322 (by decide +kernel)
private theorem cell14 : Ranges 3354399 3356447 21337347 21337480 :=
  .leaf 3354399 2048 21337347 21337480 (by decide +kernel)
private theorem cell15 : Ranges 3356447 3358495 19389982 19390103 :=
  .leaf 3356447 2048 19389982 19390103 (by decide +kernel)
private theorem cell16 : Ranges 3358495 3360543 20167981 20168108 :=
  .leaf 3358495 2048 20167981 20168108 (by decide +kernel)
private theorem cell17 : Ranges 3360543 3362591 21265254 21265387 :=
  .leaf 3360543 2048 21265254 21265387 (by decide +kernel)
private theorem cell18 : Ranges 3362591 3364639 21718256 21718392 :=
  .leaf 3362591 2048 21718256 21718392 (by decide +kernel)
private theorem cell19 : Ranges 3364639 3366687 24247223 24247375 :=
  .leaf 3364639 2048 24247223 24247375 (by decide +kernel)
private theorem cell20 : Ranges 3366687 3368735 22148422 22148561 :=
  .leaf 3366687 2048 22148422 22148561 (by decide +kernel)
private theorem cell21 : Ranges 3368735 3370783 22919261 22919405 :=
  .leaf 3368735 2048 22919261 22919405 (by decide +kernel)
private theorem cell22 : Ranges 3370783 3372831 21621285 21621421 :=
  .leaf 3370783 2048 21621285 21621421 (by decide +kernel)
private theorem cell23 : Ranges 3372831 3374879 20643045 20643175 :=
  .leaf 3372831 2048 20643045 20643175 (by decide +kernel)
private theorem cell24 : Ranges 3374879 3376927 20937739 20937871 :=
  .leaf 3374879 2048 20937739 20937871 (by decide +kernel)
private theorem cell25 : Ranges 3376927 3378975 24558631 24558786 :=
  .leaf 3376927 2048 24558631 24558786 (by decide +kernel)
private theorem cell26 : Ranges 3378975 3381023 20573079 20573209 :=
  .leaf 3378975 2048 20573079 20573209 (by decide +kernel)
private theorem cell27 : Ranges 3381023 3383071 19918223 19918349 :=
  .leaf 3381023 2048 19918223 19918349 (by decide +kernel)
private theorem cell28 : Ranges 3383071 3385119 22895652 22895797 :=
  .leaf 3383071 2048 22895652 22895797 (by decide +kernel)
private theorem cell29 : Ranges 3385119 3387167 22238518 22238659 :=
  .leaf 3385119 2048 22238518 22238659 (by decide +kernel)
private theorem cell30 : Ranges 3387167 3389215 21426883 21427019 :=
  .leaf 3387167 2048 21426883 21427019 (by decide +kernel)
private theorem cell31 : Ranges 3389215 3391263 22031717 22031857 :=
  .leaf 3389215 2048 22031717 22031857 (by decide +kernel)
theorem curvGroup48 : Ranges 3325727 3391263 696196451 696200802 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
