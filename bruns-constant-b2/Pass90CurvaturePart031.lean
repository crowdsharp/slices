import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2211615 2213663 47434524 47434662 :=
  .leaf 2211615 2048 47434524 47434662 (by decide +kernel)
private theorem cell1 : Ranges 2213663 2215711 45259311 45259444 :=
  .leaf 2213663 2048 45259311 45259444 (by decide +kernel)
private theorem cell2 : Ranges 2215711 2217759 47965590 47965731 :=
  .leaf 2215711 2048 47965590 47965731 (by decide +kernel)
private theorem cell3 : Ranges 2217759 2219807 44759809 44759943 :=
  .leaf 2217759 2048 44759809 44759943 (by decide +kernel)
private theorem cell4 : Ranges 2219807 2221855 45030699 45030832 :=
  .leaf 2219807 2048 45030699 45030832 (by decide +kernel)
private theorem cell5 : Ranges 2221855 2223903 51523008 51523161 :=
  .leaf 2221855 2048 51523008 51523161 (by decide +kernel)
private theorem cell6 : Ranges 2223903 2225951 47636474 47636614 :=
  .leaf 2223903 2048 47636474 47636614 (by decide +kernel)
private theorem cell7 : Ranges 2225951 2227999 51690707 51690859 :=
  .leaf 2225951 2048 51690707 51690859 (by decide +kernel)
private theorem cell8 : Ranges 2227999 2230047 49195787 49195934 :=
  .leaf 2227999 2048 49195787 49195934 (by decide +kernel)
private theorem cell9 : Ranges 2230047 2232095 47393750 47393891 :=
  .leaf 2230047 2048 47393750 47393891 (by decide +kernel)
private theorem cell10 : Ranges 2232095 2234143 49024499 49024650 :=
  .leaf 2232095 2048 49024499 49024650 (by decide +kernel)
private theorem cell11 : Ranges 2234143 2236191 51679064 51679216 :=
  .leaf 2234143 2048 51679064 51679216 (by decide +kernel)
private theorem cell12 : Ranges 2236191 2238239 44416937 44417070 :=
  .leaf 2236191 2048 44416937 44417070 (by decide +kernel)
private theorem cell13 : Ranges 2238239 2240287 45366809 45366944 :=
  .leaf 2238239 2048 45366809 45366944 (by decide +kernel)
private theorem cell14 : Ranges 2240287 2242335 48014538 48014680 :=
  .leaf 2240287 2048 48014538 48014680 (by decide +kernel)
private theorem cell15 : Ranges 2242335 2244383 45211312 45211447 :=
  .leaf 2242335 2048 45211312 45211447 (by decide +kernel)
private theorem cell16 : Ranges 2244383 2246431 51243039 51243191 :=
  .leaf 2244383 2048 51243039 51243191 (by decide +kernel)
private theorem cell17 : Ranges 2246431 2248479 46749691 46749830 :=
  .leaf 2246431 2048 46749691 46749830 (by decide +kernel)
private theorem cell18 : Ranges 2248479 2250527 44307463 44307595 :=
  .leaf 2248479 2048 44307463 44307595 (by decide +kernel)
private theorem cell19 : Ranges 2250527 2252575 44566971 44567106 :=
  .leaf 2250527 2048 44566971 44567106 (by decide +kernel)
private theorem cell20 : Ranges 2252575 2254623 48537285 48537431 :=
  .leaf 2252575 2048 48537285 48537431 (by decide +kernel)
private theorem cell21 : Ranges 2254623 2256671 50810005 50810160 :=
  .leaf 2254623 2048 50810005 50810160 (by decide +kernel)
private theorem cell22 : Ranges 2256671 2258719 51060201 51060355 :=
  .leaf 2256671 2048 51060201 51060355 (by decide +kernel)
private theorem cell23 : Ranges 2258719 2260767 48959207 48959356 :=
  .leaf 2258719 2048 48959207 48959356 (by decide +kernel)
private theorem cell24 : Ranges 2260767 2262815 42184609 42184736 :=
  .leaf 2260767 2048 42184609 42184736 (by decide +kernel)
private theorem cell25 : Ranges 2262815 2264863 52471596 52471754 :=
  .leaf 2262815 2048 52471596 52471754 (by decide +kernel)
private theorem cell26 : Ranges 2264863 2266911 45374994 45375131 :=
  .leaf 2264863 2048 45374994 45375131 (by decide +kernel)
private theorem cell27 : Ranges 2266911 2268959 47301019 47301162 :=
  .leaf 2266911 2048 47301019 47301162 (by decide +kernel)
private theorem cell28 : Ranges 2268959 2271007 49881242 49881395 :=
  .leaf 2268959 2048 49881242 49881395 (by decide +kernel)
private theorem cell29 : Ranges 2271007 2273055 49466828 49466978 :=
  .leaf 2271007 2048 49466828 49466978 (by decide +kernel)
private theorem cell30 : Ranges 2273055 2275103 48720322 48720470 :=
  .leaf 2273055 2048 48720322 48720470 (by decide +kernel)
private theorem cell31 : Ranges 2275103 2277151 44337961 44338098 :=
  .leaf 2275103 2048 44337961 44338098 (by decide +kernel)
theorem curvGroup31 : Ranges 2211615 2277151 1527575251 1527579826 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
