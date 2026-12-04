import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2146079 2148127 50905494 50905639 :=
  .leaf 2146079 2048 50905494 50905639 (by decide +kernel)
private theorem cell1 : Ranges 2148127 2150175 49343321 49343457 :=
  .leaf 2148127 2048 49343321 49343457 (by decide +kernel)
private theorem cell2 : Ranges 2150175 2152223 51458589 51458736 :=
  .leaf 2150175 2048 51458589 51458736 (by decide +kernel)
private theorem cell3 : Ranges 2152223 2154271 53203332 53203480 :=
  .leaf 2152223 2048 53203332 53203480 (by decide +kernel)
private theorem cell4 : Ranges 2154271 2156319 52375187 52375333 :=
  .leaf 2154271 2048 52375187 52375333 (by decide +kernel)
private theorem cell5 : Ranges 2156319 2158367 55939247 55939406 :=
  .leaf 2156319 2048 55939247 55939406 (by decide +kernel)
private theorem cell6 : Ranges 2158367 2160415 55112173 55112327 :=
  .leaf 2158367 2048 55112173 55112327 (by decide +kernel)
private theorem cell7 : Ranges 2160415 2162463 48817609 48817746 :=
  .leaf 2160415 2048 48817609 48817746 (by decide +kernel)
private theorem cell8 : Ranges 2162463 2164511 52007197 52007345 :=
  .leaf 2162463 2048 52007197 52007345 (by decide +kernel)
private theorem cell9 : Ranges 2164511 2166559 46831453 46831588 :=
  .leaf 2164511 2048 46831453 46831588 (by decide +kernel)
private theorem cell10 : Ranges 2166559 2168607 48922124 48922264 :=
  .leaf 2166559 2048 48922124 48922264 (by decide +kernel)
private theorem cell11 : Ranges 2168607 2170655 52095516 52095662 :=
  .leaf 2168607 2048 52095516 52095662 (by decide +kernel)
private theorem cell12 : Ranges 2170655 2172703 50196068 50196209 :=
  .leaf 2170655 2048 50196068 50196209 (by decide +kernel)
private theorem cell13 : Ranges 2172703 2174751 52634688 52634839 :=
  .leaf 2172703 2048 52634688 52634839 (by decide +kernel)
private theorem cell14 : Ranges 2174751 2176799 50377484 50377630 :=
  .leaf 2174751 2048 50377484 50377630 (by decide +kernel)
private theorem cell15 : Ranges 2176799 2178847 52807441 52807591 :=
  .leaf 2176799 2048 52807441 52807591 (by decide +kernel)
private theorem cell16 : Ranges 2178847 2180895 46976404 46976537 :=
  .leaf 2178847 2048 46976404 46976537 (by decide +kernel)
private theorem cell17 : Ranges 2180895 2182943 47255088 47255225 :=
  .leaf 2180895 2048 47255088 47255225 (by decide +kernel)
private theorem cell18 : Ranges 2182943 2184991 51457493 51457642 :=
  .leaf 2182943 2048 51457493 51457642 (by decide +kernel)
private theorem cell19 : Ranges 2184991 2187039 48871765 48871907 :=
  .leaf 2184991 2048 48871765 48871907 (by decide +kernel)
private theorem cell20 : Ranges 2187039 2189087 50566919 50567063 :=
  .leaf 2187039 2048 50566919 50567063 (by decide +kernel)
private theorem cell21 : Ranges 2189087 2191135 51547376 51547524 :=
  .leaf 2189087 2048 51547376 51547524 (by decide +kernel)
private theorem cell22 : Ranges 2191135 2193183 48971383 48971523 :=
  .leaf 2191135 2048 48971383 48971523 (by decide +kernel)
private theorem cell23 : Ranges 2193183 2195231 49244197 49244341 :=
  .leaf 2193183 2048 49244197 49244341 (by decide +kernel)
private theorem cell24 : Ranges 2195231 2197279 48803744 48803882 :=
  .leaf 2195231 2048 48803744 48803882 (by decide +kernel)
private theorem cell25 : Ranges 2197279 2199327 45894917 45895052 :=
  .leaf 2197279 2048 45894917 45895052 (by decide +kernel)
private theorem cell26 : Ranges 2199327 2201375 47573128 47573272 :=
  .leaf 2199327 2048 47573128 47573272 (by decide +kernel)
private theorem cell27 : Ranges 2201375 2203423 48197007 48197146 :=
  .leaf 2201375 2048 48197007 48197146 (by decide +kernel)
private theorem cell28 : Ranges 2203423 2205471 49872111 49872256 :=
  .leaf 2203423 2048 49872111 49872256 (by decide +kernel)
private theorem cell29 : Ranges 2205471 2207519 53637547 53637705 :=
  .leaf 2205471 2048 53637547 53637705 (by decide +kernel)
private theorem cell30 : Ranges 2207519 2209567 45847778 45847912 :=
  .leaf 2207519 2048 45847778 45847912 (by decide +kernel)
private theorem cell31 : Ranges 2209567 2211615 53810089 53810244 :=
  .leaf 2209567 2048 53810089 53810244 (by decide +kernel)
theorem curvGroup30 : Ranges 2146079 2211615 1611553869 1611558483 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
