import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2015007 2017055 60145610 60145765 :=
  .leaf 2015007 2048 60145610 60145765 (by decide +kernel)
private theorem cell1 : Ranges 2017055 2019103 57543934 57544078 :=
  .leaf 2017055 2048 57543934 57544078 (by decide +kernel)
private theorem cell2 : Ranges 2019103 2021151 58262218 58262361 :=
  .leaf 2019103 2048 58262218 58262361 (by decide +kernel)
private theorem cell3 : Ranges 2021151 2023199 59804238 59804387 :=
  .leaf 2021151 2048 59804238 59804387 (by decide +kernel)
private theorem cell4 : Ranges 2023199 2025247 52284052 52284182 :=
  .leaf 2023199 2048 52284052 52284182 (by decide +kernel)
private theorem cell5 : Ranges 2025247 2027295 58348211 58348358 :=
  .leaf 2025247 2048 58348211 58348358 (by decide +kernel)
private theorem cell6 : Ranges 2027295 2029343 61109397 61109555 :=
  .leaf 2027295 2048 61109397 61109555 (by decide +kernel)
private theorem cell7 : Ranges 2029343 2031391 55673457 55673600 :=
  .leaf 2029343 2048 55673457 55673600 (by decide +kernel)
private theorem cell8 : Ranges 2031391 2033439 63735686 63735847 :=
  .leaf 2031391 2048 63735686 63735847 (by decide +kernel)
private theorem cell9 : Ranges 2033439 2035487 58318552 58318702 :=
  .leaf 2033439 2048 58318552 58318702 (by decide +kernel)
private theorem cell10 : Ranges 2035487 2037535 57392528 57392673 :=
  .leaf 2035487 2048 57392528 57392673 (by decide +kernel)
private theorem cell11 : Ranges 2037535 2039583 51597375 51597509 :=
  .leaf 2037535 2048 51597375 51597509 (by decide +kernel)
private theorem cell12 : Ranges 2039583 2041631 56778505 56778651 :=
  .leaf 2039583 2048 56778505 56778651 (by decide +kernel)
private theorem cell13 : Ranges 2041631 2043679 61120890 61121043 :=
  .leaf 2041631 2048 61120890 61121043 (by decide +kernel)
private theorem cell14 : Ranges 2043679 2045727 52927026 52927164 :=
  .leaf 2043679 2048 52927026 52927164 (by decide +kernel)
private theorem cell15 : Ranges 2045727 2047775 56459682 56459824 :=
  .leaf 2045727 2048 56459682 56459824 (by decide +kernel)
private theorem cell16 : Ranges 2047775 2049823 53533950 53534087 :=
  .leaf 2047775 2048 53533950 53534087 (by decide +kernel)
private theorem cell17 : Ranges 2049823 2051871 56650539 56650685 :=
  .leaf 2049823 2048 56650539 56650685 (by decide +kernel)
private theorem cell18 : Ranges 2051871 2053919 54537788 54537930 :=
  .leaf 2051871 2048 54537788 54537930 (by decide +kernel)
private theorem cell19 : Ranges 2053919 2055967 54841052 54841196 :=
  .leaf 2053919 2048 54841052 54841196 (by decide +kernel)
private theorem cell20 : Ranges 2055967 2058015 59529790 59529945 :=
  .leaf 2055967 2048 59529790 59529945 (by decide +kernel)
private theorem cell21 : Ranges 2058015 2060063 58224251 58224406 :=
  .leaf 2058015 2048 58224251 58224406 (by decide +kernel)
private theorem cell22 : Ranges 2060063 2062111 54136399 54136540 :=
  .leaf 2060063 2048 54136399 54136540 (by decide +kernel)
private theorem cell23 : Ranges 2062111 2064159 59199291 59199446 :=
  .leaf 2062111 2048 59199291 59199446 (by decide +kernel)
private theorem cell24 : Ranges 2064159 2066207 57109393 57109539 :=
  .leaf 2064159 2048 57109393 57109539 (by decide +kernel)
private theorem cell25 : Ranges 2066207 2068255 51858932 51859067 :=
  .leaf 2066207 2048 51858932 51859067 (by decide +kernel)
private theorem cell26 : Ranges 2068255 2070303 58480462 58480620 :=
  .leaf 2068255 2048 58480462 58480620 (by decide +kernel)
private theorem cell27 : Ranges 2070303 2072351 55611848 55611996 :=
  .leaf 2070303 2048 55611848 55611996 (by decide +kernel)
private theorem cell28 : Ranges 2072351 2074399 52360405 52360545 :=
  .leaf 2072351 2048 52360405 52360545 (by decide +kernel)
private theorem cell29 : Ranges 2074399 2076447 55013063 55013211 :=
  .leaf 2074399 2048 55013063 55013211 (by decide +kernel)
private theorem cell30 : Ranges 2076447 2078495 50204246 50204380 :=
  .leaf 2076447 2048 50204246 50204380 (by decide +kernel)
private theorem cell31 : Ranges 2078495 2080543 59512317 59512477 :=
  .leaf 2078495 2048 59512317 59512477 (by decide +kernel)
theorem curvGroup28 : Ranges 2015007 2080543 1812305087 1812309769 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
