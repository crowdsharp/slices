import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5291807 5293855 8898053 8898183 :=
  .leaf 5291807 2048 8898053 8898183 (by decide +kernel)
private theorem cell1 : Ranges 5293855 5295903 9575655 9575795 :=
  .leaf 5293855 2048 9575655 9575795 (by decide +kernel)
private theorem cell2 : Ranges 5295903 5297951 8885163 8885293 :=
  .leaf 5295903 2048 8885163 8885293 (by decide +kernel)
private theorem cell3 : Ranges 5297951 5299999 8537379 8537504 :=
  .leaf 5297951 2048 8537379 8537504 (by decide +kernel)
private theorem cell4 : Ranges 5299999 5302047 9486688 9486827 :=
  .leaf 5299999 2048 9486688 9486827 (by decide +kernel)
private theorem cell5 : Ranges 5302047 5304095 9343444 9343581 :=
  .leaf 5302047 2048 9343444 9343581 (by decide +kernel)
private theorem cell6 : Ranges 5304095 5306143 9336683 9336820 :=
  .leaf 5304095 2048 9336683 9336820 (by decide +kernel)
private theorem cell7 : Ranges 5306143 5308191 8921390 8921521 :=
  .leaf 5306143 2048 8921390 8921521 (by decide +kernel)
private theorem cell8 : Ranges 5308191 5310239 8370545 8370668 :=
  .leaf 5308191 2048 8370545 8370668 (by decide +kernel)
private theorem cell9 : Ranges 5310239 5312287 8228330 8228451 :=
  .leaf 5310239 2048 8228330 8228451 (by decide +kernel)
private theorem cell10 : Ranges 5312287 5314335 9309794 9309931 :=
  .leaf 5312287 2048 9309794 9309931 (by decide +kernel)
private theorem cell11 : Ranges 5314335 5316383 9234941 9235077 :=
  .leaf 5314335 2048 9234941 9235077 (by decide +kernel)
private theorem cell12 : Ranges 5316383 5318431 8550007 8550133 :=
  .leaf 5316383 2048 8550007 8550133 (by decide +kernel)
private theorem cell13 : Ranges 5318431 5320479 9018634 9018767 :=
  .leaf 5318431 2048 9018634 9018767 (by decide +kernel)
private theorem cell14 : Ranges 5320479 5322527 8808422 8808552 :=
  .leaf 5320479 2048 8808422 8808552 (by decide +kernel)
private theorem cell15 : Ranges 5322527 5324575 8734573 8734702 :=
  .leaf 5322527 2048 8734573 8734702 (by decide +kernel)
private theorem cell16 : Ranges 5324575 5326623 9269791 9269928 :=
  .leaf 5324575 2048 9269791 9269928 (by decide +kernel)
private theorem cell17 : Ranges 5326623 5328671 9060035 9060169 :=
  .leaf 5326623 2048 9060035 9060169 (by decide +kernel)
private theorem cell18 : Ranges 5328671 5330719 9120994 9121129 :=
  .leaf 5328671 2048 9120994 9121129 (by decide +kernel)
private theorem cell19 : Ranges 5330719 5332767 8912034 8912166 :=
  .leaf 5330719 2048 8912034 8912166 (by decide +kernel)
private theorem cell20 : Ranges 5332767 5334815 9175529 9175665 :=
  .leaf 5332767 2048 9175529 9175665 (by decide +kernel)
private theorem cell21 : Ranges 5334815 5336863 9034138 9034272 :=
  .leaf 5334815 2048 9034138 9034272 (by decide +kernel)
private theorem cell22 : Ranges 5336863 5338911 8488612 8488738 :=
  .leaf 5336863 2048 8488612 8488738 (by decide +kernel)
private theorem cell23 : Ranges 5338911 5340959 9088497 9088632 :=
  .leaf 5338911 2048 9088497 9088632 (by decide +kernel)
private theorem cell24 : Ranges 5340959 5343007 9082002 9082137 :=
  .leaf 5340959 2048 9082002 9082137 (by decide +kernel)
private theorem cell25 : Ranges 5343007 5345055 8739602 8739732 :=
  .leaf 5343007 2048 8739602 8739732 (by decide +kernel)
private theorem cell26 : Ranges 5345055 5347103 10143844 10143995 :=
  .leaf 5345055 2048 10143844 10143995 (by decide +kernel)
private theorem cell27 : Ranges 5347103 5349151 7518422 7518534 :=
  .leaf 5347103 2048 7518422 7518534 (by decide +kernel)
private theorem cell28 : Ranges 5349151 5351199 8116965 8117086 :=
  .leaf 5349151 2048 8116965 8117086 (by decide +kernel)
private theorem cell29 : Ranges 5351199 5353247 9317766 9317905 :=
  .leaf 5351199 2048 9317766 9317905 (by decide +kernel)
private theorem cell30 : Ranges 5353247 5355295 8909013 8909146 :=
  .leaf 5353247 2048 8909013 8909146 (by decide +kernel)
private theorem cell31 : Ranges 5355295 5357343 8969788 8969922 :=
  .leaf 5355295 2048 8969788 8969922 (by decide +kernel)
theorem curvGroup78 : Ranges 5291807 5357343 286186733 286190961 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
