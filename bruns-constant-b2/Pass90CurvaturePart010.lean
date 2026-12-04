import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 835359 837407 316906371 316906521 :=
  .leaf 835359 2048 316906371 316906521 (by decide +kernel)
private theorem cell1 : Ranges 837407 839455 304860261 304860406 :=
  .leaf 837407 2048 304860261 304860406 (by decide +kernel)
private theorem cell2 : Ranges 839455 841503 322450088 322450241 :=
  .leaf 839455 2048 322450088 322450241 (by decide +kernel)
private theorem cell3 : Ranges 841503 843551 316789937 316790088 :=
  .leaf 841503 2048 316789937 316790088 (by decide +kernel)
private theorem cell4 : Ranges 843551 845599 309136823 309136972 :=
  .leaf 843551 2048 309136823 309136972 (by decide +kernel)
private theorem cell5 : Ranges 845599 847647 307708295 307708444 :=
  .leaf 845599 2048 307708295 307708444 (by decide +kernel)
private theorem cell6 : Ranges 847647 849695 302231072 302231221 :=
  .leaf 847647 2048 302231072 302231221 (by decide +kernel)
private theorem cell7 : Ranges 849695 851743 317368323 317368477 :=
  .leaf 849695 2048 317368323 317368477 (by decide +kernel)
private theorem cell8 : Ranges 851743 853791 285189749 285189889 :=
  .leaf 851743 2048 285189749 285189889 (by decide +kernel)
private theorem cell9 : Ranges 853791 855839 304347403 304347552 :=
  .leaf 853791 2048 304347403 304347552 (by decide +kernel)
private theorem cell10 : Ranges 855839 857887 319263609 319263766 :=
  .leaf 855839 2048 319263609 319263766 (by decide +kernel)
private theorem cell11 : Ranges 857887 859935 295569394 295569540 :=
  .leaf 857887 2048 295569394 295569540 (by decide +kernel)
private theorem cell12 : Ranges 859935 861983 310390800 310390956 :=
  .leaf 859935 2048 310390800 310390956 (by decide +kernel)
private theorem cell13 : Ranges 861983 864031 297030670 297030819 :=
  .leaf 861983 2048 297030670 297030819 (by decide +kernel)
private theorem cell14 : Ranges 864031 866079 325665226 325665390 :=
  .leaf 864031 2048 325665226 325665390 (by decide +kernel)
private theorem cell15 : Ranges 866079 868127 298352184 298352335 :=
  .leaf 866079 2048 298352184 298352335 (by decide +kernel)
private theorem cell16 : Ranges 868127 870175 312910857 312911017 :=
  .leaf 868127 2048 312910857 312911017 (by decide +kernel)
private theorem cell17 : Ranges 870175 872223 278034299 278034441 :=
  .leaf 870175 2048 278034299 278034441 (by decide +kernel)
private theorem cell18 : Ranges 872223 874271 276849391 276849535 :=
  .leaf 872223 2048 276849391 276849535 (by decide +kernel)
private theorem cell19 : Ranges 874271 876319 320564908 320565075 :=
  .leaf 874271 2048 320564908 320565075 (by decide +kernel)
private theorem cell20 : Ranges 876319 878367 276373313 276373456 :=
  .leaf 876319 2048 276373313 276373456 (by decide +kernel)
private theorem cell21 : Ranges 878367 880415 304258975 304259134 :=
  .leaf 878367 2048 304258975 304259134 (by decide +kernel)
private theorem cell22 : Ranges 880415 882463 291391519 291391676 :=
  .leaf 880415 2048 291391519 291391676 (by decide +kernel)
private theorem cell23 : Ranges 882463 884511 290102835 290102987 :=
  .leaf 882463 2048 290102835 290102987 (by decide +kernel)
private theorem cell24 : Ranges 884511 886559 286912487 286912640 :=
  .leaf 884511 2048 286912487 286912640 (by decide +kernel)
private theorem cell25 : Ranges 886559 888607 278108894 278109041 :=
  .leaf 886559 2048 278108894 278109041 (by decide +kernel)
private theorem cell26 : Ranges 888607 890655 265592149 265592292 :=
  .leaf 888607 2048 265592149 265592292 (by decide +kernel)
private theorem cell27 : Ranges 890655 892703 298433121 298433283 :=
  .leaf 890655 2048 298433121 298433283 (by decide +kernel)
private theorem cell28 : Ranges 892703 894751 287739378 287739535 :=
  .leaf 892703 2048 287739378 287739535 (by decide +kernel)
private theorem cell29 : Ranges 894751 896799 273423241 273423390 :=
  .leaf 894751 2048 273423241 273423390 (by decide +kernel)
private theorem cell30 : Ranges 896799 898847 283448856 283449013 :=
  .leaf 896799 2048 283448856 283449013 (by decide +kernel)
private theorem cell31 : Ranges 898847 900895 254381292 254381430 :=
  .leaf 898847 2048 254381292 254381430 (by decide +kernel)
theorem curvGroup10 : Ranges 835359 900895 9511785720 9511790562 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
