import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 311071 313119 2063554785 2063554957 :=
  .leaf 311071 2048 2063554785 2063554957 (by decide +kernel)
private theorem cell1 : Ranges 313119 315167 2156624613 2156624796 :=
  .leaf 313119 2048 2156624613 2156624796 (by decide +kernel)
private theorem cell2 : Ranges 315167 317215 2143108369 2143108546 :=
  .leaf 315167 2048 2143108369 2143108546 (by decide +kernel)
private theorem cell3 : Ranges 317215 319263 2168597238 2168597425 :=
  .leaf 317215 2048 2168597238 2168597425 (by decide +kernel)
private theorem cell4 : Ranges 319263 321311 2080979099 2080979271 :=
  .leaf 319263 2048 2080979099 2080979271 (by decide +kernel)
private theorem cell5 : Ranges 321311 323359 1994727727 1994727897 :=
  .leaf 321311 2048 1994727727 1994727897 (by decide +kernel)
private theorem cell6 : Ranges 323359 325407 2032094244 2032094420 :=
  .leaf 323359 2048 2032094244 2032094420 (by decide +kernel)
private theorem cell7 : Ranges 325407 327455 1960676633 1960676803 :=
  .leaf 325407 2048 1960676633 1960676803 (by decide +kernel)
private theorem cell8 : Ranges 327455 329503 1950422312 1950422479 :=
  .leaf 327455 2048 1950422312 1950422479 (by decide +kernel)
private theorem cell9 : Ranges 329503 331551 1975058684 1975058860 :=
  .leaf 329503 2048 1975058684 1975058860 (by decide +kernel)
private theorem cell10 : Ranges 331551 333599 1858997317 1858997480 :=
  .leaf 331551 2048 1858997317 1858997480 (by decide +kernel)
private theorem cell11 : Ranges 333599 335647 1826631216 1826631380 :=
  .leaf 333599 2048 1826631216 1826631380 (by decide +kernel)
private theorem cell12 : Ranges 335647 337695 1886135669 1886135834 :=
  .leaf 335647 2048 1886135669 1886135834 (by decide +kernel)
private theorem cell13 : Ranges 337695 339743 1730100149 1730100307 :=
  .leaf 337695 2048 1730100149 1730100307 (by decide +kernel)
private theorem cell14 : Ranges 339743 341791 1811061517 1811061682 :=
  .leaf 339743 2048 1811061517 1811061682 (by decide +kernel)
private theorem cell15 : Ranges 341791 343839 1802175962 1802176127 :=
  .leaf 341791 2048 1802175962 1802176127 (by decide +kernel)
private theorem cell16 : Ranges 343839 345887 1738639644 1738639805 :=
  .leaf 343839 2048 1738639644 1738639805 (by decide +kernel)
private theorem cell17 : Ranges 345887 347935 1731035357 1731035520 :=
  .leaf 345887 2048 1731035357 1731035520 (by decide +kernel)
private theorem cell18 : Ranges 347935 349983 1797726604 1797726774 :=
  .leaf 347935 2048 1797726604 1797726774 (by decide +kernel)
private theorem cell19 : Ranges 349983 352031 1661760559 1661760718 :=
  .leaf 349983 2048 1661760559 1661760718 (by decide +kernel)
private theorem cell20 : Ranges 352031 354079 1738629096 1738629263 :=
  .leaf 352031 2048 1738629096 1738629263 (by decide +kernel)
private theorem cell21 : Ranges 354079 356127 1689381617 1689381783 :=
  .leaf 354079 2048 1689381617 1689381783 (by decide +kernel)
private theorem cell22 : Ranges 356127 358175 1537746523 1537746674 :=
  .leaf 356127 2048 1537746523 1537746674 (by decide +kernel)
private theorem cell23 : Ranges 358175 360223 1623859650 1623859811 :=
  .leaf 358175 2048 1623859650 1623859811 (by decide +kernel)
private theorem cell24 : Ranges 360223 362271 1525634671 1525634824 :=
  .leaf 360223 2048 1525634671 1525634824 (by decide +kernel)
private theorem cell25 : Ranges 362271 364319 1599652356 1599652520 :=
  .leaf 362271 2048 1599652356 1599652520 (by decide +kernel)
private theorem cell26 : Ranges 364319 366367 1642071193 1642071361 :=
  .leaf 364319 2048 1642071193 1642071361 (by decide +kernel)
private theorem cell27 : Ranges 366367 368415 1576691506 1576691671 :=
  .leaf 366367 2048 1576691506 1576691671 (by decide +kernel)
private theorem cell28 : Ranges 368415 370463 1358188395 1358188538 :=
  .leaf 368415 2048 1358188395 1358188538 (by decide +kernel)
private theorem cell29 : Ranges 370463 372511 1458762839 1458762993 :=
  .leaf 370463 2048 1458762839 1458762993 (by decide +kernel)
private theorem cell30 : Ranges 372511 374559 1472668948 1472669104 :=
  .leaf 372511 2048 1472668948 1472669104 (by decide +kernel)
private theorem cell31 : Ranges 374559 376607 1570299199 1570299370 :=
  .leaf 374559 2048 1570299199 1570299370 (by decide +kernel)
theorem curvGroup2 : Ranges 311071 376607 57163693691 57163698993 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
