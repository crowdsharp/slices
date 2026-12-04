import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1949471 1951519 59550998 59551142 :=
  .leaf 1949471 2048 59550998 59551142 (by decide +kernel)
private theorem cell1 : Ranges 1951519 1953567 62514848 62514993 :=
  .leaf 1951519 2048 62514848 62514993 (by decide +kernel)
private theorem cell2 : Ranges 1953567 1955615 66349517 66349670 :=
  .leaf 1953567 2048 66349517 66349670 (by decide +kernel)
private theorem cell3 : Ranges 1955615 1957663 57887839 57887974 :=
  .leaf 1955615 2048 57887839 57887974 (by decide +kernel)
private theorem cell4 : Ranges 1957663 1959711 59086537 59086676 :=
  .leaf 1957663 2048 59086537 59086676 (by decide +kernel)
private theorem cell5 : Ranges 1959711 1961759 64650826 64650979 :=
  .leaf 1959711 2048 64650826 64650979 (by decide +kernel)
private theorem cell6 : Ranges 1961759 1963807 62346946 62347094 :=
  .leaf 1961759 2048 62346946 62347094 (by decide +kernel)
private theorem cell7 : Ranges 1963807 1965855 57437171 57437308 :=
  .leaf 1963807 2048 57437171 57437308 (by decide +kernel)
private theorem cell8 : Ranges 1965855 1967903 59499442 59499584 :=
  .leaf 1965855 2048 59499442 59499584 (by decide +kernel)
private theorem cell9 : Ranges 1967903 1969951 56351444 56351579 :=
  .leaf 1967903 2048 56351444 56351579 (by decide +kernel)
private theorem cell10 : Ranges 1969951 1971999 55811180 55811311 :=
  .leaf 1969951 2048 55811180 55811311 (by decide +kernel)
private theorem cell11 : Ranges 1971999 1974047 63041811 63041960 :=
  .leaf 1971999 2048 63041811 63041960 (by decide +kernel)
private theorem cell12 : Ranges 1974047 1976095 54297598 54297726 :=
  .leaf 1974047 2048 54297598 54297726 (by decide +kernel)
private theorem cell13 : Ranges 1976095 1978143 62367673 62367824 :=
  .leaf 1976095 2048 62367673 62367824 (by decide +kernel)
private theorem cell14 : Ranges 1978143 1980191 61389566 61389712 :=
  .leaf 1978143 2048 61389566 61389712 (by decide +kernel)
private theorem cell15 : Ranges 1980191 1982239 63842359 63842511 :=
  .leaf 1980191 2048 63842359 63842511 (by decide +kernel)
private theorem cell16 : Ranges 1982239 1984287 63290855 63291006 :=
  .leaf 1982239 2048 63290855 63291006 (by decide +kernel)
private theorem cell17 : Ranges 1984287 1986335 57193850 57193995 :=
  .leaf 1984287 2048 57193850 57193995 (by decide +kernel)
private theorem cell18 : Ranges 1986335 1988383 62619888 62620039 :=
  .leaf 1986335 2048 62619888 62620039 (by decide +kernel)
private theorem cell19 : Ranges 1988383 1990431 56123242 56123377 :=
  .leaf 1988383 2048 56123242 56123377 (by decide +kernel)
private theorem cell20 : Ranges 1990431 1992479 61110611 61110758 :=
  .leaf 1990431 2048 61110611 61110758 (by decide +kernel)
private theorem cell21 : Ranges 1992479 1994527 61840054 61840201 :=
  .leaf 1992479 2048 61840054 61840201 (by decide +kernel)
private theorem cell22 : Ranges 1994527 1996575 61717785 61717934 :=
  .leaf 1994527 2048 61717785 61717934 (by decide +kernel)
private theorem cell23 : Ranges 1996575 1998623 65400537 65400697 :=
  .leaf 1996575 2048 65400537 65400697 (by decide +kernel)
private theorem cell24 : Ranges 1998623 2000671 58536559 58536704 :=
  .leaf 1998623 2048 58536559 58536704 (by decide +kernel)
private theorem cell25 : Ranges 2000671 2002719 56323889 56324026 :=
  .leaf 2000671 2048 56323889 56324026 (by decide +kernel)
private theorem cell26 : Ranges 2002719 2004767 58317278 58317421 :=
  .leaf 2002719 2048 58317278 58317421 (by decide +kernel)
private theorem cell27 : Ranges 2004767 2006815 61976570 61976720 :=
  .leaf 2004767 2048 61976570 61976720 (by decide +kernel)
private theorem cell28 : Ranges 2006815 2008863 65199317 65199478 :=
  .leaf 2006815 2048 65199317 65199478 (by decide +kernel)
private theorem cell29 : Ranges 2008863 2010911 55482547 55482685 :=
  .leaf 2008863 2048 55482547 55482685 (by decide +kernel)
private theorem cell30 : Ranges 2010911 2012959 57459703 57459846 :=
  .leaf 2010911 2048 57459703 57459846 (by decide +kernel)
private theorem cell31 : Ranges 2012959 2015007 64414611 64414775 :=
  .leaf 2012959 2048 64414611 64414775 (by decide +kernel)
theorem curvGroup27 : Ranges 1949471 2015007 1933433051 1933437705 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
