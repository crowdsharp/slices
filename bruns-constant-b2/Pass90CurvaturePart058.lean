import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3981087 3983135 15730408 15730543 :=
  .leaf 3981087 2048 15730408 15730543 (by decide +kernel)
private theorem cell1 : Ranges 3983135 3985183 13968859 13968982 :=
  .leaf 3983135 2048 13968859 13968982 (by decide +kernel)
private theorem cell2 : Ranges 3985183 3987231 16048350 16048490 :=
  .leaf 3985183 2048 16048350 16048490 (by decide +kernel)
private theorem cell3 : Ranges 3987231 3989279 14406594 14406718 :=
  .leaf 3987231 2048 14406594 14406718 (by decide +kernel)
private theorem cell4 : Ranges 3989279 3991327 14857430 14857558 :=
  .leaf 3989279 2048 14857430 14857558 (by decide +kernel)
private theorem cell5 : Ranges 3991327 3993375 16814219 16814365 :=
  .leaf 3991327 2048 16814219 16814365 (by decide +kernel)
private theorem cell6 : Ranges 3993375 3995423 14133951 14134073 :=
  .leaf 3993375 2048 14133951 14134073 (by decide +kernel)
private theorem cell7 : Ranges 3995423 3997471 14931059 14931189 :=
  .leaf 3995423 2048 14931059 14931189 (by decide +kernel)
private theorem cell8 : Ranges 3997471 3999519 15262845 15262978 :=
  .leaf 3997471 2048 15262845 15262978 (by decide +kernel)
private theorem cell9 : Ranges 3999519 4001567 16749834 16749981 :=
  .leaf 3999519 2048 16749834 16749981 (by decide +kernel)
private theorem cell10 : Ranges 4001567 4003615 15118552 15118684 :=
  .leaf 4001567 2048 15118552 15118684 (by decide +kernel)
private theorem cell11 : Ranges 4003615 4005663 14181759 14181882 :=
  .leaf 4003615 2048 14181759 14181882 (by decide +kernel)
private theorem cell12 : Ranges 4005663 4007711 17162521 17162672 :=
  .leaf 4005663 2048 17162521 17162672 (by decide +kernel)
private theorem cell13 : Ranges 4007711 4009759 14960378 14960508 :=
  .leaf 4007711 2048 14960378 14960508 (by decide +kernel)
private theorem cell14 : Ranges 4009759 4011807 16210607 16210749 :=
  .leaf 4009759 2048 16210607 16210749 (by decide +kernel)
private theorem cell15 : Ranges 4011807 4013855 14357564 14357690 :=
  .leaf 4011807 2048 14357564 14357690 (by decide +kernel)
private theorem cell16 : Ranges 4013855 4015903 16638594 16638741 :=
  .leaf 4013855 2048 16638594 16638741 (by decide +kernel)
private theorem cell17 : Ranges 4015903 4017951 15247037 15247170 :=
  .leaf 4015903 2048 15247037 15247170 (by decide +kernel)
private theorem cell18 : Ranges 4017951 4019999 14889036 14889168 :=
  .leaf 4017951 2048 14889036 14889168 (by decide +kernel)
private theorem cell19 : Ranges 4019999 4022047 15332132 15332267 :=
  .leaf 4019999 2048 15332132 15332267 (by decide +kernel)
private theorem cell20 : Ranges 4022047 4024095 17146779 17146930 :=
  .leaf 4022047 2048 17146779 17146930 (by decide +kernel)
private theorem cell21 : Ranges 4024095 4026143 14960189 14960320 :=
  .leaf 4024095 2048 14960189 14960320 (by decide +kernel)
private theorem cell22 : Ranges 4026143 4028191 15174841 15174975 :=
  .leaf 4026143 2048 15174841 15174975 (by decide +kernel)
private theorem cell23 : Ranges 4028191 4030239 15388039 15388177 :=
  .leaf 4028191 2048 15388039 15388177 (by decide +kernel)
private theorem cell24 : Ranges 4030239 4032287 15487607 15487745 :=
  .leaf 4030239 2048 15487607 15487745 (by decide +kernel)
private theorem cell25 : Ranges 4032287 4034335 15700301 15700439 :=
  .leaf 4032287 2048 15700301 15700439 (by decide +kernel)
private theorem cell26 : Ranges 4034335 4036383 16594485 16594635 :=
  .leaf 4034335 2048 16594485 16594635 (by decide +kernel)
private theorem cell27 : Ranges 4036383 4038431 15329780 15329916 :=
  .leaf 4036383 2048 15329780 15329916 (by decide +kernel)
private theorem cell28 : Ranges 4038431 4040479 16450079 16450229 :=
  .leaf 4038431 2048 16450079 16450229 (by decide +kernel)
private theorem cell29 : Ranges 4040479 4042527 15527570 15527707 :=
  .leaf 4040479 2048 15527570 15527707 (by decide +kernel)
private theorem cell30 : Ranges 4042527 4044575 15739183 15739323 :=
  .leaf 4042527 2048 15739183 15739323 (by decide +kernel)
private theorem cell31 : Ranges 4044575 4046623 16402998 16403146 :=
  .leaf 4044575 2048 16402998 16403146 (by decide +kernel)
theorem curvGroup58 : Ranges 3981087 4046623 496903580 496907950 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
