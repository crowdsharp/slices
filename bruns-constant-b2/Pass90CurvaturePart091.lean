import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 6143775 6145823 6522498 6522624 :=
  .leaf 6143775 2048 6522498 6522624 (by decide +kernel)
private theorem cell1 : Ranges 6145823 6147871 6363319 6363442 :=
  .leaf 6145823 2048 6363319 6363442 (by decide +kernel)
private theorem cell2 : Ranges 6147871 6149919 7445034 7445178 :=
  .leaf 6147871 2048 7445034 7445178 (by decide +kernel)
private theorem cell3 : Ranges 6149919 6151967 6923804 6923938 :=
  .leaf 6149919 2048 6923804 6923938 (by decide +kernel)
private theorem cell4 : Ranges 6151967 6154015 7280939 7281080 :=
  .leaf 6151967 2048 7280939 7281080 (by decide +kernel)
private theorem cell5 : Ranges 6154015 6156063 6192684 6192804 :=
  .leaf 6154015 2048 6192684 6192804 (by decide +kernel)
private theorem cell6 : Ranges 6156063 6158111 7013874 7014010 :=
  .leaf 6156063 2048 7013874 7014010 (by decide +kernel)
private theorem cell7 : Ranges 6158111 6160159 6648722 6648851 :=
  .leaf 6158111 2048 6648722 6648851 (by decide +kernel)
private theorem cell8 : Ranges 6160159 6162207 6593286 6593414 :=
  .leaf 6160159 2048 6593286 6593414 (by decide +kernel)
private theorem cell9 : Ranges 6162207 6164255 6794972 6795104 :=
  .leaf 6162207 2048 6794972 6795104 (by decide +kernel)
private theorem cell10 : Ranges 6164255 6166303 6739296 6739427 :=
  .leaf 6164255 2048 6739296 6739427 (by decide +kernel)
private theorem cell11 : Ranges 6166303 6168351 7300712 7300854 :=
  .leaf 6166303 2048 7300712 7300854 (by decide +kernel)
private theorem cell12 : Ranges 6168351 6170399 6833778 6833911 :=
  .leaf 6168351 2048 6833778 6833911 (by decide +kernel)
private theorem cell13 : Ranges 6170399 6172447 6572792 6572920 :=
  .leaf 6170399 2048 6572792 6572920 (by decide +kernel)
private theorem cell14 : Ranges 6172447 6174495 6620022 6620151 :=
  .leaf 6172447 2048 6620022 6620151 (by decide +kernel)
private theorem cell15 : Ranges 6174495 6176543 6513391 6513518 :=
  .leaf 6174495 2048 6513391 6513518 (by decide +kernel)
private theorem cell16 : Ranges 6176543 6178591 6868076 6868210 :=
  .leaf 6176543 2048 6868076 6868210 (by decide +kernel)
private theorem cell17 : Ranges 6178591 6180639 6812544 6812677 :=
  .leaf 6178591 2048 6812544 6812677 (by decide +kernel)
private theorem cell18 : Ranges 6180639 6182687 6245249 6245371 :=
  .leaf 6180639 2048 6245249 6245371 (by decide +kernel)
private theorem cell19 : Ranges 6182687 6184735 6343518 6343642 :=
  .leaf 6182687 2048 6343518 6343642 (by decide +kernel)
private theorem cell20 : Ranges 6184735 6186783 6441968 6442094 :=
  .leaf 6184735 2048 6441968 6442094 (by decide +kernel)
private theorem cell21 : Ranges 6186783 6188831 6284805 6284928 :=
  .leaf 6186783 2048 6284805 6284928 (by decide +kernel)
private theorem cell22 : Ranges 6188831 6190879 6995800 6995937 :=
  .leaf 6188831 2048 6995800 6995937 (by decide +kernel)
private theorem cell23 : Ranges 6190879 6192927 5868664 5868779 :=
  .leaf 6190879 2048 5868664 5868779 (by decide +kernel)
private theorem cell24 : Ranges 6192927 6194975 7038000 7038138 :=
  .leaf 6192927 2048 7038000 7038138 (by decide +kernel)
private theorem cell25 : Ranges 6194975 6197023 7084577 7084716 :=
  .leaf 6194975 2048 7084577 7084716 (by decide +kernel)
private theorem cell26 : Ranges 6197023 6199071 7233009 7233151 :=
  .leaf 6197023 2048 7233009 7233151 (by decide +kernel)
private theorem cell27 : Ranges 6199071 6201119 6719577 6719709 :=
  .leaf 6199071 2048 6719577 6719709 (by decide +kernel)
private theorem cell28 : Ranges 6201119 6203167 6969795 6969932 :=
  .leaf 6201119 2048 6969795 6969932 (by decide +kernel)
private theorem cell29 : Ranges 6203167 6205215 6507884 6508012 :=
  .leaf 6203167 2048 6507884 6508012 (by decide +kernel)
private theorem cell30 : Ranges 6205215 6207263 6707118 6707250 :=
  .leaf 6205215 2048 6707118 6707250 (by decide +kernel)
private theorem cell31 : Ranges 6207263 6209311 6296627 6296751 :=
  .leaf 6207263 2048 6296627 6296751 (by decide +kernel)
theorem curvGroup91 : Ranges 6143775 6209311 214776334 214780523 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
