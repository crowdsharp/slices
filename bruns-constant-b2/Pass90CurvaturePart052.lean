import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3587871 3589919 17686838 17686963 :=
  .leaf 3587871 2048 17686838 17686963 (by decide +kernel)
private theorem cell1 : Ranges 3589919 3591967 18799339 18799473 :=
  .leaf 3589919 2048 18799339 18799473 (by decide +kernel)
private theorem cell2 : Ranges 3591967 3594015 18213296 18213425 :=
  .leaf 3591967 2048 18213296 18213425 (by decide +kernel)
private theorem cell3 : Ranges 3594015 3596063 19746162 19746302 :=
  .leaf 3594015 2048 19746162 19746302 (by decide +kernel)
private theorem cell4 : Ranges 3596063 3598111 20852045 20852194 :=
  .leaf 3596063 2048 20852045 20852194 (by decide +kernel)
private theorem cell5 : Ranges 3598111 3600159 18437421 18437552 :=
  .leaf 3598111 2048 18437421 18437552 (by decide +kernel)
private theorem cell6 : Ranges 3600159 3602207 20386501 20386647 :=
  .leaf 3600159 2048 20386501 20386647 (by decide +kernel)
private theorem cell7 : Ranges 3602207 3604255 18538331 18538463 :=
  .leaf 3602207 2048 18538331 18538463 (by decide +kernel)
private theorem cell8 : Ranges 3604255 3606303 19781619 19781760 :=
  .leaf 3604255 2048 19781619 19781760 (by decide +kernel)
private theorem cell9 : Ranges 3606303 3608351 20461413 20461560 :=
  .leaf 3606303 2048 20461413 20461560 (by decide +kernel)
private theorem cell10 : Ranges 3608351 3610399 20719345 20719493 :=
  .leaf 3608351 2048 20719345 20719493 (by decide +kernel)
private theorem cell11 : Ranges 3610399 3612447 19019027 19019163 :=
  .leaf 3610399 2048 19019027 19019163 (by decide +kernel)
private theorem cell12 : Ranges 3612447 3614495 20256844 20256989 :=
  .leaf 3612447 2048 20256844 20256989 (by decide +kernel)
private theorem cell13 : Ranges 3614495 3616543 18560544 18560677 :=
  .leaf 3614495 2048 18560544 18560677 (by decide +kernel)
private theorem cell14 : Ranges 3616543 3618591 20213831 20213976 :=
  .leaf 3616543 2048 20213831 20213976 (by decide +kernel)
private theorem cell15 : Ranges 3618591 3620639 16571762 16571881 :=
  .leaf 3618591 2048 16571762 16571881 (by decide +kernel)
private theorem cell16 : Ranges 3620639 3622687 21562370 21562525 :=
  .leaf 3620639 2048 21562370 21562525 (by decide +kernel)
private theorem cell17 : Ranges 3622687 3624735 20288661 20288808 :=
  .leaf 3622687 2048 20288661 20288808 (by decide +kernel)
private theorem cell18 : Ranges 3624735 3626783 18601171 18601306 :=
  .leaf 3624735 2048 18601171 18601306 (by decide +kernel)
private theorem cell19 : Ranges 3626783 3628831 18166020 18166151 :=
  .leaf 3626783 2048 18166020 18166151 (by decide +kernel)
private theorem cell20 : Ranges 3628831 3630879 19255610 19255749 :=
  .leaf 3628831 2048 19255610 19255749 (by decide +kernel)
private theorem cell21 : Ranges 3630879 3632927 18819920 18820056 :=
  .leaf 3630879 2048 18819920 18820056 (by decide +kernel)
private theorem cell22 : Ranges 3632927 3634975 18938818 18938955 :=
  .leaf 3632927 2048 18938818 18938955 (by decide +kernel)
private theorem cell23 : Ranges 3634975 3637023 17123316 17123440 :=
  .leaf 3634975 2048 17123316 17123440 (by decide +kernel)
private theorem cell24 : Ranges 3637023 3639071 18346692 18346825 :=
  .leaf 3637023 2048 18346692 18346825 (by decide +kernel)
private theorem cell25 : Ranges 3639071 3641119 18740930 18741066 :=
  .leaf 3639071 2048 18740930 18741066 (by decide +kernel)
private theorem cell26 : Ranges 3641119 3643167 18584123 18584258 :=
  .leaf 3641119 2048 18584123 18584258 (by decide +kernel)
private theorem cell27 : Ranges 3643167 3645215 17876527 17876657 :=
  .leaf 3643167 2048 17876527 17876657 (by decide +kernel)
private theorem cell28 : Ranges 3645215 3647263 18819440 18819577 :=
  .leaf 3645215 2048 18819440 18819577 (by decide +kernel)
private theorem cell29 : Ranges 3647263 3649311 17289867 17289993 :=
  .leaf 3647263 2048 17289867 17289993 (by decide +kernel)
private theorem cell30 : Ranges 3649311 3651359 16860900 16861023 :=
  .leaf 3649311 2048 16860900 16861023 (by decide +kernel)
private theorem cell31 : Ranges 3651359 3653407 17527120 17527248 :=
  .leaf 3651359 2048 17527120 17527248 (by decide +kernel)
theorem curvGroup52 : Ranges 3587871 3653407 605045803 605050155 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
