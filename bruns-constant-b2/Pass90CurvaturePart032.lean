import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2277151 2279199 45914235 45914375 :=
  .leaf 2277151 2048 45914235 45914375 (by decide +kernel)
private theorem cell1 : Ranges 2279199 2281247 44517309 44517445 :=
  .leaf 2279199 2048 44517309 44517445 (by decide +kernel)
private theorem cell2 : Ranges 2281247 2283295 39178451 39178572 :=
  .leaf 2281247 2048 39178451 39178572 (by decide +kernel)
private theorem cell3 : Ranges 2283295 2285343 45027117 45027259 :=
  .leaf 2283295 2048 45027117 45027259 (by decide +kernel)
private theorem cell4 : Ranges 2285343 2287391 47248364 47248508 :=
  .leaf 2285343 2048 47248364 47248508 (by decide +kernel)
private theorem cell5 : Ranges 2287391 2289439 45531683 45531823 :=
  .leaf 2287391 2048 45531683 45531823 (by decide +kernel)
private theorem cell6 : Ranges 2289439 2291487 46110365 46110508 :=
  .leaf 2289439 2048 46110365 46110508 (by decide +kernel)
private theorem cell7 : Ranges 2291487 2293535 44728571 44728709 :=
  .leaf 2291487 2048 44728571 44728709 (by decide +kernel)
private theorem cell8 : Ranges 2293535 2295583 46283483 46283627 :=
  .leaf 2293535 2048 46283483 46283627 (by decide +kernel)
private theorem cell9 : Ranges 2295583 2297631 42626135 42626266 :=
  .leaf 2295583 2048 42626135 42626266 (by decide +kernel)
private theorem cell10 : Ranges 2297631 2299679 48404644 48404794 :=
  .leaf 2297631 2048 48404644 48404794 (by decide +kernel)
private theorem cell11 : Ranges 2299679 2301727 49295654 49295810 :=
  .leaf 2299679 2048 49295654 49295810 (by decide +kernel)
private theorem cell12 : Ranges 2301727 2303775 43709706 43709842 :=
  .leaf 2301727 2048 43709706 43709842 (by decide +kernel)
private theorem cell13 : Ranges 2303775 2305823 42346089 42346223 :=
  .leaf 2303775 2048 42346089 42346223 (by decide +kernel)
private theorem cell14 : Ranges 2305823 2307871 44210678 44210815 :=
  .leaf 2305823 2048 44210678 44210815 (by decide +kernel)
private theorem cell15 : Ranges 2307871 2309919 49293680 49293835 :=
  .leaf 2307871 2048 49293680 49293835 (by decide +kernel)
private theorem cell16 : Ranges 2309919 2311967 45993994 45994140 :=
  .leaf 2309919 2048 45993994 45994140 (by decide +kernel)
private theorem cell17 : Ranges 2311967 2314015 39173667 39173791 :=
  .leaf 2311967 2048 39173667 39173791 (by decide +kernel)
private theorem cell18 : Ranges 2314015 2316063 44241258 44241396 :=
  .leaf 2314015 2048 44241258 44241396 (by decide +kernel)
private theorem cell19 : Ranges 2316063 2318111 42567006 42567144 :=
  .leaf 2316063 2048 42567006 42567144 (by decide +kernel)
private theorem cell20 : Ranges 2318111 2320159 44414736 44414876 :=
  .leaf 2318111 2048 44414736 44414876 (by decide +kernel)
private theorem cell21 : Ranges 2320159 2322207 42108074 42108206 :=
  .leaf 2320159 2048 42108074 42108206 (by decide +kernel)
private theorem cell22 : Ranges 2322207 2324255 45224593 45224736 :=
  .leaf 2322207 2048 45224593 45224736 (by decide +kernel)
private theorem cell23 : Ranges 2324255 2326303 40697294 40697422 :=
  .leaf 2324255 2048 40697294 40697422 (by decide +kernel)
private theorem cell24 : Ranges 2326303 2328351 48885419 48885574 :=
  .leaf 2326303 2048 48885419 48885574 (by decide +kernel)
private theorem cell25 : Ranges 2328351 2330399 40882982 40883114 :=
  .leaf 2328351 2048 40882982 40883114 (by decide +kernel)
private theorem cell26 : Ranges 2330399 2332447 41764043 41764176 :=
  .leaf 2330399 2048 41764043 41764176 (by decide +kernel)
private theorem cell27 : Ranges 2332447 2334495 48645069 48645224 :=
  .leaf 2332447 2048 48645069 48645224 (by decide +kernel)
private theorem cell28 : Ranges 2334495 2336543 44464604 44464745 :=
  .leaf 2334495 2048 44464604 44464745 (by decide +kernel)
private theorem cell29 : Ranges 2336543 2338591 40931123 40931253 :=
  .leaf 2336543 2048 40931123 40931253 (by decide +kernel)
private theorem cell30 : Ranges 2338591 2340639 43063834 43063973 :=
  .leaf 2338591 2048 43063834 43063973 (by decide +kernel)
private theorem cell31 : Ranges 2340639 2342687 46132420 46132567 :=
  .leaf 2340639 2048 46132420 46132567 (by decide +kernel)
theorem curvGroup32 : Ranges 2277151 2342687 1423616280 1423620748 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
