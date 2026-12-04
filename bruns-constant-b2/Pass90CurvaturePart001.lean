import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 245535 247583 3306746798 3306747187 :=
  .leaf 245535 2048 3306746798 3306747187 (by decide +kernel)
private theorem cell1 : Ranges 247583 249631 3536872186 3536872640 :=
  .leaf 247583 2048 3536872186 3536872640 (by decide +kernel)
private theorem cell2 : Ranges 249631 251679 3225951870 3225952330 :=
  .leaf 249631 2048 3225951870 3225952330 (by decide +kernel)
private theorem cell3 : Ranges 251679 253727 3024070698 3024071171 :=
  .leaf 251679 2048 3024070698 3024071171 (by decide +kernel)
private theorem cell4 : Ranges 253727 255775 3266099382 3266099942 :=
  .leaf 253727 2048 3266099382 3266099942 (by decide +kernel)
private theorem cell5 : Ranges 255775 257823 2880218707 2880219246 :=
  .leaf 255775 2048 2880218707 2880219246 (by decide +kernel)
private theorem cell6 : Ranges 257823 259871 3153718719 3153719358 :=
  .leaf 257823 2048 3153718719 3153719358 (by decide +kernel)
private theorem cell7 : Ranges 259871 261919 2797012284 2797012911 :=
  .leaf 259871 2048 2797012284 2797012911 (by decide +kernel)
private theorem cell8 : Ranges 261919 263967 3009012893 3009013581 :=
  .leaf 261919 2048 3009012893 3009013581 (by decide +kernel)
private theorem cell9 : Ranges 263967 266015 2860119127 2860119735 :=
  .leaf 263967 2048 2860119127 2860119735 (by decide +kernel)
private theorem cell10 : Ranges 266015 268063 3222132413 3222133035 :=
  .leaf 266015 2048 3222132413 3222133035 (by decide +kernel)
private theorem cell11 : Ranges 268063 270111 2693884890 2693885367 :=
  .leaf 268063 2048 2693884890 2693885367 (by decide +kernel)
private theorem cell12 : Ranges 270111 272159 2794219930 2794220404 :=
  .leaf 270111 2048 2794219930 2794220404 (by decide +kernel)
private theorem cell13 : Ranges 272159 274207 2738771585 2738772022 :=
  .leaf 272159 2048 2738771585 2738772022 (by decide +kernel)
private theorem cell14 : Ranges 274207 276255 2766159837 2766160235 :=
  .leaf 274207 2048 2766159837 2766160235 (by decide +kernel)
private theorem cell15 : Ranges 276255 278303 2582561989 2582562346 :=
  .leaf 276255 2048 2582561989 2582562346 (by decide +kernel)
private theorem cell16 : Ranges 278303 280351 2595915346 2595915683 :=
  .leaf 278303 2048 2595915346 2595915683 (by decide +kernel)
private theorem cell17 : Ranges 280351 282399 2736059995 2736060324 :=
  .leaf 280351 2048 2736059995 2736060324 (by decide +kernel)
private theorem cell18 : Ranges 282399 284447 2464239953 2464240238 :=
  .leaf 282399 2048 2464239953 2464240238 (by decide +kernel)
private theorem cell19 : Ranges 284447 286495 2510470745 2510471021 :=
  .leaf 284447 2048 2510470745 2510471021 (by decide +kernel)
private theorem cell20 : Ranges 286495 288543 2278213353 2278213600 :=
  .leaf 286495 2048 2278213353 2278213600 (by decide +kernel)
private theorem cell21 : Ranges 288543 290591 2550482646 2550482916 :=
  .leaf 288543 2048 2550482646 2550482916 (by decide +kernel)
private theorem cell22 : Ranges 290591 292639 2413573847 2413574085 :=
  .leaf 290591 2048 2413573847 2413574085 (by decide +kernel)
private theorem cell23 : Ranges 292639 294687 2264488864 2264489087 :=
  .leaf 292639 2048 2264488864 2264489087 (by decide +kernel)
private theorem cell24 : Ranges 294687 296735 2351725493 2351725715 :=
  .leaf 294687 2048 2351725493 2351725715 (by decide +kernel)
private theorem cell25 : Ranges 296735 298783 2236186629 2236186835 :=
  .leaf 296735 2048 2236186629 2236186835 (by decide +kernel)
private theorem cell26 : Ranges 298783 300831 2292292106 2292292317 :=
  .leaf 298783 2048 2292292106 2292292317 (by decide +kernel)
private theorem cell27 : Ranges 300831 302879 2180902978 2180903178 :=
  .leaf 300831 2048 2180902978 2180903178 (by decide +kernel)
private theorem cell28 : Ranges 302879 304927 2457533651 2457533862 :=
  .leaf 302879 2048 2457533651 2457533862 (by decide +kernel)
private theorem cell29 : Ranges 304927 306975 2290771990 2290772179 :=
  .leaf 304927 2048 2290771990 2290772179 (by decide +kernel)
private theorem cell30 : Ranges 306975 309023 2074185061 2074185249 :=
  .leaf 306975 2048 2074185061 2074185249 (by decide +kernel)
private theorem cell31 : Ranges 309023 311071 2129053896 2129054078 :=
  .leaf 309023 2048 2129053896 2129054078 (by decide +kernel)
theorem curvGroup1 : Ranges 245535 311071 85683649861 85683661877 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
