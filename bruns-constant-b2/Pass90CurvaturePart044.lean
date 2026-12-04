import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3063583 3065631 22040446 22040562 :=
  .leaf 3063583 2048 22040446 22040562 (by decide +kernel)
private theorem cell1 : Ranges 3065631 3067679 26188950 26189088 :=
  .leaf 3065631 2048 26188950 26189088 (by decide +kernel)
private theorem cell2 : Ranges 3067679 3069727 27483010 27483155 :=
  .leaf 3067679 2048 27483010 27483155 (by decide +kernel)
private theorem cell3 : Ranges 3069727 3071775 27827183 27827330 :=
  .leaf 3069727 2048 27827183 27827330 (by decide +kernel)
private theorem cell4 : Ranges 3071775 3073823 24957052 24957184 :=
  .leaf 3071775 2048 24957052 24957184 (by decide +kernel)
private theorem cell5 : Ranges 3073823 3075871 29081400 29081554 :=
  .leaf 3073823 2048 29081400 29081554 (by decide +kernel)
private theorem cell6 : Ranges 3075871 3077919 27158019 27158163 :=
  .leaf 3075871 2048 27158019 27158163 (by decide +kernel)
private theorem cell7 : Ranges 3077919 3079967 25617055 25617191 :=
  .leaf 3077919 2048 25617055 25617191 (by decide +kernel)
private theorem cell8 : Ranges 3079967 3082015 26902175 26902318 :=
  .leaf 3079967 2048 26902175 26902318 (by decide +kernel)
private theorem cell9 : Ranges 3082015 3084063 23862604 23862731 :=
  .leaf 3082015 2048 23862604 23862731 (by decide +kernel)
private theorem cell10 : Ranges 3084063 3086111 27023094 27023238 :=
  .leaf 3084063 2048 27023094 27023238 (by decide +kernel)
private theorem cell11 : Ranges 3086111 3088159 26801131 26801274 :=
  .leaf 3086111 2048 26801131 26801274 (by decide +kernel)
private theorem cell12 : Ranges 3088159 3090207 26769455 26769598 :=
  .leaf 3088159 2048 26769455 26769598 (by decide +kernel)
private theorem cell13 : Ranges 3090207 3092255 26549281 26549423 :=
  .leaf 3090207 2048 26549281 26549423 (by decide +kernel)
private theorem cell14 : Ranges 3092255 3094303 25769537 25769675 :=
  .leaf 3092255 2048 25769537 25769675 (by decide +kernel)
private theorem cell15 : Ranges 3094303 3096351 24990422 24990556 :=
  .leaf 3094303 2048 24990422 24990556 (by decide +kernel)
private theorem cell16 : Ranges 3096351 3098399 23471440 23471566 :=
  .leaf 3096351 2048 23471440 23471566 (by decide +kernel)
private theorem cell17 : Ranges 3098399 3100447 23814669 23814797 :=
  .leaf 3098399 2048 23814669 23814797 (by decide +kernel)
private theorem cell18 : Ranges 3100447 3102495 23968773 23968902 :=
  .leaf 3100447 2048 23968773 23968902 (by decide +kernel)
private theorem cell19 : Ranges 3102495 3104543 26911070 26911215 :=
  .leaf 3102495 2048 26911070 26911215 (by decide +kernel)
private theorem cell20 : Ranges 3104543 3106591 25765506 25765645 :=
  .leaf 3104543 2048 25765506 25765645 (by decide +kernel)
private theorem cell21 : Ranges 3106591 3108639 26658399 26658543 :=
  .leaf 3106591 2048 26658399 26658543 (by decide +kernel)
private theorem cell22 : Ranges 3108639 3110687 25516443 25516581 :=
  .leaf 3108639 2048 25516443 25516581 (by decide +kernel)
private theorem cell23 : Ranges 3110687 3112735 24008519 24008649 :=
  .leaf 3110687 2048 24008519 24008649 (by decide +kernel)
private theorem cell24 : Ranges 3112735 3114783 25085173 25085309 :=
  .leaf 3112735 2048 25085173 25085309 (by decide +kernel)
private theorem cell25 : Ranges 3114783 3116831 26712362 26712507 :=
  .leaf 3114783 2048 26712362 26712507 (by decide +kernel)
private theorem cell26 : Ranges 3116831 3118879 27782662 27782813 :=
  .leaf 3116831 2048 27782662 27782813 (by decide +kernel)
private theorem cell27 : Ranges 3118879 3120927 24257583 24257715 :=
  .leaf 3118879 2048 24257583 24257715 (by decide +kernel)
private theorem cell28 : Ranges 3120927 3122975 24595600 24595734 :=
  .leaf 3120927 2048 24595600 24595734 (by decide +kernel)
private theorem cell29 : Ranges 3122975 3125023 24749244 24749379 :=
  .leaf 3122975 2048 24749244 24749379 (by decide +kernel)
private theorem cell30 : Ranges 3125023 3127071 23436869 23436997 :=
  .leaf 3125023 2048 23436869 23436997 (by decide +kernel)
private theorem cell31 : Ranges 3127071 3129119 26700097 26700243 :=
  .leaf 3127071 2048 26700097 26700243 (by decide +kernel)
theorem curvGroup44 : Ranges 3063583 3129119 822455223 822459635 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
