import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3194655 3196703 23370688 23370821 :=
  .leaf 3194655 2048 23370688 23370821 (by decide +kernel)
private theorem cell1 : Ranges 3196703 3198751 24922646 24922788 :=
  .leaf 3196703 2048 24922646 24922788 (by decide +kernel)
private theorem cell2 : Ranges 3198751 3200799 25769434 25769581 :=
  .leaf 3198751 2048 25769434 25769581 (by decide +kernel)
private theorem cell3 : Ranges 3200799 3202847 25913727 25913875 :=
  .leaf 3200799 2048 25913727 25913875 (by decide +kernel)
private theorem cell4 : Ranges 3202847 3204895 22735704 22735834 :=
  .leaf 3202847 2048 22735704 22735834 (by decide +kernel)
private theorem cell5 : Ranges 3204895 3206943 24104472 24104611 :=
  .leaf 3204895 2048 24104472 24104611 (by decide +kernel)
private theorem cell6 : Ranges 3206943 3208991 25123502 25123646 :=
  .leaf 3206943 2048 25123502 25123646 (by decide +kernel)
private theorem cell7 : Ranges 3208991 3211039 24918983 24919126 :=
  .leaf 3208991 2048 24918983 24919126 (by decide +kernel)
private theorem cell8 : Ranges 3211039 3213087 23323674 23323808 :=
  .leaf 3211039 2048 23323674 23323808 (by decide +kernel)
private theorem cell9 : Ranges 3213087 3215135 23468381 23468516 :=
  .leaf 3213087 2048 23468381 23468516 (by decide +kernel)
private theorem cell10 : Ranges 3215135 3217183 25004291 25004436 :=
  .leaf 3215135 2048 25004291 25004436 (by decide +kernel)
private theorem cell11 : Ranges 3217183 3219231 23414050 23414185 :=
  .leaf 3217183 2048 23414050 23414185 (by decide +kernel)
private theorem cell12 : Ranges 3219231 3221279 23039387 23039520 :=
  .leaf 3219231 2048 23039387 23039520 (by decide +kernel)
private theorem cell13 : Ranges 3221279 3223327 23704600 23704737 :=
  .leaf 3221279 2048 23704600 23704737 (by decide +kernel)
private theorem cell14 : Ranges 3223327 3225375 24540063 24540205 :=
  .leaf 3223327 2048 24540063 24540205 (by decide +kernel)
private theorem cell15 : Ranges 3225375 3227423 22439627 22439757 :=
  .leaf 3225375 2048 22439627 22439757 (by decide +kernel)
private theorem cell16 : Ranges 3227423 3229471 25343968 25344115 :=
  .leaf 3227423 2048 25343968 25344115 (by decide +kernel)
private theorem cell17 : Ranges 3229471 3231519 22041970 22042098 :=
  .leaf 3229471 2048 22041970 22042098 (by decide +kernel)
private theorem cell18 : Ranges 3231519 3233567 24768008 24768152 :=
  .leaf 3231519 2048 24768008 24768152 (by decide +kernel)
private theorem cell19 : Ranges 3233567 3235615 23536119 23536256 :=
  .leaf 3233567 2048 23536119 23536256 (by decide +kernel)
private theorem cell20 : Ranges 3235615 3237663 25910964 25911115 :=
  .leaf 3235615 2048 25910964 25911115 (by decide +kernel)
private theorem cell21 : Ranges 3237663 3239711 23994973 23995113 :=
  .leaf 3237663 2048 23994973 23995113 (by decide +kernel)
private theorem cell22 : Ranges 3239711 3241759 21227691 21227815 :=
  .leaf 3239711 2048 21227691 21227815 (by decide +kernel)
private theorem cell23 : Ranges 3241759 3243807 22058005 22058134 :=
  .leaf 3241759 2048 22058005 22058134 (by decide +kernel)
private theorem cell24 : Ranges 3243807 3245855 23398203 23398340 :=
  .leaf 3243807 2048 23398203 23398340 (by decide +kernel)
private theorem cell25 : Ranges 3245855 3247903 24564418 24564562 :=
  .leaf 3245855 2048 24564418 24564562 (by decide +kernel)
private theorem cell26 : Ranges 3247903 3249951 21809425 21809553 :=
  .leaf 3247903 2048 21809425 21809553 (by decide +kernel)
private theorem cell27 : Ranges 3249951 3251999 23996152 23996293 :=
  .leaf 3249951 2048 23996152 23996293 (by decide +kernel)
private theorem cell28 : Ranges 3251999 3254047 21418465 21418591 :=
  .leaf 3251999 2048 21418465 21418591 (by decide +kernel)
private theorem cell29 : Ranges 3254047 3256095 24279027 24279170 :=
  .leaf 3254047 2048 24279027 24279170 (by decide +kernel)
private theorem cell30 : Ranges 3256095 3258143 22893601 22893736 :=
  .leaf 3256095 2048 22893601 22893736 (by decide +kernel)
private theorem cell31 : Ranges 3258143 3260191 23882915 23883056 :=
  .leaf 3258143 2048 23882915 23883056 (by decide +kernel)
theorem curvGroup46 : Ranges 3194655 3260191 760917133 760921545 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
