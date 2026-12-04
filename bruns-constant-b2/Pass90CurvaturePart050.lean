import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3456799 3458847 20021084 20021217 :=
  .leaf 3456799 2048 20021084 20021217 (by decide +kernel)
private theorem cell1 : Ranges 3458847 3460895 19241386 19241513 :=
  .leaf 3458847 2048 19241386 19241513 (by decide +kernel)
private theorem cell2 : Ranges 3460895 3462943 19371820 19371948 :=
  .leaf 3460895 2048 19371820 19371948 (by decide +kernel)
private theorem cell3 : Ranges 3462943 3464991 19954972 19955105 :=
  .leaf 3462943 2048 19954972 19955105 (by decide +kernel)
private theorem cell4 : Ranges 3464991 3467039 20838771 20838909 :=
  .leaf 3464991 2048 20838771 20838909 (by decide +kernel)
private theorem cell5 : Ranges 3467039 3469087 21418598 21418740 :=
  .leaf 3467039 2048 21418598 21418740 (by decide +kernel)
private theorem cell6 : Ranges 3469087 3471135 18683787 18683912 :=
  .leaf 3469087 2048 18683787 18683912 (by decide +kernel)
private theorem cell7 : Ranges 3471135 3473183 20769629 20769767 :=
  .leaf 3471135 2048 20769629 20769767 (by decide +kernel)
private theorem cell8 : Ranges 3473183 3475231 20446776 20446912 :=
  .leaf 3473183 2048 20446776 20446912 (by decide +kernel)
private theorem cell9 : Ranges 3475231 3477279 18021005 18021125 :=
  .leaf 3475231 2048 18021005 18021125 (by decide +kernel)
private theorem cell10 : Ranges 3477279 3479327 19651741 19651872 :=
  .leaf 3477279 2048 19651741 19651872 (by decide +kernel)
private theorem cell11 : Ranges 3479327 3481375 20828448 20828587 :=
  .leaf 3479327 2048 20828448 20828587 (by decide +kernel)
private theorem cell12 : Ranges 3481375 3483423 17662672 17662790 :=
  .leaf 3481375 2048 17662672 17662790 (by decide +kernel)
private theorem cell13 : Ranges 3483423 3485471 20036227 20036362 :=
  .leaf 3483423 2048 20036227 20036362 (by decide +kernel)
private theorem cell14 : Ranges 3485471 3487519 20461125 20461262 :=
  .leaf 3485471 2048 20461125 20461262 (by decide +kernel)
private theorem cell15 : Ranges 3487519 3489567 18499198 18499322 :=
  .leaf 3487519 2048 18499198 18499322 (by decide +kernel)
private theorem cell16 : Ranges 3489567 3491615 20863263 20863403 :=
  .leaf 3489567 2048 20863263 20863403 (by decide +kernel)
private theorem cell17 : Ranges 3491615 3493663 21138548 21138690 :=
  .leaf 3491615 2048 21138548 21138690 (by decide +kernel)
private theorem cell18 : Ranges 3493663 3495711 19925916 19926051 :=
  .leaf 3493663 2048 19925916 19926051 (by decide +kernel)
private theorem cell19 : Ranges 3495711 3497759 18864664 18864791 :=
  .leaf 3495711 2048 18864664 18864791 (by decide +kernel)
private theorem cell20 : Ranges 3497759 3499807 20920297 20920438 :=
  .leaf 3497759 2048 20920297 20920438 (by decide +kernel)
private theorem cell21 : Ranges 3499807 3501855 17785406 17785526 :=
  .leaf 3499807 2048 17785406 17785526 (by decide +kernel)
private theorem cell22 : Ranges 3501855 3503903 21170828 21170971 :=
  .leaf 3501855 2048 21170828 21170971 (by decide +kernel)
private theorem cell23 : Ranges 3503903 3505951 21296463 21296607 :=
  .leaf 3503903 2048 21296463 21296607 (by decide +kernel)
private theorem cell24 : Ranges 3505951 3507999 18465834 18465959 :=
  .leaf 3505951 2048 18465834 18465959 (by decide +kernel)
private theorem cell25 : Ranges 3507999 3510047 19626349 19626482 :=
  .leaf 3507999 2048 19626349 19626482 (by decide +kernel)
private theorem cell26 : Ranges 3510047 3512095 20636695 20636835 :=
  .leaf 3510047 2048 20636695 20636835 (by decide +kernel)
private theorem cell27 : Ranges 3512095 3514143 21056763 21056906 :=
  .leaf 3512095 2048 21056763 21056906 (by decide +kernel)
private theorem cell28 : Ranges 3514143 3516191 19856758 19856893 :=
  .leaf 3514143 2048 19856758 19856893 (by decide +kernel)
private theorem cell29 : Ranges 3516191 3518239 18218447 18218571 :=
  .leaf 3516191 2048 18218447 18218571 (by decide +kernel)
private theorem cell30 : Ranges 3518239 3520287 20400215 20400354 :=
  .leaf 3518239 2048 20400215 20400354 (by decide +kernel)
private theorem cell31 : Ranges 3520287 3522335 19352134 19352266 :=
  .leaf 3520287 2048 19352134 19352266 (by decide +kernel)
theorem curvGroup50 : Ranges 3456799 3522335 635485819 635490086 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
