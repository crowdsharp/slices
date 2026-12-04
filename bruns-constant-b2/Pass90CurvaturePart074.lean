import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5029663 5031711 9032448 9032568 :=
  .leaf 5029663 2048 9032448 9032568 (by decide +kernel)
private theorem cell1 : Ranges 5031711 5033759 10153871 10154006 :=
  .leaf 5031711 2048 10153871 10154006 (by decide +kernel)
private theorem cell2 : Ranges 5033759 5035807 9995682 9995815 :=
  .leaf 5033759 2048 9995682 9995815 (by decide +kernel)
private theorem cell3 : Ranges 5035807 5037855 9237030 9237153 :=
  .leaf 5035807 2048 9237030 9237153 (by decide +kernel)
private theorem cell4 : Ranges 5037855 5039903 10280671 10280808 :=
  .leaf 5037855 2048 10280671 10280808 (by decide +kernel)
private theorem cell5 : Ranges 5039903 5041951 10272698 10272835 :=
  .leaf 5039903 2048 10272698 10272835 (by decide +kernel)
private theorem cell6 : Ranges 5041951 5043999 9665626 9665755 :=
  .leaf 5041951 2048 9665626 9665755 (by decide +kernel)
private theorem cell7 : Ranges 5043999 5046047 9358879 9359004 :=
  .leaf 5043999 2048 9358879 9359004 (by decide +kernel)
private theorem cell8 : Ranges 5046047 5048095 9800547 9800678 :=
  .leaf 5046047 2048 9800547 9800678 (by decide +kernel)
private theorem cell9 : Ranges 5048095 5050143 9195017 9195140 :=
  .leaf 5048095 2048 9195017 9195140 (by decide +kernel)
private theorem cell10 : Ranges 5050143 5052191 10084574 10084709 :=
  .leaf 5050143 2048 10084574 10084709 (by decide +kernel)
private theorem cell11 : Ranges 5052191 5054239 10226190 10226327 :=
  .leaf 5052191 2048 10226190 10226327 (by decide +kernel)
private theorem cell12 : Ranges 5054239 5056287 10442292 10442433 :=
  .leaf 5054239 2048 10442292 10442433 (by decide +kernel)
private theorem cell13 : Ranges 5056287 5058335 10434470 10434610 :=
  .leaf 5056287 2048 10434470 10434610 (by decide +kernel)
private theorem cell14 : Ranges 5058335 5060383 9830701 9830833 :=
  .leaf 5058335 2048 9830701 9830833 (by decide +kernel)
private theorem cell15 : Ranges 5060383 5062431 9376546 9376672 :=
  .leaf 5060383 2048 9376546 9376672 (by decide +kernel)
private theorem cell16 : Ranges 5062431 5064479 9369731 9369857 :=
  .leaf 5062431 2048 9369731 9369857 (by decide +kernel)
private theorem cell17 : Ranges 5064479 5066527 10179795 10179932 :=
  .leaf 5064479 2048 10179795 10179932 (by decide +kernel)
private theorem cell18 : Ranges 5066527 5068575 9652279 9652409 :=
  .leaf 5066527 2048 9652279 9652409 (by decide +kernel)
private theorem cell19 : Ranges 5068575 5070623 10090148 10090284 :=
  .leaf 5068575 2048 10090148 10090284 (by decide +kernel)
private theorem cell20 : Ranges 5070623 5072671 9638165 9638295 :=
  .leaf 5070623 2048 9638165 9638295 (by decide +kernel)
private theorem cell21 : Ranges 5072671 5074719 9408324 9408451 :=
  .leaf 5072671 2048 9408324 9408451 (by decide +kernel)
private theorem cell22 : Ranges 5074719 5076767 10437696 10437837 :=
  .leaf 5074719 2048 10437696 10437837 (by decide +kernel)
private theorem cell23 : Ranges 5076767 5078815 9689878 9690009 :=
  .leaf 5076767 2048 9689878 9690009 (by decide +kernel)
private theorem cell24 : Ranges 5078815 5080863 10052332 10052468 :=
  .leaf 5078815 2048 10052332 10052468 (by decide +kernel)
private theorem cell25 : Ranges 5080863 5082911 10044502 10044638 :=
  .leaf 5080863 2048 10044502 10044638 (by decide +kernel)
private theorem cell26 : Ranges 5082911 5084959 9667926 9668057 :=
  .leaf 5082911 2048 9667926 9668057 (by decide +kernel)
private theorem cell27 : Ranges 5084959 5087007 9734713 9734845 :=
  .leaf 5084959 2048 9734713 9734845 (by decide +kernel)
private theorem cell28 : Ranges 5087007 5089055 9948629 9948764 :=
  .leaf 5087007 2048 9948629 9948764 (by decide +kernel)
private theorem cell29 : Ranges 5089055 5091103 9867188 9867322 :=
  .leaf 5089055 2048 9867188 9867322 (by decide +kernel)
private theorem cell30 : Ranges 5091103 5093151 10080315 10080452 :=
  .leaf 5091103 2048 10080315 10080452 (by decide +kernel)
private theorem cell31 : Ranges 5093151 5095199 9558213 9558343 :=
  .leaf 5093151 2048 9558213 9558343 (by decide +kernel)
theorem curvGroup74 : Ranges 5029663 5095199 314807076 314811309 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
