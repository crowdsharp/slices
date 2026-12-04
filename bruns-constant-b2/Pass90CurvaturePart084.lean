import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5685023 5687071 8020948 8021082 :=
  .leaf 5685023 2048 8020948 8021082 (by decide +kernel)
private theorem cell1 : Ranges 5687071 5689119 7716433 7716562 :=
  .leaf 5687071 2048 7716433 7716562 (by decide +kernel)
private theorem cell2 : Ranges 5689119 5691167 8786940 8787087 :=
  .leaf 5689119 2048 8786940 8787087 (by decide +kernel)
private theorem cell3 : Ranges 5691167 5693215 7646396 7646524 :=
  .leaf 5691167 2048 7646396 7646524 (by decide +kernel)
private theorem cell4 : Ranges 5693215 5695263 7521992 7522118 :=
  .leaf 5693215 2048 7521992 7522118 (by decide +kernel)
private theorem cell5 : Ranges 5695263 5697311 8471382 8471524 :=
  .leaf 5695263 2048 8471382 8471524 (by decide +kernel)
private theorem cell6 : Ranges 5697311 5699359 8704063 8704209 :=
  .leaf 5697311 2048 8704063 8704209 (by decide +kernel)
private theorem cell7 : Ranges 5699359 5701407 7983246 7983380 :=
  .leaf 5699359 2048 7983246 7983380 (by decide +kernel)
private theorem cell8 : Ranges 5701407 5703455 8275482 8275621 :=
  .leaf 5701407 2048 8275482 8275621 (by decide +kernel)
private theorem cell9 : Ranges 5703455 5705503 7556040 7556167 :=
  .leaf 5703455 2048 7556040 7556167 (by decide +kernel)
private theorem cell10 : Ranges 5705503 5707551 7432075 7432200 :=
  .leaf 5705503 2048 7432075 7432200 (by decide +kernel)
private theorem cell11 : Ranges 5707551 5709599 7367688 7367812 :=
  .leaf 5707551 2048 7367688 7367812 (by decide +kernel)
private theorem cell12 : Ranges 5709599 5711647 7778358 7778489 :=
  .leaf 5709599 2048 7778358 7778489 (by decide +kernel)
private theorem cell13 : Ranges 5711647 5713695 8307123 8307263 :=
  .leaf 5711647 2048 8307123 8307263 (by decide +kernel)
private theorem cell14 : Ranges 5713695 5715743 8242336 8242475 :=
  .leaf 5713695 2048 8242336 8242475 (by decide +kernel)
private theorem cell15 : Ranges 5715743 5717791 7762718 7762849 :=
  .leaf 5715743 2048 7762718 7762849 (by decide +kernel)
private theorem cell16 : Ranges 5717791 5719839 8409114 8409256 :=
  .leaf 5717791 2048 8409114 8409256 (by decide +kernel)
private theorem cell17 : Ranges 5719839 5721887 7870617 7870750 :=
  .leaf 5719839 2048 7870617 7870750 (by decide +kernel)
private theorem cell18 : Ranges 5721887 5723935 7392467 7392592 :=
  .leaf 5721887 2048 7392467 7392592 (by decide +kernel)
private theorem cell19 : Ranges 5723935 5725983 7801048 7801180 :=
  .leaf 5723935 2048 7801048 7801180 (by decide +kernel)
private theorem cell20 : Ranges 5725983 5728031 8032064 8032200 :=
  .leaf 5725983 2048 8032064 8032200 (by decide +kernel)
private theorem cell21 : Ranges 5728031 5730079 7200462 7200584 :=
  .leaf 5728031 2048 7200462 7200584 (by decide +kernel)
private theorem cell22 : Ranges 5730079 5732127 8316238 8316379 :=
  .leaf 5730079 2048 8316238 8316379 (by decide +kernel)
private theorem cell23 : Ranges 5732127 5734175 7190893 7191015 :=
  .leaf 5732127 2048 7190893 7191015 (by decide +kernel)
private theorem cell24 : Ranges 5734175 5736223 7362595 7362720 :=
  .leaf 5734175 2048 7362595 7362720 (by decide +kernel)
private theorem cell25 : Ranges 5736223 5738271 7181147 7181269 :=
  .leaf 5736223 2048 7181147 7181269 (by decide +kernel)
private theorem cell26 : Ranges 5738271 5740319 8176336 8176475 :=
  .leaf 5738271 2048 8176336 8176475 (by decide +kernel)
private theorem cell27 : Ranges 5740319 5742367 7935802 7935937 :=
  .leaf 5740319 2048 7935802 7935937 (by decide +kernel)
private theorem cell28 : Ranges 5742367 5744415 8048055 8048192 :=
  .leaf 5742367 2048 8048055 8048192 (by decide +kernel)
private theorem cell29 : Ranges 5744415 5746463 7455548 7455675 :=
  .leaf 5744415 2048 7455548 7455675 (by decide +kernel)
private theorem cell30 : Ranges 5746463 5748511 7567839 7567968 :=
  .leaf 5746463 2048 7567839 7567968 (by decide +kernel)
private theorem cell31 : Ranges 5748511 5750559 7914710 7914845 :=
  .leaf 5748511 2048 7914710 7914845 (by decide +kernel)
theorem curvGroup84 : Ranges 5685023 5750559 251428155 251432399 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
