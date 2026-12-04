import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5226271 5228319 9037949 9038078 :=
  .leaf 5226271 2048 9037949 9038078 (by decide +kernel)
private theorem cell1 : Ranges 5228319 5230367 9591421 9591558 :=
  .leaf 5228319 2048 9591421 9591558 (by decide +kernel)
private theorem cell2 : Ranges 5230367 5232415 9164780 9164911 :=
  .leaf 5230367 2048 9164780 9164911 (by decide +kernel)
private theorem cell3 : Ranges 5232415 5234463 9018093 9018222 :=
  .leaf 5232415 2048 9018093 9018222 (by decide +kernel)
private theorem cell4 : Ranges 5234463 5236511 9221168 9221300 :=
  .leaf 5234463 2048 9221168 9221300 (by decide +kernel)
private theorem cell5 : Ranges 5236511 5238559 9632911 9633049 :=
  .leaf 5236511 2048 9632911 9633049 (by decide +kernel)
private theorem cell6 : Ranges 5238559 5240607 9207572 9207704 :=
  .leaf 5238559 2048 9207572 9207704 (by decide +kernel)
private theorem cell7 : Ranges 5240607 5242655 8573755 8573878 :=
  .leaf 5240607 2048 8573755 8573878 (by decide +kernel)
private theorem cell8 : Ranges 5242655 5244703 10517811 10517962 :=
  .leaf 5242655 2048 10517811 10517962 (by decide +kernel)
private theorem cell9 : Ranges 5244703 5246751 9256886 9257019 :=
  .leaf 5244703 2048 9256886 9257019 (by decide +kernel)
private theorem cell10 : Ranges 5246751 5248799 9528451 9528588 :=
  .leaf 5246751 2048 9528451 9528588 (by decide +kernel)
private theorem cell11 : Ranges 5248799 5250847 10355457 10355606 :=
  .leaf 5248799 2048 10355457 10355606 (by decide +kernel)
private theorem cell12 : Ranges 5250847 5252895 9305983 9306117 :=
  .leaf 5250847 2048 9305983 9306117 (by decide +kernel)
private theorem cell13 : Ranges 5252895 5254943 8813623 8813750 :=
  .leaf 5252895 2048 8813623 8813750 (by decide +kernel)
private theorem cell14 : Ranges 5254943 5256991 8668490 8668615 :=
  .leaf 5254943 2048 8668490 8668615 (by decide +kernel)
private theorem cell15 : Ranges 5256991 5259039 8315697 8315817 :=
  .leaf 5256991 2048 8315697 8315817 (by decide +kernel)
private theorem cell16 : Ranges 5259039 5261087 9625361 9625500 :=
  .leaf 5259039 2048 9625361 9625500 (by decide +kernel)
private theorem cell17 : Ranges 5261087 5263135 9134015 9134147 :=
  .leaf 5261087 2048 9134015 9134147 (by decide +kernel)
private theorem cell18 : Ranges 5263135 5265183 9611396 9611535 :=
  .leaf 5263135 2048 9611396 9611535 (by decide +kernel)
private theorem cell19 : Ranges 5265183 5267231 8844377 8844505 :=
  .leaf 5265183 2048 8844377 8844505 (by decide +kernel)
private theorem cell20 : Ranges 5267231 5269279 8907020 8907149 :=
  .leaf 5267231 2048 8907020 8907149 (by decide +kernel)
private theorem cell21 : Ranges 5269279 5271327 9728352 9728493 :=
  .leaf 5269279 2048 9728352 9728493 (by decide +kernel)
private theorem cell22 : Ranges 5271327 5273375 9445622 9445759 :=
  .leaf 5271327 2048 9445622 9445759 (by decide +kernel)
private theorem cell23 : Ranges 5273375 5275423 8956554 8956684 :=
  .leaf 5273375 2048 8956554 8956684 (by decide +kernel)
private theorem cell24 : Ranges 5275423 5277471 9018728 9018859 :=
  .leaf 5275423 2048 9018728 9018859 (by decide +kernel)
private theorem cell25 : Ranges 5277471 5279519 9149643 9149776 :=
  .leaf 5277471 2048 9149643 9149776 (by decide +kernel)
private theorem cell26 : Ranges 5279519 5281567 8455774 8455897 :=
  .leaf 5279519 2048 8455774 8455897 (by decide +kernel)
private theorem cell27 : Ranges 5281567 5283615 8793087 8793216 :=
  .leaf 5281567 2048 8793087 8793216 (by decide +kernel)
private theorem cell28 : Ranges 5283615 5285663 8100219 8100337 :=
  .leaf 5283615 2048 8100219 8100337 (by decide +kernel)
private theorem cell29 : Ranges 5285663 5287711 9123131 9123264 :=
  .leaf 5285663 2048 9123131 9123264 (by decide +kernel)
private theorem cell30 : Ranges 5287711 5289759 9527963 9528102 :=
  .leaf 5287711 2048 9527963 9528102 (by decide +kernel)
private theorem cell31 : Ranges 5289759 5291807 9863565 9863709 :=
  .leaf 5289759 2048 9863565 9863709 (by decide +kernel)
theorem curvGroup77 : Ranges 5226271 5291807 294494854 294499106 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
