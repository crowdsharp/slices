import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5160735 5162783 9827671 9827808 :=
  .leaf 5160735 2048 9827671 9827808 (by decide +kernel)
private theorem cell1 : Ranges 5162783 5164831 9103402 9103529 :=
  .leaf 5162783 2048 9103402 9103529 (by decide +kernel)
private theorem cell2 : Ranges 5164831 5166879 9096756 9096883 :=
  .leaf 5164831 2048 9096756 9096883 (by decide +kernel)
private theorem cell3 : Ranges 5166879 5168927 9591041 9591175 :=
  .leaf 5166879 2048 9591041 9591175 (by decide +kernel)
private theorem cell4 : Ranges 5168927 5170975 9369524 9369655 :=
  .leaf 5168927 2048 9369524 9369655 (by decide +kernel)
private theorem cell5 : Ranges 5170975 5173023 10291716 10291860 :=
  .leaf 5170975 2048 10291716 10291860 (by decide +kernel)
private theorem cell6 : Ranges 5173023 5175071 9355289 9355420 :=
  .leaf 5173023 2048 9355289 9355420 (by decide +kernel)
private theorem cell7 : Ranges 5175071 5177119 8492172 8492291 :=
  .leaf 5175071 2048 8492172 8492291 (by decide +kernel)
private theorem cell8 : Ranges 5177119 5179167 9484144 9484277 :=
  .leaf 5177119 2048 9484144 9484277 (by decide +kernel)
private theorem cell9 : Ranges 5179167 5181215 8693342 8693464 :=
  .leaf 5179167 2048 8693342 8693464 (by decide +kernel)
private theorem cell10 : Ranges 5181215 5183263 9043315 9043442 :=
  .leaf 5181215 2048 9043315 9043442 (by decide +kernel)
private theorem cell11 : Ranges 5183263 5185311 9819157 9819295 :=
  .leaf 5183263 2048 9819157 9819295 (by decide +kernel)
private theorem cell12 : Ranges 5185311 5187359 9385316 9385448 :=
  .leaf 5185311 2048 9385316 9385448 (by decide +kernel)
private theorem cell13 : Ranges 5187359 5189407 9165067 9165196 :=
  .leaf 5187359 2048 9165067 9165196 (by decide +kernel)
private theorem cell14 : Ranges 5189407 5191455 9868149 9868288 :=
  .leaf 5189407 2048 9868149 9868288 (by decide +kernel)
private theorem cell15 : Ranges 5191455 5193503 8371140 8371258 :=
  .leaf 5191455 2048 8371140 8371258 (by decide +kernel)
private theorem cell16 : Ranges 5193503 5195551 9428591 9428724 :=
  .leaf 5193503 2048 9428591 9428724 (by decide +kernel)
private theorem cell17 : Ranges 5195551 5197599 9563321 9563456 :=
  .leaf 5195551 2048 9563321 9563456 (by decide +kernel)
private theorem cell18 : Ranges 5197599 5199647 9910079 9910219 :=
  .leaf 5197599 2048 9910079 9910219 (by decide +kernel)
private theorem cell19 : Ranges 5199647 5201695 9336703 9336835 :=
  .leaf 5199647 2048 9336703 9336835 (by decide +kernel)
private theorem cell20 : Ranges 5201695 5203743 9824715 9824854 :=
  .leaf 5201695 2048 9824715 9824854 (by decide +kernel)
private theorem cell21 : Ranges 5203743 5205791 9888269 9888409 :=
  .leaf 5203743 2048 9888269 9888409 (by decide +kernel)
private theorem cell22 : Ranges 5205791 5207839 10022200 10022342 :=
  .leaf 5205791 2048 10022200 10022342 (by decide +kernel)
private theorem cell23 : Ranges 5207839 5209887 8392530 8392649 :=
  .leaf 5207839 2048 8392530 8392649 (by decide +kernel)
private theorem cell24 : Ranges 5209887 5211935 9020731 9020859 :=
  .leaf 5209887 2048 9020731 9020859 (by decide +kernel)
private theorem cell25 : Ranges 5211935 5213983 9718230 9718368 :=
  .leaf 5211935 2048 9718230 9718368 (by decide +kernel)
private theorem cell26 : Ranges 5213983 5216031 9851821 9851961 :=
  .leaf 5213983 2048 9851821 9851961 (by decide +kernel)
private theorem cell27 : Ranges 5216031 5218079 8930492 8930619 :=
  .leaf 5216031 2048 8930492 8930619 (by decide +kernel)
private theorem cell28 : Ranges 5218079 5220127 9556264 9556400 :=
  .leaf 5218079 2048 9556264 9556400 (by decide +kernel)
private theorem cell29 : Ranges 5220127 5222175 9619566 9619703 :=
  .leaf 5220127 2048 9619566 9619703 (by decide +kernel)
private theorem cell30 : Ranges 5222175 5224223 8209279 8209396 :=
  .leaf 5222175 2048 8209279 8209396 (by decide +kernel)
private theorem cell31 : Ranges 5224223 5226271 9956269 9956411 :=
  .leaf 5224223 2048 9956269 9956411 (by decide +kernel)
theorem curvGroup76 : Ranges 5160735 5226271 300186261 300190494 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
