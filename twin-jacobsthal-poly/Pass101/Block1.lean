import Pass101.Data

namespace Subcubic.Pass101.Mod30030
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem part192 : RangeOK 192 200 := by
  apply checked
  decide +kernel

private theorem part200 : RangeOK 200 208 := by
  apply checked
  decide +kernel

private theorem part208 : RangeOK 208 216 := by
  apply checked
  decide +kernel

private theorem part216 : RangeOK 216 224 := by
  apply checked
  decide +kernel

private theorem part224 : RangeOK 224 232 := by
  apply checked
  decide +kernel

private theorem part232 : RangeOK 232 240 := by
  apply checked
  decide +kernel

private theorem part240 : RangeOK 240 248 := by
  apply checked
  decide +kernel

private theorem part248 : RangeOK 248 256 := by
  apply checked
  decide +kernel

private theorem part256 : RangeOK 256 264 := by
  apply checked
  decide +kernel

private theorem part264 : RangeOK 264 272 := by
  apply checked
  decide +kernel

private theorem part272 : RangeOK 272 280 := by
  apply checked
  decide +kernel

private theorem part280 : RangeOK 280 288 := by
  apply checked
  decide +kernel

private theorem part288 : RangeOK 288 296 := by
  apply checked
  decide +kernel

private theorem part296 : RangeOK 296 304 := by
  apply checked
  decide +kernel

private theorem part304 : RangeOK 304 312 := by
  apply checked
  decide +kernel

private theorem part312 : RangeOK 312 320 := by
  apply checked
  decide +kernel

private theorem part320 : RangeOK 320 328 := by
  apply checked
  decide +kernel

private theorem part328 : RangeOK 328 336 := by
  apply checked
  decide +kernel

private theorem part336 : RangeOK 336 344 := by
  apply checked
  decide +kernel

private theorem part344 : RangeOK 344 352 := by
  apply checked
  decide +kernel

private theorem part352 : RangeOK 352 360 := by
  apply checked
  decide +kernel

private theorem part360 : RangeOK 360 368 := by
  apply checked
  decide +kernel

private theorem part368 : RangeOK 368 376 := by
  apply checked
  decide +kernel

private theorem part376 : RangeOK 376 384 := by
  apply checked
  decide +kernel

theorem block1 : RangeOK 192 384 :=
  (join (join (join (join part192 (join part200 part208)) (join part216 (join part224 part232))) (join (join part240 (join part248 part256)) (join part264 (join part272 part280)))) (join (join (join part288 (join part296 part304)) (join part312 (join part320 part328))) (join (join part336 (join part344 part352)) (join part360 (join part368 part376)))))

end Subcubic.Pass101.Mod30030
