import Pass101.Data

namespace Subcubic.Pass101.Mod30030
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem part384 : RangeOK 384 392 := by
  apply checked
  decide +kernel

private theorem part392 : RangeOK 392 400 := by
  apply checked
  decide +kernel

private theorem part400 : RangeOK 400 408 := by
  apply checked
  decide +kernel

private theorem part408 : RangeOK 408 416 := by
  apply checked
  decide +kernel

private theorem part416 : RangeOK 416 424 := by
  apply checked
  decide +kernel

private theorem part424 : RangeOK 424 432 := by
  apply checked
  decide +kernel

private theorem part432 : RangeOK 432 440 := by
  apply checked
  decide +kernel

private theorem part440 : RangeOK 440 448 := by
  apply checked
  decide +kernel

private theorem part448 : RangeOK 448 456 := by
  apply checked
  decide +kernel

private theorem part456 : RangeOK 456 464 := by
  apply checked
  decide +kernel

private theorem part464 : RangeOK 464 472 := by
  apply checked
  decide +kernel

private theorem part472 : RangeOK 472 480 := by
  apply checked
  decide +kernel

private theorem part480 : RangeOK 480 488 := by
  apply checked
  decide +kernel

private theorem part488 : RangeOK 488 496 := by
  apply checked
  decide +kernel

private theorem part496 : RangeOK 496 504 := by
  apply checked
  decide +kernel

private theorem part504 : RangeOK 504 512 := by
  apply checked
  decide +kernel

private theorem part512 : RangeOK 512 520 := by
  apply checked
  decide +kernel

private theorem part520 : RangeOK 520 528 := by
  apply checked
  decide +kernel

private theorem part528 : RangeOK 528 536 := by
  apply checked
  decide +kernel

private theorem part536 : RangeOK 536 544 := by
  apply checked
  decide +kernel

private theorem part544 : RangeOK 544 552 := by
  apply checked
  decide +kernel

private theorem part552 : RangeOK 552 560 := by
  apply checked
  decide +kernel

private theorem part560 : RangeOK 560 568 := by
  apply checked
  decide +kernel

private theorem part568 : RangeOK 568 576 := by
  apply checked
  decide +kernel

theorem block2 : RangeOK 384 576 :=
  (join (join (join (join part384 (join part392 part400)) (join part408 (join part416 part424))) (join (join part432 (join part440 part448)) (join part456 (join part464 part472)))) (join (join (join part480 (join part488 part496)) (join part504 (join part512 part520))) (join (join part528 (join part536 part544)) (join part552 (join part560 part568)))))

end Subcubic.Pass101.Mod30030
