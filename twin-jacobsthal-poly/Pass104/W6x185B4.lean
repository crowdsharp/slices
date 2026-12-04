import Pass104.W6x185Data
namespace Subcubic.Pass104.W6x185
open Pass99 Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false
private theorem rows384 : AllRows checks 384 392 := by
  apply of_fin
  decide +kernel

private theorem rows392 : AllRows checks 392 400 := by
  apply of_fin
  decide +kernel

private theorem rows400 : AllRows checks 400 408 := by
  apply of_fin
  decide +kernel

private theorem rows408 : AllRows checks 408 416 := by
  apply of_fin
  decide +kernel

private theorem rows416 : AllRows checks 416 424 := by
  apply of_fin
  decide +kernel

private theorem rows424 : AllRows checks 424 432 := by
  apply of_fin
  decide +kernel

private theorem rows432 : AllRows checks 432 440 := by
  apply of_fin
  decide +kernel

private theorem rows440 : AllRows checks 440 448 := by
  apply of_fin
  decide +kernel

private theorem rows448 : AllRows checks 448 456 := by
  apply of_fin
  decide +kernel

private theorem rows456 : AllRows checks 456 464 := by
  apply of_fin
  decide +kernel

private theorem rows464 : AllRows checks 464 472 := by
  apply of_fin
  decide +kernel

private theorem rows472 : AllRows checks 472 480 := by
  apply of_fin
  decide +kernel

theorem block384 : AllRows checks 384 480 :=
  (join (join (join rows384 (join rows392 rows400)) (join rows408 (join rows416 rows424))) (join (join rows432 (join rows440 rows448)) (join rows456 (join rows464 rows472))))
end Subcubic.Pass104.W6x185
