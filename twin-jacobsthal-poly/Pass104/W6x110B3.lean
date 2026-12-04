import Pass104.W6x110Data
namespace Subcubic.Pass104.W6x110
open Pass99 Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false
private theorem rows288 : AllRows checks 288 296 := by
  apply of_fin
  decide +kernel

private theorem rows296 : AllRows checks 296 304 := by
  apply of_fin
  decide +kernel

private theorem rows304 : AllRows checks 304 312 := by
  apply of_fin
  decide +kernel

private theorem rows312 : AllRows checks 312 320 := by
  apply of_fin
  decide +kernel

private theorem rows320 : AllRows checks 320 328 := by
  apply of_fin
  decide +kernel

private theorem rows328 : AllRows checks 328 336 := by
  apply of_fin
  decide +kernel

private theorem rows336 : AllRows checks 336 344 := by
  apply of_fin
  decide +kernel

private theorem rows344 : AllRows checks 344 352 := by
  apply of_fin
  decide +kernel

private theorem rows352 : AllRows checks 352 360 := by
  apply of_fin
  decide +kernel

private theorem rows360 : AllRows checks 360 368 := by
  apply of_fin
  decide +kernel

private theorem rows368 : AllRows checks 368 376 := by
  apply of_fin
  decide +kernel

private theorem rows376 : AllRows checks 376 384 := by
  apply of_fin
  decide +kernel

theorem block288 : AllRows checks 288 384 :=
  (join (join (join rows288 (join rows296 rows304)) (join rows312 (join rows320 rows328))) (join (join rows336 (join rows344 rows352)) (join rows360 (join rows368 rows376))))
end Subcubic.Pass104.W6x110
