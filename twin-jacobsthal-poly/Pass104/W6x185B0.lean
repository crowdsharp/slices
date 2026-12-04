import Pass104.W6x185Data
namespace Subcubic.Pass104.W6x185
open Pass99 Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false
private theorem rows0 : AllRows checks 0 8 := by
  apply of_fin
  decide +kernel

private theorem rows8 : AllRows checks 8 16 := by
  apply of_fin
  decide +kernel

private theorem rows16 : AllRows checks 16 24 := by
  apply of_fin
  decide +kernel

private theorem rows24 : AllRows checks 24 32 := by
  apply of_fin
  decide +kernel

private theorem rows32 : AllRows checks 32 40 := by
  apply of_fin
  decide +kernel

private theorem rows40 : AllRows checks 40 48 := by
  apply of_fin
  decide +kernel

private theorem rows48 : AllRows checks 48 56 := by
  apply of_fin
  decide +kernel

private theorem rows56 : AllRows checks 56 64 := by
  apply of_fin
  decide +kernel

private theorem rows64 : AllRows checks 64 72 := by
  apply of_fin
  decide +kernel

private theorem rows72 : AllRows checks 72 80 := by
  apply of_fin
  decide +kernel

private theorem rows80 : AllRows checks 80 88 := by
  apply of_fin
  decide +kernel

private theorem rows88 : AllRows checks 88 96 := by
  apply of_fin
  decide +kernel

theorem block0 : AllRows checks 0 96 :=
  (join (join (join rows0 (join rows8 rows16)) (join rows24 (join rows32 rows40))) (join (join rows48 (join rows56 rows64)) (join rows72 (join rows80 rows88))))
end Subcubic.Pass104.W6x185
