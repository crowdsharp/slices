import Pass104.W7x260Data
namespace Subcubic.Pass104.W7x260
open Pass99 Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false
private theorem rows96 : AllRows checks 96 104 := by
  apply of_fin
  decide +kernel

private theorem rows104 : AllRows checks 104 112 := by
  apply of_fin
  decide +kernel

private theorem rows112 : AllRows checks 112 120 := by
  apply of_fin
  decide +kernel

private theorem rows120 : AllRows checks 120 128 := by
  apply of_fin
  decide +kernel

private theorem rows128 : AllRows checks 128 136 := by
  apply of_fin
  decide +kernel

private theorem rows136 : AllRows checks 136 144 := by
  apply of_fin
  decide +kernel

private theorem rows144 : AllRows checks 144 152 := by
  apply of_fin
  decide +kernel

private theorem rows152 : AllRows checks 152 160 := by
  apply of_fin
  decide +kernel

private theorem rows160 : AllRows checks 160 168 := by
  apply of_fin
  decide +kernel

private theorem rows168 : AllRows checks 168 176 := by
  apply of_fin
  decide +kernel

private theorem rows176 : AllRows checks 176 184 := by
  apply of_fin
  decide +kernel

private theorem rows184 : AllRows checks 184 192 := by
  apply of_fin
  decide +kernel

theorem block96 : AllRows checks 96 192 :=
  (join (join (join rows96 (join rows104 rows112)) (join rows120 (join rows128 rows136))) (join (join rows144 (join rows152 rows160)) (join rows168 (join rows176 rows184))))
end Subcubic.Pass104.W7x260
