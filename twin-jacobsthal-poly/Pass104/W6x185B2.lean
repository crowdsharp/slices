import Pass104.W6x185Data
namespace Subcubic.Pass104.W6x185
open Pass99 Numeric
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false
private theorem rows192 : AllRows checks 192 200 := by
  apply of_fin
  decide +kernel

private theorem rows200 : AllRows checks 200 208 := by
  apply of_fin
  decide +kernel

private theorem rows208 : AllRows checks 208 216 := by
  apply of_fin
  decide +kernel

private theorem rows216 : AllRows checks 216 224 := by
  apply of_fin
  decide +kernel

private theorem rows224 : AllRows checks 224 232 := by
  apply of_fin
  decide +kernel

private theorem rows232 : AllRows checks 232 240 := by
  apply of_fin
  decide +kernel

private theorem rows240 : AllRows checks 240 248 := by
  apply of_fin
  decide +kernel

private theorem rows248 : AllRows checks 248 256 := by
  apply of_fin
  decide +kernel

private theorem rows256 : AllRows checks 256 264 := by
  apply of_fin
  decide +kernel

private theorem rows264 : AllRows checks 264 272 := by
  apply of_fin
  decide +kernel

private theorem rows272 : AllRows checks 272 280 := by
  apply of_fin
  decide +kernel

private theorem rows280 : AllRows checks 280 288 := by
  apply of_fin
  decide +kernel

theorem block192 : AllRows checks 192 288 :=
  (join (join (join rows192 (join rows200 rows208)) (join rows216 (join rows224 rows232))) (join (join rows240 (join rows248 rows256)) (join rows264 (join rows272 rows280))))
end Subcubic.Pass104.W6x185
