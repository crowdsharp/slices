import Pass101.RowData

namespace Subcubic.Pass101
open RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem part32 : GoodRange 32 36 := by
  apply RowData.checked
  decide +kernel

private theorem part36 : GoodRange 36 40 := by
  apply RowData.checked
  decide +kernel

private theorem part40 : GoodRange 40 44 := by
  apply RowData.checked
  decide +kernel

private theorem part44 : GoodRange 44 48 := by
  apply RowData.checked
  decide +kernel

theorem rowGroup2 : GoodRange 32 48 :=
  (RowData.join (RowData.join part32 part36) (RowData.join part40 part44))

end Subcubic.Pass101
