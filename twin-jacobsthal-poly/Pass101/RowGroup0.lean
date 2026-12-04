import Pass101.RowData

namespace Subcubic.Pass101
open RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem part0 : GoodRange 0 4 := by
  apply RowData.checked
  decide +kernel

private theorem part4 : GoodRange 4 8 := by
  apply RowData.checked
  decide +kernel

private theorem part8 : GoodRange 8 12 := by
  apply RowData.checked
  decide +kernel

private theorem part12 : GoodRange 12 16 := by
  apply RowData.checked
  decide +kernel

theorem rowGroup0 : GoodRange 0 16 :=
  (RowData.join (RowData.join part0 part4) (RowData.join part8 part12))

end Subcubic.Pass101
