import Pass101.RowData

namespace Subcubic.Pass101
open RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem part16 : GoodRange 16 20 := by
  apply RowData.checked
  decide +kernel

private theorem part20 : GoodRange 20 24 := by
  apply RowData.checked
  decide +kernel

private theorem part24 : GoodRange 24 28 := by
  apply RowData.checked
  decide +kernel

private theorem part28 : GoodRange 28 32 := by
  apply RowData.checked
  decide +kernel

theorem rowGroup1 : GoodRange 16 32 :=
  (RowData.join (RowData.join part16 part20) (RowData.join part24 part28))

end Subcubic.Pass101
