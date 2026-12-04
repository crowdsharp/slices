import Pass101.RowData

namespace Subcubic.Pass101
open RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem part112 : GoodRange 112 116 := by
  apply RowData.checked
  decide +kernel

private theorem part116 : GoodRange 116 120 := by
  apply RowData.checked
  decide +kernel

private theorem part120 : GoodRange 120 124 := by
  apply RowData.checked
  decide +kernel

private theorem part124 : GoodRange 124 128 := by
  apply RowData.checked
  decide +kernel

theorem rowGroup7 : GoodRange 112 128 :=
  (RowData.join (RowData.join part112 part116) (RowData.join part120 part124))

end Subcubic.Pass101
