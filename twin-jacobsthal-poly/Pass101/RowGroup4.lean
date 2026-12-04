import Pass101.RowData

namespace Subcubic.Pass101
open RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem part64 : GoodRange 64 68 := by
  apply RowData.checked
  decide +kernel

private theorem part68 : GoodRange 68 72 := by
  apply RowData.checked
  decide +kernel

private theorem part72 : GoodRange 72 76 := by
  apply RowData.checked
  decide +kernel

private theorem part76 : GoodRange 76 80 := by
  apply RowData.checked
  decide +kernel

theorem rowGroup4 : GoodRange 64 80 :=
  (RowData.join (RowData.join part64 part68) (RowData.join part72 part76))

end Subcubic.Pass101
