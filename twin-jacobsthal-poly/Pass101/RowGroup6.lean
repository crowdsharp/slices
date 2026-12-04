import Pass101.RowData

namespace Subcubic.Pass101
open RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem part96 : GoodRange 96 100 := by
  apply RowData.checked
  decide +kernel

private theorem part100 : GoodRange 100 104 := by
  apply RowData.checked
  decide +kernel

private theorem part104 : GoodRange 104 108 := by
  apply RowData.checked
  decide +kernel

private theorem part108 : GoodRange 108 112 := by
  apply RowData.checked
  decide +kernel

theorem rowGroup6 : GoodRange 96 112 :=
  (RowData.join (RowData.join part96 part100) (RowData.join part104 part108))

end Subcubic.Pass101
