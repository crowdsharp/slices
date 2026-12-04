import Pass101.RowData

namespace Subcubic.Pass101
open RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem part80 : GoodRange 80 84 := by
  apply RowData.checked
  decide +kernel

private theorem part84 : GoodRange 84 88 := by
  apply RowData.checked
  decide +kernel

private theorem part88 : GoodRange 88 92 := by
  apply RowData.checked
  decide +kernel

private theorem part92 : GoodRange 92 96 := by
  apply RowData.checked
  decide +kernel

theorem rowGroup5 : GoodRange 80 96 :=
  (RowData.join (RowData.join part80 part84) (RowData.join part88 part92))

end Subcubic.Pass101
