import Pass101.RowData

namespace Subcubic.Pass101
open RowData
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem part48 : GoodRange 48 52 := by
  apply RowData.checked
  decide +kernel

private theorem part52 : GoodRange 52 56 := by
  apply RowData.checked
  decide +kernel

private theorem part56 : GoodRange 56 60 := by
  apply RowData.checked
  decide +kernel

private theorem part60 : GoodRange 60 64 := by
  apply RowData.checked
  decide +kernel

theorem rowGroup3 : GoodRange 48 64 :=
  (RowData.join (RowData.join part48 part52) (RowData.join part56 part60))

end Subcubic.Pass101
