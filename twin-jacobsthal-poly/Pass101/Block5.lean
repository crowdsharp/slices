import Pass101.Data

namespace Subcubic.Pass101.Mod30030
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem part960 : RangeOK 960 968 := by
  apply checked
  decide +kernel

private theorem part968 : RangeOK 968 976 := by
  apply checked
  decide +kernel

private theorem part976 : RangeOK 976 984 := by
  apply checked
  decide +kernel

private theorem part984 : RangeOK 984 992 := by
  apply checked
  decide +kernel

private theorem part992 : RangeOK 992 1000 := by
  apply checked
  decide +kernel

private theorem part1000 : RangeOK 1000 1001 := by
  apply checked
  decide +kernel

theorem block5 : RangeOK 960 1001 :=
  (join (join part960 (join part968 part976)) (join part984 (join part992 part1000)))

end Subcubic.Pass101.Mod30030
