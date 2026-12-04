import Pass101.Data

namespace Subcubic.Pass101.Mod30030
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem part0 : RangeOK 0 8 := by
  apply checked
  decide +kernel

private theorem part8 : RangeOK 8 16 := by
  apply checked
  decide +kernel

private theorem part16 : RangeOK 16 24 := by
  apply checked
  decide +kernel

private theorem part24 : RangeOK 24 32 := by
  apply checked
  decide +kernel

private theorem part32 : RangeOK 32 40 := by
  apply checked
  decide +kernel

private theorem part40 : RangeOK 40 48 := by
  apply checked
  decide +kernel

private theorem part48 : RangeOK 48 56 := by
  apply checked
  decide +kernel

private theorem part56 : RangeOK 56 64 := by
  apply checked
  decide +kernel

private theorem part64 : RangeOK 64 72 := by
  apply checked
  decide +kernel

private theorem part72 : RangeOK 72 80 := by
  apply checked
  decide +kernel

private theorem part80 : RangeOK 80 88 := by
  apply checked
  decide +kernel

private theorem part88 : RangeOK 88 96 := by
  apply checked
  decide +kernel

private theorem part96 : RangeOK 96 104 := by
  apply checked
  decide +kernel

private theorem part104 : RangeOK 104 112 := by
  apply checked
  decide +kernel

private theorem part112 : RangeOK 112 120 := by
  apply checked
  decide +kernel

private theorem part120 : RangeOK 120 128 := by
  apply checked
  decide +kernel

private theorem part128 : RangeOK 128 136 := by
  apply checked
  decide +kernel

private theorem part136 : RangeOK 136 144 := by
  apply checked
  decide +kernel

private theorem part144 : RangeOK 144 152 := by
  apply checked
  decide +kernel

private theorem part152 : RangeOK 152 160 := by
  apply checked
  decide +kernel

private theorem part160 : RangeOK 160 168 := by
  apply checked
  decide +kernel

private theorem part168 : RangeOK 168 176 := by
  apply checked
  decide +kernel

private theorem part176 : RangeOK 176 184 := by
  apply checked
  decide +kernel

private theorem part184 : RangeOK 184 192 := by
  apply checked
  decide +kernel

theorem block0 : RangeOK 0 192 :=
  (join (join (join (join part0 (join part8 part16)) (join part24 (join part32 part40))) (join (join part48 (join part56 part64)) (join part72 (join part80 part88)))) (join (join (join part96 (join part104 part112)) (join part120 (join part128 part136))) (join (join part144 (join part152 part160)) (join part168 (join part176 part184)))))

end Subcubic.Pass101.Mod30030
