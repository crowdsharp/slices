import Pass68Check

namespace TwinBrunSieve.Certificate68
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem block0 : checks verifiedNodes 0 20 = true := by decide +kernel
private theorem block20 : checks verifiedNodes 20 20 = true := by decide +kernel
private theorem block40 : checks verifiedNodes 40 20 = true := by decide +kernel
private theorem block60 : checks verifiedNodes 60 20 = true := by decide +kernel
private theorem block80 : checks verifiedNodes 80 20 = true := by decide +kernel
private theorem block100 : checks verifiedNodes 100 20 = true := by decide +kernel
private theorem block120 : checks verifiedNodes 120 20 = true := by decide +kernel
private theorem block140 : checks verifiedNodes 140 20 = true := by decide +kernel
private theorem block160 : checks verifiedNodes 160 20 = true := by decide +kernel
private theorem block180 : checks verifiedNodes 180 20 = true := by decide +kernel
private theorem block200 : checks verifiedNodes 200 20 = true := by decide +kernel
private theorem block220 : checks verifiedNodes 220 20 = true := by decide +kernel
private theorem block240 : checks verifiedNodes 240 20 = true := by decide +kernel
private theorem block260 : checks verifiedNodes 260 20 = true := by decide +kernel
private theorem block280 : checks verifiedNodes 280 20 = true := by decide +kernel
private theorem block300 : checks verifiedNodes 300 20 = true := by decide +kernel
private theorem block320 : checks verifiedNodes 320 20 = true := by decide +kernel
private theorem block340 : checks verifiedNodes 340 20 = true := by decide +kernel
private theorem block360 : checks verifiedNodes 360 20 = true := by decide +kernel
private theorem block380 : checks verifiedNodes 380 20 = true := by decide +kernel
private theorem block400 : checks verifiedNodes 400 1 = true := by decide +kernel

theorem allNodes {j : ℕ} (hj : j < 401) : verifiedNodes j = true := by
  by_cases h10 : j < 200
  · by_cases h5 : j < 100
    · by_cases h2 : j < 40
      · by_cases h1 : j < 20
        · exact checks_sound block0 (by omega) (by omega)
        · exact checks_sound block20 (by omega) (by omega)
      · by_cases h3 : j < 60
        · exact checks_sound block40 (by omega) (by omega)
        · by_cases h4 : j < 80
          · exact checks_sound block60 (by omega) (by omega)
          · exact checks_sound block80 (by omega) (by omega)
    · by_cases h7 : j < 140
      · by_cases h6 : j < 120
        · exact checks_sound block100 (by omega) (by omega)
        · exact checks_sound block120 (by omega) (by omega)
      · by_cases h8 : j < 160
        · exact checks_sound block140 (by omega) (by omega)
        · by_cases h9 : j < 180
          · exact checks_sound block160 (by omega) (by omega)
          · exact checks_sound block180 (by omega) (by omega)
  · by_cases h15 : j < 300
    · by_cases h12 : j < 240
      · by_cases h11 : j < 220
        · exact checks_sound block200 (by omega) (by omega)
        · exact checks_sound block220 (by omega) (by omega)
      · by_cases h13 : j < 260
        · exact checks_sound block240 (by omega) (by omega)
        · by_cases h14 : j < 280
          · exact checks_sound block260 (by omega) (by omega)
          · exact checks_sound block280 (by omega) (by omega)
    · by_cases h18 : j < 360
      · by_cases h16 : j < 320
        · exact checks_sound block300 (by omega) (by omega)
        · by_cases h17 : j < 340
          · exact checks_sound block320 (by omega) (by omega)
          · exact checks_sound block340 (by omega) (by omega)
      · by_cases h19 : j < 380
        · exact checks_sound block360 (by omega) (by omega)
        · by_cases h20 : j < 400
          · exact checks_sound block380 (by omega) (by omega)
          · exact checks_sound block400 (by omega) (by omega)

end TwinBrunSieve.Certificate68
