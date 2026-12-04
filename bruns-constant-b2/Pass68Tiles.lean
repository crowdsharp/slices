import Pass68Check

namespace TwinBrunSieve.Certificate68
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem block0 : checks verifiedTile 0 64 = true := by decide +kernel
private theorem block64 : checks verifiedTile 64 64 = true := by decide +kernel
private theorem block128 : checks verifiedTile 128 64 = true := by decide +kernel
private theorem block192 : checks verifiedTile 192 64 = true := by decide +kernel
private theorem block256 : checks verifiedTile 256 64 = true := by decide +kernel
private theorem block320 : checks verifiedTile 320 64 = true := by decide +kernel
private theorem block384 : checks verifiedTile 384 64 = true := by decide +kernel
private theorem block448 : checks verifiedTile 448 64 = true := by decide +kernel
private theorem block512 : checks verifiedTile 512 64 = true := by decide +kernel
private theorem block576 : checks verifiedTile 576 64 = true := by decide +kernel
private theorem block640 : checks verifiedTile 640 64 = true := by decide +kernel
private theorem block704 : checks verifiedTile 704 64 = true := by decide +kernel
private theorem block768 : checks verifiedTile 768 64 = true := by decide +kernel
private theorem block832 : checks verifiedTile 832 64 = true := by decide +kernel
private theorem block896 : checks verifiedTile 896 64 = true := by decide +kernel
private theorem block960 : checks verifiedTile 960 64 = true := by decide +kernel
private theorem block1024 : checks verifiedTile 1024 64 = true := by decide +kernel
private theorem block1088 : checks verifiedTile 1088 64 = true := by decide +kernel
private theorem block1152 : checks verifiedTile 1152 64 = true := by decide +kernel
private theorem block1216 : checks verifiedTile 1216 64 = true := by decide +kernel
private theorem block1280 : checks verifiedTile 1280 64 = true := by decide +kernel
private theorem block1344 : checks verifiedTile 1344 64 = true := by decide +kernel
private theorem block1408 : checks verifiedTile 1408 23 = true := by decide +kernel

theorem allTiles {j : ℕ} (hj : j < 1431) : verifiedTile j = true := by
  by_cases h11 : j < 704
  · by_cases h5 : j < 320
    · by_cases h2 : j < 128
      · by_cases h1 : j < 64
        · exact checks_sound block0 (by omega) (by omega)
        · exact checks_sound block64 (by omega) (by omega)
      · by_cases h3 : j < 192
        · exact checks_sound block128 (by omega) (by omega)
        · by_cases h4 : j < 256
          · exact checks_sound block192 (by omega) (by omega)
          · exact checks_sound block256 (by omega) (by omega)
    · by_cases h8 : j < 512
      · by_cases h6 : j < 384
        · exact checks_sound block320 (by omega) (by omega)
        · by_cases h7 : j < 448
          · exact checks_sound block384 (by omega) (by omega)
          · exact checks_sound block448 (by omega) (by omega)
      · by_cases h9 : j < 576
        · exact checks_sound block512 (by omega) (by omega)
        · by_cases h10 : j < 640
          · exact checks_sound block576 (by omega) (by omega)
          · exact checks_sound block640 (by omega) (by omega)
  · by_cases h17 : j < 1088
    · by_cases h14 : j < 896
      · by_cases h12 : j < 768
        · exact checks_sound block704 (by omega) (by omega)
        · by_cases h13 : j < 832
          · exact checks_sound block768 (by omega) (by omega)
          · exact checks_sound block832 (by omega) (by omega)
      · by_cases h15 : j < 960
        · exact checks_sound block896 (by omega) (by omega)
        · by_cases h16 : j < 1024
          · exact checks_sound block960 (by omega) (by omega)
          · exact checks_sound block1024 (by omega) (by omega)
    · by_cases h20 : j < 1280
      · by_cases h18 : j < 1152
        · exact checks_sound block1088 (by omega) (by omega)
        · by_cases h19 : j < 1216
          · exact checks_sound block1152 (by omega) (by omega)
          · exact checks_sound block1216 (by omega) (by omega)
      · by_cases h21 : j < 1344
        · exact checks_sound block1280 (by omega) (by omega)
        · by_cases h22 : j < 1408
          · exact checks_sound block1344 (by omega) (by omega)
          · exact checks_sound block1408 (by omega) (by omega)

end TwinBrunSieve.Certificate68
