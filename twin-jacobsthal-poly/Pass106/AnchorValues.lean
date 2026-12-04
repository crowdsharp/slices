import Pass106.BlockData
namespace Subcubic.Pass106
open Oppermann
private theorem chunk_32 : rounded 32 = 152852149 := joinBlock 0 32 1000000000 152852149 rfl value0
private theorem chunk_64 : rounded 64 = 131587346 := joinBlock 32 32 152852149 131587346 chunk_32 value32
private theorem chunk_96 : rounded 96 = 121570587 := joinBlock 64 32 131587346 121570587 chunk_64 value64
private theorem chunk_128 : rounded 128 = 113866328 := joinBlock 96 32 121570587 113866328 chunk_96 value96
private theorem chunk_160 : rounded 160 = 109185431 := joinBlock 128 32 113866328 109185431 chunk_128 value128
private theorem chunk_192 : rounded 192 = 105498720 := joinBlock 160 32 109185431 105498720 chunk_160 value160
private theorem chunk_224 : rounded 224 = 102938541 := joinBlock 192 32 105498720 102938541 chunk_192 value192
private theorem chunk_256 : rounded 256 = 100353274 := joinBlock 224 32 102938541 100353274 chunk_224 value224
private theorem chunk_288 : rounded 288 = 97792287 := joinBlock 256 32 100353274 97792287 chunk_256 value256
private theorem chunk_320 : rounded 320 = 96214883 := joinBlock 288 32 97792287 96214883 chunk_288 value288
private theorem chunk_352 : rounded 352 = 95090692 := joinBlock 320 32 96214883 95090692 chunk_320 value320
private theorem chunk_384 : rounded 384 = 93553672 := joinBlock 352 32 95090692 93553672 chunk_352 value352
private theorem chunk_416 : rounded 416 = 92619004 := joinBlock 384 32 93553672 92619004 chunk_384 value384
private theorem chunk_448 : rounded 448 = 91336574 := joinBlock 416 32 92619004 91336574 chunk_416 value416
private theorem chunk_480 : rounded 480 = 90158011 := joinBlock 448 32 91336574 90158011 chunk_448 value448
private theorem chunk_512 : rounded 512 = 89255844 := joinBlock 480 32 90158011 89255844 chunk_480 value480
private theorem chunk_544 : rounded 544 = 88749841 := joinBlock 512 32 89255844 88749841 chunk_512 value512
private theorem chunk_576 : rounded 576 = 87962025 := joinBlock 544 32 88749841 87962025 chunk_544 value544
private theorem chunk_608 : rounded 608 = 87077003 := joinBlock 576 32 87962025 87077003 chunk_576 value576
private theorem chunk_640 : rounded 640 = 86516507 := joinBlock 608 32 87077003 86516507 chunk_608 value608
private theorem chunk_672 : rounded 672 = 85721658 := joinBlock 640 32 86516507 85721658 chunk_640 value640
private theorem chunk_704 : rounded 704 = 85097641 := joinBlock 672 32 85721658 85097641 chunk_672 value672
private theorem chunk_736 : rounded 736 = 84627090 := joinBlock 704 32 85097641 84627090 chunk_704 value704
private theorem chunk_768 : rounded 768 = 84064491 := joinBlock 736 32 84627090 84064491 chunk_736 value736
private theorem chunk_800 : rounded 800 = 83634954 := joinBlock 768 32 84064491 83634954 chunk_768 value768
private theorem chunk_832 : rounded 832 = 83024799 := joinBlock 800 32 83634954 83024799 chunk_800 value800
private theorem chunk_864 : rounded 864 = 82539909 := joinBlock 832 32 83024799 82539909 chunk_832 value832
private theorem chunk_896 : rounded 896 = 82166205 := joinBlock 864 32 82539909 82166205 chunk_864 value864
private theorem chunk_928 : rounded 928 = 81896307 := joinBlock 896 32 82166205 81896307 chunk_896 value896
private theorem chunk_960 : rounded 960 = 81462224 := joinBlock 928 32 81896307 81462224 chunk_928 value928
private theorem chunk_992 : rounded 992 = 81046482 := joinBlock 960 32 81462224 81046482 chunk_960 value960
private theorem chunk_1024 : rounded 1024 = 80646735 := joinBlock 992 32 81046482 80646735 chunk_992 value992
private theorem chunk_1056 : rounded 1056 = 80259952 := joinBlock 1024 32 80646735 80259952 chunk_1024 value1024
private theorem chunk_1088 : rounded 1088 = 79960305 := joinBlock 1056 32 80259952 79960305 chunk_1056 value1056
private theorem chunk_1120 : rounded 1120 = 79525773 := joinBlock 1088 32 79960305 79525773 chunk_1088 value1088
private theorem chunk_1152 : rounded 1152 = 79315609 := joinBlock 1120 32 79525773 79315609 chunk_1120 value1120
private theorem chunk_1184 : rounded 1184 = 79044074 := joinBlock 1152 32 79315609 79044074 chunk_1152 value1152
private theorem chunk_1216 : rounded 1216 = 78780575 := joinBlock 1184 32 79044074 78780575 chunk_1184 value1184
private theorem chunk_1248 : rounded 1248 = 78460160 := joinBlock 1216 32 78780575 78460160 chunk_1216 value1216
private theorem chunk_1277 : rounded 1277 = 78335071 := joinBlock 1248 29 78460160 78335071 chunk_1248 value1248
theorem density_1277 : (78335/1000000 : ℝ) ≤ sieveDensity 1277 := by
  have h := rounded_le 1277
  rw [chunk_1277] at h
  have he := density_nat 1277
  push_cast at he
  rw [he]
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem log_1277 : (71522/10000:ℝ) ≤ Real.log 1277 := by
  have h := (Migration419.RationalLog.bounds (1277/1024) (22079/100000) 1 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.le
  push_cast at h
  have h2 := Oppermann.Window2.log_two_bounds.1
  rw [show (1277:ℝ) = 2^10*(1277/1024) by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith

end Subcubic.Pass106
