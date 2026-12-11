import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Bhāskara II Negative-Pell Regulator Floor: x² + 1 = 61y² (x, y ≥ 1) ⇒ log(x) ≥ C (`forall x, y >= 1, x^2 + 1 = 61 * y^2 -> log(x) >= C  (log 29718 = 10.299508...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ^ 2 + 1 = 61 * y ^ 2 → C ≤ Real.log (x : ℝ)

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 1600000 in
private theorem checkedBlock1 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock129 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (129 + i.val))^2 - 1))^2 ≠ (61 * (1 * (129 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock257 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (257 + i.val))^2 - 1))^2 ≠ (61 * (1 * (257 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock385 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (385 + i.val))^2 - 1))^2 ≠ (61 * (1 * (385 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock513 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (513 + i.val))^2 - 1))^2 ≠ (61 * (1 * (513 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock641 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (641 + i.val))^2 - 1))^2 ≠ (61 * (1 * (641 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock769 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (769 + i.val))^2 - 1))^2 ≠ (61 * (1 * (769 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock897 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (897 + i.val))^2 - 1))^2 ≠ (61 * (1 * (897 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1025 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1025 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1025 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1153 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1153 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1153 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1281 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1281 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1281 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1409 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1409 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1409 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1537 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1537 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1537 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1665 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1665 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1665 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1793 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1793 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1793 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock1921 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (1921 + i.val))^2 - 1))^2 ≠ (61 * (1 * (1921 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2049 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (2049 + i.val))^2 - 1))^2 ≠ (61 * (1 * (2049 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2177 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (2177 + i.val))^2 - 1))^2 ≠ (61 * (1 * (2177 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2305 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (2305 + i.val))^2 - 1))^2 ≠ (61 * (1 * (2305 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2433 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (2433 + i.val))^2 - 1))^2 ≠ (61 * (1 * (2433 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2561 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (2561 + i.val))^2 - 1))^2 ≠ (61 * (1 * (2561 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2689 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (2689 + i.val))^2 - 1))^2 ≠ (61 * (1 * (2689 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2817 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (2817 + i.val))^2 - 1))^2 ≠ (61 * (1 * (2817 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock2945 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (2945 + i.val))^2 - 1))^2 ≠ (61 * (1 * (2945 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3073 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (3073 + i.val))^2 - 1))^2 ≠ (61 * (1 * (3073 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3201 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (3201 + i.val))^2 - 1))^2 ≠ (61 * (1 * (3201 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3329 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (3329 + i.val))^2 - 1))^2 ≠ (61 * (1 * (3329 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3457 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (3457 + i.val))^2 - 1))^2 ≠ (61 * (1 * (3457 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3585 : ∀ i : Fin 128,
    (Nat.sqrt (61 * (1 * (3585 + i.val))^2 - 1))^2 ≠ (61 * (1 * (3585 + i.val))^2 - 1) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem checkedBlock3713 : ∀ i : Fin 92,
    (Nat.sqrt (61 * (1 * (3713 + i.val))^2 - 1))^2 ≠ (61 * (1 * (3713 + i.val))^2 - 1) := by
  decide +kernel

private theorem checkChunk1 (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 1280) :
    (Nat.sqrt (61 * (1 * (k))^2 - 1))^2 ≠ (61 * (1 * (k))^2 - 1) := by
  by_cases hk : k ≤ 128
  · skip
    have he : 1 + (k - 1) = k := by omega
    have hh := checkedBlock1 ⟨k-1, by omega⟩
    change (Nat.sqrt (61 * (1 * (1 + (k-1)))^2 - 1))^2 ≠ (61 * (1 * (1 + (k-1)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 256
  · skip
    have he : 129 + (k - 129) = k := by omega
    have hh := checkedBlock129 ⟨k-129, by omega⟩
    change (Nat.sqrt (61 * (1 * (129 + (k-129)))^2 - 1))^2 ≠ (61 * (1 * (129 + (k-129)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 384
  · skip
    have he : 257 + (k - 257) = k := by omega
    have hh := checkedBlock257 ⟨k-257, by omega⟩
    change (Nat.sqrt (61 * (1 * (257 + (k-257)))^2 - 1))^2 ≠ (61 * (1 * (257 + (k-257)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 512
  · skip
    have he : 385 + (k - 385) = k := by omega
    have hh := checkedBlock385 ⟨k-385, by omega⟩
    change (Nat.sqrt (61 * (1 * (385 + (k-385)))^2 - 1))^2 ≠ (61 * (1 * (385 + (k-385)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 640
  · skip
    have he : 513 + (k - 513) = k := by omega
    have hh := checkedBlock513 ⟨k-513, by omega⟩
    change (Nat.sqrt (61 * (1 * (513 + (k-513)))^2 - 1))^2 ≠ (61 * (1 * (513 + (k-513)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 768
  · skip
    have he : 641 + (k - 641) = k := by omega
    have hh := checkedBlock641 ⟨k-641, by omega⟩
    change (Nat.sqrt (61 * (1 * (641 + (k-641)))^2 - 1))^2 ≠ (61 * (1 * (641 + (k-641)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 896
  · skip
    have he : 769 + (k - 769) = k := by omega
    have hh := checkedBlock769 ⟨k-769, by omega⟩
    change (Nat.sqrt (61 * (1 * (769 + (k-769)))^2 - 1))^2 ≠ (61 * (1 * (769 + (k-769)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1024
  · skip
    have he : 897 + (k - 897) = k := by omega
    have hh := checkedBlock897 ⟨k-897, by omega⟩
    change (Nat.sqrt (61 * (1 * (897 + (k-897)))^2 - 1))^2 ≠ (61 * (1 * (897 + (k-897)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1152
  · skip
    have he : 1025 + (k - 1025) = k := by omega
    have hh := checkedBlock1025 ⟨k-1025, by omega⟩
    change (Nat.sqrt (61 * (1 * (1025 + (k-1025)))^2 - 1))^2 ≠ (61 * (1 * (1025 + (k-1025)))^2 - 1) at hh
    simpa only [he] using hh
  have he : 1153 + (k - 1153) = k := by omega
  have hh := checkedBlock1153 ⟨k-1153, by omega⟩
  change (Nat.sqrt (61 * (1 * (1153 + (k-1153)))^2 - 1))^2 ≠ (61 * (1 * (1153 + (k-1153)))^2 - 1) at hh
  simpa only [he] using hh

private theorem checkChunk1281 (k : ℕ) (hl : 1281 ≤ k) (hu : k ≤ 2560) :
    (Nat.sqrt (61 * (1 * (k))^2 - 1))^2 ≠ (61 * (1 * (k))^2 - 1) := by
  by_cases hk : k ≤ 1408
  · skip
    have he : 1281 + (k - 1281) = k := by omega
    have hh := checkedBlock1281 ⟨k-1281, by omega⟩
    change (Nat.sqrt (61 * (1 * (1281 + (k-1281)))^2 - 1))^2 ≠ (61 * (1 * (1281 + (k-1281)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1536
  · skip
    have he : 1409 + (k - 1409) = k := by omega
    have hh := checkedBlock1409 ⟨k-1409, by omega⟩
    change (Nat.sqrt (61 * (1 * (1409 + (k-1409)))^2 - 1))^2 ≠ (61 * (1 * (1409 + (k-1409)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1664
  · skip
    have he : 1537 + (k - 1537) = k := by omega
    have hh := checkedBlock1537 ⟨k-1537, by omega⟩
    change (Nat.sqrt (61 * (1 * (1537 + (k-1537)))^2 - 1))^2 ≠ (61 * (1 * (1537 + (k-1537)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1792
  · skip
    have he : 1665 + (k - 1665) = k := by omega
    have hh := checkedBlock1665 ⟨k-1665, by omega⟩
    change (Nat.sqrt (61 * (1 * (1665 + (k-1665)))^2 - 1))^2 ≠ (61 * (1 * (1665 + (k-1665)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 1920
  · skip
    have he : 1793 + (k - 1793) = k := by omega
    have hh := checkedBlock1793 ⟨k-1793, by omega⟩
    change (Nat.sqrt (61 * (1 * (1793 + (k-1793)))^2 - 1))^2 ≠ (61 * (1 * (1793 + (k-1793)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2048
  · skip
    have he : 1921 + (k - 1921) = k := by omega
    have hh := checkedBlock1921 ⟨k-1921, by omega⟩
    change (Nat.sqrt (61 * (1 * (1921 + (k-1921)))^2 - 1))^2 ≠ (61 * (1 * (1921 + (k-1921)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2176
  · skip
    have he : 2049 + (k - 2049) = k := by omega
    have hh := checkedBlock2049 ⟨k-2049, by omega⟩
    change (Nat.sqrt (61 * (1 * (2049 + (k-2049)))^2 - 1))^2 ≠ (61 * (1 * (2049 + (k-2049)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2304
  · skip
    have he : 2177 + (k - 2177) = k := by omega
    have hh := checkedBlock2177 ⟨k-2177, by omega⟩
    change (Nat.sqrt (61 * (1 * (2177 + (k-2177)))^2 - 1))^2 ≠ (61 * (1 * (2177 + (k-2177)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2432
  · skip
    have he : 2305 + (k - 2305) = k := by omega
    have hh := checkedBlock2305 ⟨k-2305, by omega⟩
    change (Nat.sqrt (61 * (1 * (2305 + (k-2305)))^2 - 1))^2 ≠ (61 * (1 * (2305 + (k-2305)))^2 - 1) at hh
    simpa only [he] using hh
  have he : 2433 + (k - 2433) = k := by omega
  have hh := checkedBlock2433 ⟨k-2433, by omega⟩
  change (Nat.sqrt (61 * (1 * (2433 + (k-2433)))^2 - 1))^2 ≠ (61 * (1 * (2433 + (k-2433)))^2 - 1) at hh
  simpa only [he] using hh

private theorem checkChunk2561 (k : ℕ) (hl : 2561 ≤ k) (hu : k ≤ 3804) :
    (Nat.sqrt (61 * (1 * (k))^2 - 1))^2 ≠ (61 * (1 * (k))^2 - 1) := by
  by_cases hk : k ≤ 2688
  · skip
    have he : 2561 + (k - 2561) = k := by omega
    have hh := checkedBlock2561 ⟨k-2561, by omega⟩
    change (Nat.sqrt (61 * (1 * (2561 + (k-2561)))^2 - 1))^2 ≠ (61 * (1 * (2561 + (k-2561)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2816
  · skip
    have he : 2689 + (k - 2689) = k := by omega
    have hh := checkedBlock2689 ⟨k-2689, by omega⟩
    change (Nat.sqrt (61 * (1 * (2689 + (k-2689)))^2 - 1))^2 ≠ (61 * (1 * (2689 + (k-2689)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 2944
  · skip
    have he : 2817 + (k - 2817) = k := by omega
    have hh := checkedBlock2817 ⟨k-2817, by omega⟩
    change (Nat.sqrt (61 * (1 * (2817 + (k-2817)))^2 - 1))^2 ≠ (61 * (1 * (2817 + (k-2817)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3072
  · skip
    have he : 2945 + (k - 2945) = k := by omega
    have hh := checkedBlock2945 ⟨k-2945, by omega⟩
    change (Nat.sqrt (61 * (1 * (2945 + (k-2945)))^2 - 1))^2 ≠ (61 * (1 * (2945 + (k-2945)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3200
  · skip
    have he : 3073 + (k - 3073) = k := by omega
    have hh := checkedBlock3073 ⟨k-3073, by omega⟩
    change (Nat.sqrt (61 * (1 * (3073 + (k-3073)))^2 - 1))^2 ≠ (61 * (1 * (3073 + (k-3073)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3328
  · skip
    have he : 3201 + (k - 3201) = k := by omega
    have hh := checkedBlock3201 ⟨k-3201, by omega⟩
    change (Nat.sqrt (61 * (1 * (3201 + (k-3201)))^2 - 1))^2 ≠ (61 * (1 * (3201 + (k-3201)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3456
  · skip
    have he : 3329 + (k - 3329) = k := by omega
    have hh := checkedBlock3329 ⟨k-3329, by omega⟩
    change (Nat.sqrt (61 * (1 * (3329 + (k-3329)))^2 - 1))^2 ≠ (61 * (1 * (3329 + (k-3329)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3584
  · skip
    have he : 3457 + (k - 3457) = k := by omega
    have hh := checkedBlock3457 ⟨k-3457, by omega⟩
    change (Nat.sqrt (61 * (1 * (3457 + (k-3457)))^2 - 1))^2 ≠ (61 * (1 * (3457 + (k-3457)))^2 - 1) at hh
    simpa only [he] using hh
  by_cases hk : k ≤ 3712
  · skip
    have he : 3585 + (k - 3585) = k := by omega
    have hh := checkedBlock3585 ⟨k-3585, by omega⟩
    change (Nat.sqrt (61 * (1 * (3585 + (k-3585)))^2 - 1))^2 ≠ (61 * (1 * (3585 + (k-3585)))^2 - 1) at hh
    simpa only [he] using hh
  have he : 3713 + (k - 3713) = k := by omega
  have hh := checkedBlock3713 ⟨k-3713, by omega⟩
  change (Nat.sqrt (61 * (1 * (3713 + (k-3713)))^2 - 1))^2 ≠ (61 * (1 * (3713 + (k-3713)))^2 - 1) at hh
  simpa only [he] using hh

private theorem checkedAll (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 3804) :
    (Nat.sqrt (61 * (1 * (k))^2 - 1))^2 ≠ (61 * (1 * (k))^2 - 1) := by
  by_cases h : k ≤ 1280
  · exact checkChunk1 k (by omega) h
  by_cases h : k ≤ 2560
  · exact checkChunk1281 k (by omega) h
  exact checkChunk2561 k (by omega) hu

private theorem logFloor : (2574877/250000 : ℝ) ≤ Real.log 29718 := by
  have h := Real.sum_range_le_log_div (x := (6667/23051 : ℝ)) (by norm_num) (by norm_num) 8
  have hp : (∑ i ∈ Finset.range 8, (6667/23051 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) = (528090943360042052260634043693078118108467316309516514151661602333376/1773761042380410408634623352311904158311867744635937138911075125970185 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range 8, (6667/23051 : ℝ)^(2*i+1)/(2*(i : ℝ)+1)) ≤ _ at h
  rw [hp, show (1+(6667/23051:ℝ))/(1-(6667/23051:ℝ)) = (29718/16384:ℝ) by norm_num] at h
  have he : Real.log 29718 = 14 * Real.log 2 + Real.log (29718/16384) := by
    rw [show (29718 : ℝ) = 2^14*(29718/16384) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he]
  linarith only [h, Real.log_two_gt_d9]

theorem target_bound : target_pred (2574877/250000 : ℝ) := by
  intro x y h
  obtain ⟨hx,hy,he⟩ := h
  have hymin : 3805 ≤ y := by
    by_contra! hn
    have hb := checkedAll y hy (by omega)
    have hh : 61*(1*y)^2-1 = x^2 := by simp only [one_mul]; omega
    rw [hh, Nat.sqrt_eq'] at hb
    exact hb rfl
  have hxy := Nat.pow_le_pow_left hymin 2
  have hxmin : 29718 ≤ x := by
    by_contra! hn
    have hxl : x ≤ 29717 := by omega
    have hsq := Nat.pow_le_pow_left hxl 2
    norm_num at hsq hxy
    omega
  exact logFloor.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hxmin))
end SharpBounds

#print axioms SharpBounds.target_bound
