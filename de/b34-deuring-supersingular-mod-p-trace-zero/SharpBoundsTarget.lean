import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Hasse–Weil Supersingular Prime Threshold: For p ≥ C, a_p(E) ≡ 0 (mod p) Forces Exact Frobenius Trace a_p(E) = 0 (`min {P_0 >= 2 : forall p >= P_0 and a in Z, |a| <= 2*sqrt(p) and p | a -> a = 0} = C = 5`). -/
def target_pred (C : ℝ) : Prop :=
  (1 < C ∧ ∀ (p : ℕ) (a : ℤ), p.Prime → C ≤ (p : ℝ) → |(a : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) → (p : ℤ) ∣ a → a = 0) ∧ ∃ (p : ℕ) (a : ℤ), p.Prime ∧ (p : ℝ) < C ∧ |(a : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) ∧ (p : ℤ) ∣ a ∧ a ≠ 0

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (301 / 100) := by
  refine ⟨⟨by norm_num, ?_⟩, 3, (3 : ℤ), by norm_num, by norm_num, ?_, dvd_rfl, by norm_num⟩
  · intro p a hp hC ha hd
    have hp₄ : 4 < p := by
      have hp₃ : 3 < (p : ℝ) := by linarith
      have h : 3 < p := by exact_mod_cast hp₃
      by_contra! h'
      have he : p = 4 := by omega
      subst p
      norm_num at hp
    have hp₄r : (4 : ℝ) < p := by exact_mod_cast hp₄
    have hp₀ : 0 ≤ (p : ℝ) := by positivity
    have hs : Real.sqrt (p : ℝ) < (p : ℝ) / 2 := by
      apply (Real.sqrt_lt hp₀ (by positivity)).mpr
      nlinarith [mul_pos (sub_pos.mpr hp₄r) (show 0 < (p : ℝ) by linarith)]
    obtain ⟨b, rfl⟩ := hd
    by_cases hb : b = 0
    · simp [hb]
    have hb' : (1 : ℝ) ≤ |(b : ℝ)| := by
      have hp : 0 < |b| := abs_pos.mpr hb
      have hb₁ : 1 ≤ |b| := by omega
      exact_mod_cast hb₁
    have hp₁ : (p : ℝ) ≤ (p : ℝ) * |(b : ℝ)| := by
      simpa using mul_le_mul_of_nonneg_left hb' hp₀
    push_cast at ha
    rw [abs_mul, abs_of_nonneg hp₀] at ha
    linarith
  · norm_num only [Int.cast_ofNat, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have hs : (3 : ℝ) / 2 ≤ Real.sqrt 3 := by
      apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
      norm_num
    linarith

end SharpBounds

#print axioms SharpBounds.target_bound
