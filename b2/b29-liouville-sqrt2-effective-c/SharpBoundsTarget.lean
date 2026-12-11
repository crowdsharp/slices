/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b29-liouville-sqrt2-effective-c/ (exclude .lake/) -/

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Explicit all-`q` rational approximation lower bound `|√2 - p/q| ≥ c / q²` (`c = 1/3` elementary). -/
def target_pred (c : ℝ) : Prop :=
  0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
    c / ((q : ℝ) ^ 2) ≤ |Real.sqrt 2 - (p : ℝ) / (q : ℝ)|

theorem target_bound : target_pred (3431457 / 10000000) := by
  refine ⟨by norm_num, ?_⟩
  intro p q hq
  let r : ℝ := (p : ℝ) / (q : ℝ)
  let c : ℝ := 3431457 / 10000000
  change c / ((q : ℝ) ^ 2) ≤ |Real.sqrt 2 - r|
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith only [hq1]
  have hc : 0 ≤ c := by norm_num [c]
  have hs0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hlo : (1414213562 / 1000000000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : Real.sqrt 2 ≤ (1414213563 / 1000000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hqSq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq1, sq_nonneg ((q : ℝ) - 1)]
  have hcoarse : c / (q : ℝ) ^ 2 ≤ c := div_le_self hc hqSq
  by_cases hlow : r ≤ 1
  · apply hcoarse.trans
    exact le_trans (by dsimp [c]; linarith only [hlo, hlow]) (le_abs_self _)
  by_cases hhigh : (3 / 2 : ℝ) ≤ r
  · by_cases hone : q = 1
    · have hr : r = (p : ℝ) := by simp [r, hone]
      have hp : (2 : ℤ) ≤ p := by
        have h : (3 : ℝ) ≤ ((2 * p : ℤ) : ℝ) := by push_cast; linarith only [hhigh, hr]
        have h' : (3 : ℤ) ≤ 2 * p := by exact_mod_cast h
        omega
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
      apply hcoarse.trans
      exact le_trans (by dsimp [c]; linarith only [hhi, hp', hr]) (neg_le_abs _)
    · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
      have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2, sq_nonneg ((q : ℝ) - 2)]
      have hdiv := div_le_div_of_nonneg_left hc (by norm_num : (0 : ℝ) < 4) hq4
      exact hdiv.trans (le_trans (by dsimp [c]; linarith only [hhi, hhigh]) (neg_le_abs _))
  have hr0 : 0 ≤ r := by linarith only [not_le.mp hlow]
  have hsum : 0 < Real.sqrt 2 + r := by linarith only [hlo, hr0]
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm : ((p ^ 2 - 2 * (q : ℤ) ^ 2 : ℤ) : ℝ) =
      (r ^ 2 - 2) * (q : ℝ) ^ 2 := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, r]
    field_simp [hqpos.ne'] <;> ring
  have hne : p ^ 2 - 2 * (q : ℤ) ^ 2 ≠ 0 := by
    intro hz
    have hz' : ((p ^ 2 - 2 * (q : ℤ) ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast hz
    rw [hnorm] at hz'
    have hr2 : r ^ 2 = 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right (pow_ne_zero 2 hqpos.ne'))
    have he : Real.sqrt 2 = r := (sq_eq_sq₀ hs0 hr0).mp (hs.trans hr2.symm)
    exact irrational_sqrt_two.ne_rational p (q : ℤ) (by simpa only [r, Int.cast_natCast] using he)
  have hnorm1 : (1 : ℝ) ≤ |((p ^ 2 - 2 * (q : ℤ) ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hne)
  rw [hnorm, ← hs, show r ^ 2 - Real.sqrt 2 ^ 2 =
    (r - Real.sqrt 2) * (Real.sqrt 2 + r) by ring,
    abs_mul, abs_mul, abs_of_nonneg hsum.le, abs_of_nonneg (show 0 ≤ (q : ℝ) ^ 2 from sq_nonneg _), abs_sub_comm r] at hnorm1
  have hcoeff : c * (Real.sqrt 2 + r) ≤ 1 := by
    dsimp [c]
    linarith only [hhi, not_le.mp hhigh]
  apply (div_le_iff₀ (pow_pos hqpos 2)).2
  apply le_of_mul_le_mul_right _ hsum
  exact hcoeff.trans (by simpa only [mul_right_comm] using hnorm1)

#print axioms target_bound

end SharpBounds
