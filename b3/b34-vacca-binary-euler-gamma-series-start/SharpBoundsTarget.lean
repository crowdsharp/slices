/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/va/b34-vacca-binary-euler-gamma-series-start/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace SharpBounds

/-- Vacca (1910) Rational Alternating Series First Partial Term: γ = ∑_{k≥1} (−1)^k ⌊log₂ k⌋ / k Binary Grouping (`forall N >= 10, sum_{k=1}^N 1/k - log N <= C  (C = 3/5 = 0.60, sharpenable toward gamma + 1/20 = 0.627 or for N >= 100 -> 0.583!)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, 25 ≤ N → ((Finset.Icc 1 N).sum (fun k => (1 : ℝ) / (k : ℝ))) - Real.log (N : ℝ) ≤ C

private theorem harmonicReal (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k:ℝ)) = (harmonic n:ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem target_bound : target_pred (597082352885307/1000000000000000) := by
  intro N hN
  rw [harmonicReal]
  have hM := Real.strictAnti_eulerMascheroniSeq'.antitone hN
  have hne : N ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', hne, ite_false] at hM
  norm_num at hM
  have h₁ := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 19
  have h₂ := Real.sum_range_le_log_div (x:=9/41) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at h₁ h₂
  have he : Real.log (25:ℝ) = Real.log (25/16:ℝ) + 4 * Real.log 2 := by
    rw [show (25:ℝ)=(25/16:ℝ)*2^4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  linarith only [hM,h₁,h₂,he]

#print axioms target_bound

end SharpBounds
