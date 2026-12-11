/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b205-balanced-trinomial-rate-n20/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Balanced Trinomial Log₂₇ Rate (n = 20) (n = 20). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((Nat.choose (3 * 20) 20 * Nat.choose (2 * 20) 20 : ℕ) : ℝ) / (20 * Real.log 27)

private theorem certified_rate {t b n p q : ℕ}
    (hbase : 1 < b) (hn : 0 < n) (hq : 0 < q) (h : b ^ (p * n) ≤ t ^ q) :
    (p : ℝ) / q ≤ Real.log (t : ℝ) / ((n : ℝ) * Real.log (b : ℝ)) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hbase
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : (b : ℝ) ^ (p * n) ≤ (t : ℝ) ^ q := by exact_mod_cast h
  have hl := Real.log_le_log (pow_pos (lt_trans zero_lt_one hb') _) hp
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul] at hl
  apply (le_div_iff₀ (mul_pos hn' (Real.log_pos hb'))).2
  calc
    _ = ((p : ℝ) * n * Real.log (b : ℝ)) / q := by ring
    _ ≤ Real.log (t : ℝ) := (div_le_iff₀ hq').2 (by rwa [mul_comm (Real.log (t : ℝ))])

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (43 / 46) := by
  have hcount : (Nat.choose (3 * 20) 20 * Nat.choose (2 * 20) 20 : ℕ) = 577831214478475823831865900 := by
    norm_num [Nat.choose_eq_factorial_div_factorial (show 20 ≤ 3 * 20 by decide),
      Nat.choose_eq_factorial_div_factorial (show 20 ≤ 2 * 20 by decide), Nat.factorial]
  unfold target_pred
  rw [hcount]
  exact certified_rate (t := 577831214478475823831865900) (b := 27) (n := 20) (p := 43) (q := 46)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms target_bound

end SharpBounds
