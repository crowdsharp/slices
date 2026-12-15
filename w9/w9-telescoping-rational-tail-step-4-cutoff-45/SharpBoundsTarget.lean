import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-telescoping-rational-tail-step-4-cutoff-45/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-telescoping-rational-tail-step-4-cutoff-45` — Analytic Number Theory · Explicit Remainder Tails):
    All-Horizon Shifted Reciprocal Tail Constant ∑_{m>45} 1/(m(m+4)) (Step r = 4).
    Exact supremum over all M ∈ ℕ of ∑_{m=46}^M 1/(m(m+4)): partial-fraction telescoping yields (1/4)∑_{j=1}^4 1/(45+j) = 214225/10170048, strictly sharpening the integral majorant 1/45. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (46) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + (4 : ℝ)))) ≤ C

theorem target_bound : target_pred (214225/10170048) := by
  refine ⟨by norm_num, ?_⟩
  intro M
  by_cases hM : 46 ≤ M+1
  · have hI : Finset.Icc 46 M = Finset.Ico 46 (M+1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hI]
    let F (m : ℕ) : ℝ := -((1 / ((m : ℝ) + 0) + 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2) + 1 / ((m : ℝ) + 3)) / 4)
    calc
      _ = ∑ m ∈ Finset.Ico 46 (M+1), (F (m+1) - F m) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmpos : (0 : ℝ) < m := by
          exact_mod_cast (show 0 < m by have := (Finset.mem_Ico.mp hm).1; omega)
        have hmr : (0 : ℝ) < (m : ℝ) + 4 := by positivity
        calc
          _ = (1 / (m : ℝ) - 1 / ((m : ℝ) + 4)) / 4 := by
            field_simp [ne_of_gt hmpos, ne_of_gt hmr]
            ring
          _ = _ := by
            norm_num [F, Nat.cast_add, add_assoc]
            ring
      _ = F (M+1) - F 46 := Finset.sum_Ico_sub F hM
      _ ≤ _ := by
        have hn : F (M+1) ≤ 0 := by
          dsimp only [F]
          exact neg_nonpos.mpr (by positivity)
        have hbase : -F 46 = (214225/10170048 : ℝ) := by norm_num [F]
        rw [sub_eq_add_neg, hbase]
        exact add_le_of_nonpos_left hn
  · have hempty : Finset.Icc 46 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
