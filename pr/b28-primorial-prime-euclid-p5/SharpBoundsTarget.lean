import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b28-primorial-prime-euclid-p5/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Smallest composite Euclid/primorial+1 value `p_k# + 1 ≤ C`
    (`2 · 3 · 5 · 7 · 11 · 13 + 1 = 30,031 = 59 × 509` gives `C = 30031` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧
    let P := (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) + 1
    ¬ Nat.Prime P ∧ (P : ℝ) ≤ C

theorem target_bound : target_pred (30031) := by
  refine ⟨13, by decide, ?_⟩
  dsimp only
  have hprod : (∏ p ∈ (Finset.Icc 1 13).filter Nat.Prime, p) = 30030 := by decide
  rw [hprod]
  exact ⟨by norm_num, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
