/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ra/b41-rabinowitsch-heegner-max-prime-163/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Largest Prime Heegner Discriminant d ≤ 200 Satisfying Rabinowitsch's Euler-Prime Criterion (d ≥ C) (`max{7 <= d <= 200 prime, d == 3 (mod 4) : forall 0 <= n < (d-3)/4, Prime(n^2 + n + (d+1)/4)} >= C  (67 -> 163)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ d ∈ Finset.Icc 7 200, Nat.Prime d ∧ d % 4 = 3 ∧ (∀ n ∈ Finset.Icc 0 ((d - 7) / 4), Nat.Prime (n ^ 2 + n + (d + 1) / 4)) ∧ C ≤ (d : ℝ)

private theorem eulerCells (i : Fin 40) : Nat.Prime (i.val^2 + i.val + 41) := by
  have verified : ∀ j : Fin 40, Nat.Prime (j.val^2 + j.val + 41) := by decide +kernel
  exact verified i

theorem target_bound : target_pred 163 := by
  refine ⟨163, by decide, by norm_num, by decide, ?_, by norm_num⟩
  intro n hn
  have h := (Finset.mem_Icc.mp hn).2
  exact eulerCells ⟨n,by omega⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
