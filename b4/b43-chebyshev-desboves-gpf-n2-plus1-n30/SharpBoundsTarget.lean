/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b43-chebyshev-desboves-gpf-n2-plus1-n30/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Greatest Prime Factor max_{1 ≤ n ≤ 30} P⁺(n² + 1) ≥ C (Chebyshev–Hooley Superlinear Growth) (`max_{1 <= n <= 30} max{p prime : p | (n^2 + 1)} >= C  (401 -> sharp 677 at n = 26)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n ∈ Finset.Icc 1 30, ∃ p : ℕ, Nat.Prime p ∧ p ∣ (n ^ 2 + 1) ∧ C ≤ (p : ℝ)

theorem target_bound : target_pred 677 := by
  exact ⟨26, by norm_num [Finset.mem_Icc], 677, by norm_num, by norm_num, le_rfl⟩

#print axioms target_bound

end SharpBounds
