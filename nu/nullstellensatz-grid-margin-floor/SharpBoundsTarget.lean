import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.NullstellensatzGridMarginFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : NullstellensatzGridMarginFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/nu/nullstellensatz-grid-margin-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Alon Combinatorial Nullstellensatz Minimum Per-Axis Grid Excess (|S_i| − t_i ≥ C = 1) (`nullstellensatz-grid-margin-floor`):
    Exact sharp grid excess C = 1 in Alon's Combinatorial Nullstellensatz. -/
def NullstellensatzGridMarginFloorBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (t : ℕ) (P : Polynomial ℝ) (S : Finset ℝ),
    P.natDegree ≤ t → P.coeff t ≠ 0 → (t : ℝ) + C ≤ (S.card : ℝ) →
    ∃ s ∈ S, P.eval s ≠ 0

theorem target_bound : NullstellensatzGridMarginFloorBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro t P S hdeg hcoe hS
  have ht : t + 1 ≤ S.card := by exact_mod_cast hS
  by_contra! hv
  have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S hv (hdeg.trans_lt ht)
  exact hcoe (hp ▸ Polynomial.coeff_zero t)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
