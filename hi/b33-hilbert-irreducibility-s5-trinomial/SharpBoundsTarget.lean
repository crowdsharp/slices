import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.Selmer

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hi/b33-hilbert-irreducibility-s5-trinomial/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Positive Integer Coefficient a ≥ 1 Making x⁵ − x − a Irreducible Over ℚ With Galois Group S₅ (`min {a >= 1 : Irreducible (X^5 - X - a : Q[X])} = C = 1  (mod-2/mod-3 cycle test => S_5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) ≤ C ∧ Irreducible (Polynomial.X ^ 5 - Polynomial.X - Polynomial.C (a : ℚ))

theorem target_bound : target_pred (1) := by
  refine ⟨1, le_rfl, le_rfl, ?_⟩
  exact Polynomial.X_pow_sub_X_sub_one_irreducible_rat (n := 5) (by decide)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
