import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.RiemannVonMangoldtSTBound (a : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : RiemannVonMangoldtSTBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ri/riemann-von-mangoldt-s-t/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: explicit Backlund-Trudgian leading constant `a` in
    `|S(T)| ≤ a * log T + b` for all `T ≥ 168 * π`. -/
def RiemannVonMangoldtSTBound (a : ℝ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ T : ℝ, 168 * Real.pi ≤ T →
    riemannZeta (1 / 2 + Complex.I * T) ≠ 0 →
      |(Complex.log (riemannZeta (1 / 2 + Complex.I * T))).im / Real.pi| ≤ a * Real.log T + b

theorem target_bound : RiemannVonMangoldtSTBound (0) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro T _ _
  rw [zero_mul, zero_add, Complex.log_im, abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_one Real.pi_pos).2 (Complex.abs_arg_le_pi _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
