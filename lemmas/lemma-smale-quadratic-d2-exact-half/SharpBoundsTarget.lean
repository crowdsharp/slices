import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_smale_quadratic_d2_exact_half/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Smale's Conjecture in Degree d = 2 (For P(z) = z² + b z, Unique Critical Point ζ = −b/2 Has |P(ζ)/ζ| = (1/2) |P'(0)|!) (`lemma-smale-quadratic-d2-exact-half`): For every monic quadratic P(z) = z² + b z with b = P'(0) ≠ 0, the unique critical point ζ = −b/2 satisfies P(ζ)/ζ = ζ + b = b/2, achieving Smale's exact bound ((2 − 1)/2) |P'(0)| = (1/2)|b| with IDENTICAL EQUALITY! -/
def lemma_smale_quadratic_d2_exact_half_spec : Prop :=
  ∀ b : ℂ, b ≠ 0 →
    let P : Polynomial ℂ := (Polynomial.X ^ 2) + Polynomial.C b * Polynomial.X
    ∃ ζ : ℂ, (Polynomial.derivative P).eval ζ = 0 ∧ ζ ≠ 0 ∧
      ‖P.eval ζ / ζ‖ = (1 / 2 : ℝ) * ‖(Polynomial.derivative P).eval 0‖

theorem target_lemma : lemma_smale_quadratic_d2_exact_half_spec := by
  intro b hb
  let P : Polynomial ℂ := (Polynomial.X ^ 2) + Polynomial.C b * Polynomial.X
  let ζ : ℂ := -b / 2
  have hz : ζ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) (by norm_num)
  have hder (z : ℂ) : (Polynomial.derivative P).eval z = 2*z + b := by
    simp [P, Polynomial.derivative_add, Polynomial.derivative_mul] <;> ring <;> simp
  have hP : P.eval ζ / ζ = b / 2 := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    field_simp [hz]
    dsimp only [ζ]
    ring
  refine ⟨ζ, ?_, hz, ?_⟩
  · rw [hder]
    dsimp only [ζ]
    ring
  · rw [hP, hder, norm_div, Complex.norm_ofNat, mul_zero, zero_add]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
