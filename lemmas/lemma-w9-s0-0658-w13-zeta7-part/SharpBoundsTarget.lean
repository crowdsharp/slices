import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0658_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0658_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0658-w13-zeta7-part`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0658-w13-zeta7-part/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0658-w13-zeta7-part`) feeding `summit-w13-zeta7-part` (Riemann Zeta ζ(7) Partial-Sum Envelope Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 30, Offset m = 19) -/
def w9_s0_0658_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((30 : ℝ) * w i + (19 : ℝ))) * (∑ i : Fin n, ((30 : ℝ) * w i + (19 : ℝ)))

theorem target_lemma : w9_s0_0658_spec := by
  intro n w lam hw
  let q (i : Fin n) := (30:ℝ)*w i+19
  have hp (i : Fin n) : 0 < q i := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hw i)) (by norm_num)
  let u (i : Fin n) := lam i / Real.sqrt (q i)
  let v (i : Fin n) := Real.sqrt (q i)
  have h₁ (i : Fin n) : u i*v i = lam i :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp i)).ne'
  have h₂ (i : Fin n) : (u i)^2 = (lam i)^2/q i := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt (hp i).le]
  have h₃ (i : Fin n) : (v i)^2 = q i := Real.sq_sqrt (hp i).le
  simpa only [h₁,h₂,h₃] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
