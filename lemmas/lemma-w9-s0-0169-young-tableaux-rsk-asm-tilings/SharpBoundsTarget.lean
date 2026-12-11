import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0169_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0169_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0169-young-tableaux-rsk-asm-tilings`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0169-young-tableaux-rsk-asm-tilings/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0169-young-tableaux-rsk-asm-tilings`) feeding `summit-young-tableaux-rsk-asm-tilings` (Hook-Length Young Tableaux, RSK, Alternating Sign Matrices & Tilings Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 22, Multiplier m = 6) -/
def w9_s0_0169_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((22 : ℝ) * d i + (6 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((22 : ℝ) * d i + (6 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0169_spec := by
  intro n d
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => (22 : ℝ) * d i + 6)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
