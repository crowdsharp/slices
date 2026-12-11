import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0167_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0167_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0167-hoffman-lovasz-moore-srg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0167-hoffman-lovasz-moore-srg/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0167-hoffman-lovasz-moore-srg`) feeding `summit-hoffman-lovasz-moore-srg` (Hoffman Ratio, Lovász Theta, Paley & Moore Strongly Regular Graphs Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 20, Multiplier m = 6) -/
def w9_s0_0167_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((20 : ℝ) * d i + (6 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((20 : ℝ) * d i + (6 : ℝ)) ^ 2)

private theorem cauchyAll (n : ℕ) (f : Fin n → ℝ) :
    (∑ i, f i)^2 ≤ (n:ℝ) * ∑ i, (f i)^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hh

theorem target_lemma : w9_s0_0167_spec := by
  intro n d
  exact cauchyAll n (fun i => 20 * d i + 6)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
