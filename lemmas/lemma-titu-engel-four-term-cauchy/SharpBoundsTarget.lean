/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_titu_engel_four_term_cauchy_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_titu_engel_four_term_cauchy_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-titu-engel-four-term-cauchy`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-titu-engel-four-term-cauchy/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 4-Term Titu–Engel Fractional Cauchy–Schwarz Lemma (∑_{i=1}⁴ u_i² / d_i ≥ (∑ u_i)² / ∑ d_i for d_i > 0) (`lemma-titu-engel-four-term-cauchy`): Proves the 4-term Sedrakyan / Titu's Lemma fractional form of Cauchy–Schwarz. -/
def lemma_titu_engel_four_term_cauchy_spec : Prop :=
  ∀ (u1 u2 u3 u4 d1 d2 d3 d4 : ℝ),
    0 < d1 → 0 < d2 → 0 < d3 → 0 < d4 →
    (u1 + u2 + u3 + u4) ^ 2 / (d1 + d2 + d3 + d4) ≤
      u1 ^ 2 / d1 + u2 ^ 2 / d2 + u3 ^ 2 / d3 + u4 ^ 2 / d4

private theorem titu4 (a b c d p q r s : ℝ) (hp : 0<p) (hq : 0<q)
    (hr : 0<r) (hs : 0<s) :
    (a+b+c+d)^2/(p+q+r+s) ≤ a^2/p + b^2/q + c^2/r + d^2/s := by
  let u : Fin 4 → ℝ := ![a,b,c,d]
  let v : Fin 4 → ℝ := ![p,q,r,s]
  have hv (i : Fin 4) : 0 < v i := by fin_cases i <;> simp [v,hp,hq,hr,hs]
  simpa [Fin.sum_univ_four, u, v, add_assoc] using Finset.sq_sum_div_le_sum_sq_div
    Finset.univ u (g := v) (fun i _ => hv i)

theorem target_lemma : lemma_titu_engel_four_term_cauchy_spec := by
  exact titu4

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
