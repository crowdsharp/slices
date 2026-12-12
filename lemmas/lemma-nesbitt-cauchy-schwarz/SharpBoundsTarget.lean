import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_nesbitt_cauchy_schwarz_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_nesbitt_cauchy_schwarz_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-nesbitt-cauchy-schwarz`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-nesbitt-cauchy-schwarz/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Titu's Lemma / Engel Form of Cauchy–Schwarz (3 Terms) -/
noncomputable def lemma_nesbitt_cauchy_schwarz_spec : Prop :=
  ∀ a b c x y z : ℝ, 0 < x → 0 < y → 0 < z →
    (a + b + c) ^ 2 / (x + y + z) ≤ a ^ 2 / x + b ^ 2 / y + c ^ 2 / z

theorem target_lemma : lemma_nesbitt_cauchy_schwarz_spec := by
  intro a b c x y z hx hy hz
  let g : Fin 3 → ℝ := ![x,y,z]
  have hp (i : Fin 3) (_ : i ∈ Finset.univ) : 0 < g i := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  simpa only [g, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using Finset.sq_sum_div_le_sum_sq_div Finset.univ ![a,b,c] hp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
