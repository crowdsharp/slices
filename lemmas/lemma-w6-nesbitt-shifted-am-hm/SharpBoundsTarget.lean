/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_nesbitt_shifted_am_hm_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_nesbitt_shifted_am_hm_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-nesbitt-shifted-am-hm`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-nesbitt-shifted-am-hm/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Shifted Nesbitt Form ((a+b+c) · (1/(b+c) + 1/(c+a) + 1/(a+b)) ≥ 9/2) (`lemma-w6-nesbitt-shifted-am-hm`):
    Certifies the 3-term AM-HM inequality (x + y + z)(1/x + 1/y + 1/z) ≥ 9 which immediately implies Nesbitt's bound. -/
def lemma_w6_nesbitt_shifted_am_hm_spec : Prop :=
  ∀ (x y z : ℝ), 0 < x → 0 < y → 0 < z →
    9 ≤ (x + y + z) * (1 / x + 1 / y + 1 / z)



theorem target_lemma : lemma_w6_nesbitt_shifted_am_hm_spec  := by
  intro x y z hx hy hz
  let v : Fin 3 → ℝ := ![x,y,z]
  have hv (i : Fin 3) : 0 < v i := by fin_cases i <;> simp [v,hx,hy,hz]
  have h := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin 3))
    (fun _ => (1:ℝ)) (g := v) (fun i _ => hv i)
  have hh : 9 / (x+y+z) ≤ 1/x+1/y+1/z := by
    norm_num [Fin.sum_univ_three, v, add_assoc] at h ⊢
    exact h
  convert (div_le_iff₀ (by positivity : (0:ℝ)<x+y+z)).mp hh using 1 <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
