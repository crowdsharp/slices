/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hurwitz_3_2_sq_ge_t1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hurwitz Zeta ζ(2, 2/3) Partial Sum Lower Bound by First Term -/
noncomputable def lemma_w13_hurwitz_3_2_sq_ge_t1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / (((3 - 1) : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((3 * k - 1) : ℝ) ^ 2)

theorem target_lemma : lemma_w13_hurwitz_3_2_sq_ge_t1_spec := by
  intro n hn
  have h := Finset.single_le_sum (s := Finset.Icc 1 n)
    (f := fun k : ℕ => (1 : ℝ) / (((3 * k - 1) : ℝ) ^ 2)) (a := 1)
    (fun k _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  simpa only [Nat.cast_one, mul_one] using h

#print axioms target_lemma

end CrowdSharp.Lemmas
