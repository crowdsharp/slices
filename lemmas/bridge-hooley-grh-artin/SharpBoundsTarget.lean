/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-hooley-grh-artin/ -/

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Positivity of every finite Euler-product truncation of Artin's constant ∏_{q ≤ X} (1 - 1/(q(q-1))). -/
def bridge_artin_constant_pos_spec : Prop :=
  ∀ (X : ℕ),
    0 < ∏ q ∈ (Finset.Icc 2 X).filter Nat.Prime, (1 - (1 : ℝ) / ((q * (q - 1) : ℕ) : ℝ))

theorem target_lemma : bridge_artin_constant_pos_spec := by
  intro X
  apply Finset.prod_pos
  intro q hq
  have h₂ : 2 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have h : 2 ≤ q * (q-1) := by
    simpa using Nat.mul_le_mul h₂ (show 1 ≤ q-1 by omega)
  have h' : (2 : ℝ) ≤ ((q*(q-1) : ℕ) : ℝ) := by exact_mod_cast h
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by linarith : 0 < ((q*(q-1) : ℕ) : ℝ))).2
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
