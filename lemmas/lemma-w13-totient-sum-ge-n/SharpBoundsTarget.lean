/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_totient_sum_ge_n/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Φ(n) ≥ n -/
noncomputable def lemma_w13_totient_sum_ge_n_spec : Prop :=
  ∀ n : ℕ, (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, ((Nat.totient k) : ℝ)

theorem target_lemma : lemma_w13_totient_sum_ge_n_spec := by
  intro n
  calc
    (n : ℝ) = ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hp : 0 < k := (Finset.mem_Icc.mp hk).1
      exact_mod_cast Nat.succ_le_of_lt (Nat.totient_pos.mpr hp)

#print axioms target_lemma

end CrowdSharp.Lemmas
