/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_omega_sum_n1/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Σ ω(1) = 0 -/
noncomputable def lemma_w13_omega_sum_n1_spec : Prop :=
  ∑ k ∈ Finset.Icc 1 1, ((k.primeFactors).card : ℝ) = 0

theorem target_lemma : lemma_w13_omega_sum_n1_spec := by
  unfold lemma_w13_omega_sum_n1_spec
  have h : (∑ k ∈ Finset.Icc 1 1, (k.primeFactors).card) = 0 := by
    have hs : Finset.Icc (1 : ℕ) 1 = {1} := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have h1 : (Nat.primeFactors 1).card = 0 := by simp
    rw [hs]
    norm_num [Finset.sum_insert, h1]
  rw [← Nat.cast_sum, h] <;> norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
