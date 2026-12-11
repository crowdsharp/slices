/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_omega_sum_n2/ -/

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

/-- Σ ω(2) = 1 -/
noncomputable def lemma_w13_omega_sum_n2_spec : Prop :=
  ∑ k ∈ Finset.Icc 1 2, ((k.primeFactors).card : ℝ) = 1

theorem target_lemma : lemma_w13_omega_sum_n2_spec := by
  unfold lemma_w13_omega_sum_n2_spec
  have h : (∑ k ∈ Finset.Icc 1 2, (k.primeFactors).card) = 1 := by
    have hs : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have h1 : (Nat.primeFactors 1).card = 0 := by simp
    have h2 : (Nat.primeFactors 2).card = 1 := by
      change (Nat.primeFactors (2)).card = 1
      rw [(by decide : Nat.Prime 2).primeFactors] <;> decide
    rw [hs]
    norm_num [Finset.sum_insert, h1, h2]
  rw [← Nat.cast_sum, h] <;> norm_num

#print axioms target_lemma

end CrowdSharp.Lemmas
