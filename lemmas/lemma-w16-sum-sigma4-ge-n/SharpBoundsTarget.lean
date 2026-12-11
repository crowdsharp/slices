/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_sum_sigma4_ge_n/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Σ σ_4(k) ≥ n -/
noncomputable def lemma_w16_sum_sigma4_ge_n_spec : Prop :=
  ∀ n : ℕ, (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 4)

theorem target_lemma : lemma_w16_sum_sigma4_ge_n_spec := by
  intro n
  calc
    (n : ℝ) = ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hmem : 1 ∈ Nat.divisors k :=
        Nat.mem_divisors.mpr ⟨one_dvd k, by have := (Finset.mem_Icc.mp hk).1; omega⟩
      have h : (1 : ℝ) ^ 4 ≤ ∑ d ∈ Nat.divisors k, (d : ℝ) ^ 4 :=
        Finset.single_le_sum (s := Nat.divisors k) (f := fun d : ℕ => (d : ℝ) ^ 4)
          (fun d _ => by positivity) hmem
      simpa using h

#print axioms target_lemma

end CrowdSharp.Lemmas
