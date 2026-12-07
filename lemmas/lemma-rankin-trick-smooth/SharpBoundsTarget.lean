/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-rankin-trick-smooth/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Positivity
open scoped Classical

namespace CrowdSharp.Lemmas



/-- Elementary finite Rankin trick: for any σ > 0, Ψ(N, y) ≤ N^σ * ∑_{n ≤ N, y-smooth} n^{-σ}. -/
def rankin_trick_smooth_spec : Prop :=
  ∀ (N y : ℕ) (σ : ℝ),
    1 ≤ N → 0 < σ →
    (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ y)).card : ℝ) ≤
      (N : ℝ) ^ σ *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ y),
          ((n : ℝ) ^ (-σ))

theorem target_lemma : rankin_trick_smooth_spec := by
  intro N y σ hN hσ
  classical
  let S := (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ≤ y)
  change (S.card : ℝ) ≤ (N : ℝ) ^ σ * ∑ n ∈ S, (n : ℝ) ^ (-σ)
  rw [Finset.mul_sum]
  calc
    _ = ∑ _n ∈ S, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hl
      rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn' _)]
      exact Real.rpow_le_rpow hn'.le (by exact_mod_cast hu) hσ.le

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
