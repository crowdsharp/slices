/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ShannonCeilingCodeRedundancyBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ShannonCeilingCodeRedundancyBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/shannon-ceiling-code-redundancy/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Shannon Code ⌈−log₂ P_i⌉ Maximum Expected Redundancy Above Entropy (< H₂(P) + C) (`shannon-ceiling-code-redundancy`):
    Exact supremum C = 1 of Shannon code redundancy ∑ P_i ⌈-log_2 P_i⌉ - H_2(P). -/
def ShannonCeilingCodeRedundancyBound (C : ℝ) : Prop :=
  ∀ (M : ℕ) (P : Fin M → ℝ) (ℓ : Fin M → ℕ),
    2 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    (∀ i : Fin M, 1 ≤ ℓ i ∧ (ℓ i : ℝ) < -(Real.log (P i) / Real.log 2) + 1) →
    (∑ i : Fin M, P i * (ℓ i : ℝ)) ≤ (- ∑ i : Fin M, P i * (Real.log (P i) / Real.log 2)) + C

theorem target_bound : ShannonCeilingCodeRedundancyBound 1 := by
  intro M P ℓ _ hP hsum hLen
  have hpoint (i : Fin M) : P i*(ℓ i : ℝ) ≤ -(P i*(Real.log (P i)/Real.log 2)) + P i := by
    have h := mul_le_mul_of_nonneg_left (hLen i).2.le (hP i).le
    linarith only [h]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpoint i)
  simpa only [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum] using h

theorem coefficient_floor (C : ℝ) (h : ShannonCeilingCodeRedundancyBound C) : 1 ≤ C := by
  by_contra! hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let entropy (p : ℝ) := Real.binEntropy p / Real.log 2
  have hc' : ContinuousAt entropy 0 := (Real.binEntropy_continuous.div_const _).continuousAt
  have h₀ : entropy 0 < 1-C := by simp [entropy]; linarith
  have hev := hc'.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => 1-C) 0) h₀
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hev
  let p : ℝ := min (δ/2) (1/2)
  have hp₀ : 0 < p := lt_min (by linarith) (by norm_num)
  have hp₁ : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hpδ : p < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : entropy p < 1-C :=
    hball (by simpa [Real.dist_eq, abs_of_nonneg hp₀.le] using hpδ)
  let P (i : Fin 2) : ℝ := if i=0 then p else 1-p
  have hPos (i : Fin 2) : 0 < P i := by
    dsimp [P]
    split <;> linarith
  have hlt (i : Fin 2) : P i < 1 := by
    dsimp [P]
    split <;> linarith
  have hMass : ∑ i, P i = 1 := by simp [Fin.sum_univ_two, P]
  have hLen (i : Fin 2) : 1 ≤ 1 ∧ ((1 : ℕ) : ℝ) < -(Real.log (P i)/Real.log 2)+1 := by
    refine ⟨le_rfl, ?_⟩
    have hn : Real.log (P i)/Real.log 2 < 0 := div_neg_of_neg_of_pos (Real.log_neg (hPos i) (hlt i)) hl
    linarith
  have h' := h 2 P (fun _ => 1) le_rfl hPos hMass hLen
  simp [Fin.sum_univ_two,P] at h'
  have he : entropy p = -(p*(Real.log p/Real.log 2)+(1-p)*(Real.log (1-p)/Real.log 2)) := by
    simp only [entropy, Real.binEntropy, Real.log_inv]
    ring
  rw [he] at hsmall
  linarith only [hsmall,h']

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
