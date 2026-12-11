/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_doeblin_minorization_dobrushin/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Doeblin Minorization Bounds Pairwise Row TV Distance by 1 − ε (`lemma-doeblin-minorization-dobrushin`): Standalone Doeblin minorization lemma subtracting common minorant ε π_j before applying triangle inequality. -/
def lemma_doeblin_minorization_dobrushin_spec : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (π₀ : Fin n → ℝ) (ε : ℝ) (i k : Fin n),
    0 ≤ ε → ε ≤ 1 →
    (∀ j : Fin n, ε * π₀ j ≤ P i j ∧ ε * π₀ j ≤ P k j) →
    (∑ j : Fin n, P i j = 1) → (∑ j : Fin n, P k j = 1) → (∑ j : Fin n, π₀ j = 1) →
    ((1 / 2 : ℝ) * ∑ j : Fin n, |P i j - P k j|) ≤ 1 - ε

private theorem row_tv {n : ℕ} (P : Fin n → Fin n → ℝ) (π₀ : Fin n → ℝ)
    (ε : ℝ) (i k : Fin n)
    (hl : ∀ j : Fin n, ε * π₀ j ≤ P i j ∧ ε * π₀ j ≤ P k j)
    (hi : (∑ j : Fin n, P i j) = 1) (hk : (∑ j : Fin n, P k j) = 1)
    (hπ : (∑ j : Fin n, π₀ j) = 1) :
    (1 / 2 : ℝ) * (∑ j : Fin n, |P i j - P k j|) ≤ 1 - ε := by
  have hh (j : Fin n) :
      |P i j - P k j| ≤ P i j + P k j - 2 * (ε * π₀ j) := by
    obtain ⟨hij, hkj⟩ := hl j
    apply abs_le.mpr
    constructor <;> linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hh j)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hi, hk, hπ, mul_one] at hsum
  linarith

theorem target_lemma : lemma_doeblin_minorization_dobrushin_spec := by
  intro n P π ε i k _ _ hl hi hk hπ
  exact row_tv P π ε i k hl hi hk hπ

#print axioms target_lemma

end CrowdSharp.Lemmas
