/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_cantelli_cauchy_schwarz_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_cantelli_cauchy_schwarz_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-cantelli-cauchy-schwarz`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-cantelli-cauchy-schwarz/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Cantelli One-Sided Tail via Cauchy–Schwarz: P(X ≥ t) ≤ σ² / (σ² + t²) -/
noncomputable def lemma_cantelli_cauchy_schwarz_spec : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ) (σ t : ℝ),
    0 < t → (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, p i * x i) = 0 →
    (∑ i : Fin n, p i * (x i) ^ 2) = σ ^ 2 →
    (σ ^ 2 + t ^ 2) * (∑ i : Fin n, if t ≤ x i then p i else 0) ≤ σ ^ 2

theorem target_lemma : lemma_cantelli_cauchy_schwarz_spec := by
  intro n x p σ t ht hp hmass hmean hvar
  let v := σ^2
  let q := v+t^2
  have hq : 0 < q := add_pos_of_nonneg_of_pos (sq_nonneg σ) (sq_pos_of_pos ht)
  have hterm (i : Fin n) : q^2 * (if t ≤ x i then p i else 0) ≤ p i * (t*x i+v)^2 := by
    split_ifs with h
    · rw [mul_comm (q^2)]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      apply pow_le_pow_left₀ hq.le _ 2
      dsimp [q]
      nlinarith only [mul_le_mul_of_nonneg_left h ht.le]
    · rw [mul_zero]
      exact mul_nonneg (hp i) (sq_nonneg _)
  have hexpand : (∑ i, p i*(t*x i+v)^2) = q*v := by
    have h (i : Fin n) : p i*(t*x i+v)^2 =
        t^2*(p i*(x i)^2) + 2*t*v*(p i*x i) + v^2*p i := by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean, hvar]
    dsimp [q, v]
    ring
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i)
  rw [← Finset.mul_sum, hexpand] at hsum
  change q * (∑ i, if t ≤ x i then p i else 0) ≤ v
  apply le_of_mul_le_mul_left _ hq
  simpa only [mul_assoc, pow_two] using hsum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
