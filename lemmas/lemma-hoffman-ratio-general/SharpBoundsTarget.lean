/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_hoffman_ratio_general/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hoffman's Ratio Bound: α(G) ≤ n(-λ_min) / (d - λ_min) -/
noncomputable def lemma_hoffman_ratio_general_spec : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (lam_min : ℝ) (S : Finset (Fin n)),
    1 ≤ n → lam_min < 0 →
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u) = 0 →
      lam_min * (∑ u : Fin n, (x u) ^ 2) ≤
        ∑ u : Fin n, ∑ v : Fin n, if adj u v = true then x u * x v else 0) →
    (∀ u ∈ S, ∀ v ∈ S, adj u v = false) →
    (S.card : ℝ) * ((d : ℝ) - lam_min) ≤ (n : ℝ) * (-lam_min)

theorem target_lemma : lemma_hoffman_ratio_general_spec := by
  classical
  intro n d adj l S hn hl _ hsym hreg hRay hS
  let s : ℝ := S.card
  let c : ℝ := s / n
  let f : Fin n → ℝ := fun u => if u ∈ S then 1 else 0
  let w : Fin n → ℝ := fun u => f u - c
  let A : Fin n → Fin n → ℝ := fun u v => if adj u v = true then 1 else 0
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcn : c * (n : ℝ) = s := div_mul_cancel₀ _ hn'.ne'
  have hsum : ∑ u : Fin n, f u = s := by simp [f, s]
  have hw : ∑ u : Fin n, w u = 0 := by
    simp only [w, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [hcn]
  have hsq_f (u : Fin n) : f u ^ 2 = f u := by
    by_cases hu : u ∈ S <;> simp [f, hu]
  have hsq : ∑ u : Fin n, w u ^ 2 = s - c * s := by
    have he (u : Fin n) : w u ^ 2 = f u ^ 2 - (2 * c) * f u + c ^ 2 := by dsimp [w]; ring
    simp only [he, hsq_f, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [congrArg (fun t : ℝ => c * t) hcn]
  have hrow (u : Fin n) : ∑ v : Fin n, A u v = d := by
    simp only [A, Finset.sum_boole, hreg]
  have hcol (v : Fin n) : ∑ u : Fin n, A u v = d := by
    simpa only [A, hsym v] using hrow v
  have hzero (u v : Fin n) : A u v * f u * f v = 0 := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [A, f, hu, hv, hS]
  have he (u v : Fin n) : (if adj u v = true then w u * w v else 0) =
      A u v * f u * f v - (f u * c) * A u v - (f v * c) * A u v + c ^ 2 * A u v := by
    by_cases h : adj u v = true
    · simp [A, h, w]
      ring
    · simp [A, h]
  have h01 : (∑ u : Fin n, ∑ v : Fin n, (f u * c) * A u v) = s * c * d := by
    simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul, hsum]
  have h10 : (∑ u : Fin n, ∑ v : Fin n, (f v * c) * A u v) = s * c * d := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, hsum]
  have h11 : (∑ u : Fin n, ∑ v : Fin n, c ^ 2 * A u v) = c ^ 2 * d * n := by
    simp_rw [← Finset.mul_sum, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hquad : (∑ u : Fin n, ∑ v : Fin n, if adj u v = true then w u * w v else 0) =
      -(d : ℝ) * c * s := by
    simp only [he, hzero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const_zero,
      h01, h10, h11]
    nlinarith only [congrArg (fun t : ℝ => c * d * t) hcn]
  have hr := hRay w hw
  rw [hsq, hquad] at hr
  have hr' := mul_le_mul_of_nonneg_right hr hn'.le
  have hs : 0 ≤ s := Nat.cast_nonneg _
  by_cases hs0 : s = 0
  · change s * ((d : ℝ) - l) ≤ (n : ℝ) * (-l)
    rw [hs0, zero_mul]
    exact mul_nonneg hn'.le (neg_nonneg.mpr hl.le)
  · have hspos := lt_of_le_of_ne hs (Ne.symm hs0)
    change s * ((d : ℝ) - l) ≤ (n : ℝ) * (-l)
    apply le_of_mul_le_mul_right _ hspos
    nlinarith only [hr', congrArg (fun t : ℝ => (d : ℝ) * s * t) hcn,
      congrArg (fun t : ℝ => l * s * t) hcn]

#print axioms target_lemma

end CrowdSharp.Lemmas
