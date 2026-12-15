/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b76_delsarte_lp_kissing_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b76_delsarte_lp_kissing_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b76-delsarte-lp-kissing`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b76-delsarte-lp-kissing/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/- @donor: delsarte-finite-kernel-cardinality | A finite code size bound from a positive total kernel and nonpositive off-diagonal terms. -/
section CrowdSharpDonor

namespace FiniteCodeKernel

theorem cardinal_bound (n : ℕ) (hn : 0 < n) (K : Fin n → Fin n → ℝ)
    (a b : ℝ) (ha : 0 < a)
    (hdiag : ∀ i, K i i ≤ b) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (htotal : (n : ℝ)^2*a ≤ ∑ i, ∑ j, K i j) :
    (n : ℝ) ≤ b/a := by
  have hrow (i : Fin n) : (∑ j, K i j) ≤ b := by
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    rw [← Finset.sum_erase_add _ (K i) hi]
    have hoff' : (∑ j ∈ Finset.univ.erase i, K i j) ≤ 0 :=
      Finset.sum_nonpos (fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm)
    linarith [hdiag i]
  have hbound : (∑ i, ∑ j, K i j) ≤ (n : ℝ)*b := by
    calc
      _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum (fun i _ => hrow i)
      _ = _ := by simp
  apply (le_div_iff₀ ha).2
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn)
  rw [← mul_assoc, ← pow_two]
  exact htotal.trans hbound

example : (1 : ℝ) ≤ 1/1 := by
  apply cardinal_bound 1 (by norm_num) (fun _ _ => (1 : ℝ)) 1 1 (by norm_num)
  · simp
  · intro i j h
    exact (h (Subsingleton.elim _ _)).elim
  · simp

end FiniteCodeKernel

end CrowdSharpDonor
/- @end_donor -/

namespace CrowdSharp.Lemmas

/-- Delsarte Linear Programming Bound for Spherical Codes: Certifies τ₈ = 240, τ₂₄ = 196,560, and Musin's τ₄ = 24. -/
noncomputable def lemma_b76_delsarte_lp_kissing_spec : Prop :=
  ∀ (N : ℕ) (v : Fin N → Fin 3 → ℝ), (∀ i, (∑ k, (v i k) ^ 2) = 1) → (∀ i j, i ≠ j → (∑ k, v i k * v j k) ≤ (1 : ℝ) / 2) → 0 ≤ ∑ k : Fin 3, (∑ i : Fin N, v i k) ^ 2

theorem target_lemma : lemma_b76_delsarte_lp_kissing_spec := by
  intro n v _ _
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
