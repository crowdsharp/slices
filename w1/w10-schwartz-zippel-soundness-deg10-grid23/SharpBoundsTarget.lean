import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-schwartz-zippel-soundness-deg10-grid23` — Complexity & Algebraic Coding · Schwartz–Zippel Soundness):
    Schwartz–Zippel Degree-10 Polynomial Zero-Testing Soundness Error on Grid |S| = 23.
    Exact univariate Schwartz–Zippel / Reed–Solomon collision probability d/|S| = 10/23 = 10/23 for nonzero degree-≤10 polynomials over an evaluation domain of size 23. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (P : Polynomial ℝ) (S : Finset ℝ),
    P ≠ 0 → Polynomial.natDegree P ≤ 10 → S.card = 23 →
    ((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℝ) ≤ C * (S.card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem real_root_count (P : Polynomial ℝ) (S : Finset ℝ) (hP : P ≠ 0) :
    (S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card ≤ P.natDegree := by
  classical
  have hs : S.filter (fun x : ℝ => Polynomial.eval x P = 0) ⊆ P.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (Finset.mem_filter.mp hx).2)
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le P.roots).trans P.card_roots')

private noncomputable def grid (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (fun j : ℕ => (j : ℝ))

private theorem grid_card (n : ℕ) : (grid n).card = n := by
  unfold grid
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

private noncomputable def witnessPoly : Polynomial ℝ :=
  ∏ j ∈ Finset.range 10, (Polynomial.X - Polynomial.C (j : ℝ))

private theorem witnessPoly_monic : witnessPoly.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (j : ℝ)

private theorem witnessPoly_degree : witnessPoly.natDegree ≤ 10 := by
  unfold witnessPoly
  have h := Polynomial.natDegree_prod_le (s := Finset.range 10)
    (f := fun j => (Polynomial.X : Polynomial ℝ) - Polynomial.C (j : ℝ))
  simpa only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one] using h

private theorem witnessPoly_roots_lower (n : ℕ) (hn : 10 ≤ n) :
    10 ≤ ((grid n).filter (fun x : ℝ => Polynomial.eval x witnessPoly = 0)).card := by
  have hs : grid 10 ⊆ (grid n).filter fun x : ℝ => Polynomial.eval x witnessPoly = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hin : i ∈ Finset.range n := Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hn)
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hin,rfl⟩, ?_⟩
    rw [witnessPoly, Polynomial.eval_prod]
    apply Finset.prod_eq_zero hi
    simp
  simpa only [grid_card] using Finset.card_le_card hs

theorem target_bound : target_pred (10/23 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro P S hP hdeg hS
  have hN := (real_root_count P S hP).trans hdeg
  have hR : (((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hN
  calc
    _ ≤ (10 : ℝ) := hR
    _ = _ := by rw [hS]; norm_num

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (10/23 : ℝ) ≤ C := by
  have htest := h.2 witnessPoly (grid 23) witnessPoly_monic.ne_zero witnessPoly_degree (grid_card 23)
  have hn := witnessPoly_roots_lower 23 (by norm_num)
  have hr : (10 : ℝ) ≤ (((grid 23).filter (fun x : ℝ => Polynomial.eval x witnessPoly = 0)).card : ℝ) :=
    by exact_mod_cast hn
  rw [grid_card 23] at htest
  norm_num only [Nat.cast_ofNat] at htest
  linarith only [hr, htest]
end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
