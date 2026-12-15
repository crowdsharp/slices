import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/- @donor: discrete-odd-gruss | Sharp finite covariance bound on odd sample sizes -/
namespace CrowdSharp.FiniteGruss

theorem odd_covariance {n m : ℕ} (hn : n = 2*m+1) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    |(1 / (n : ℝ)) * (∑ i, x i * y i) -
      ((1 / (n : ℝ)) * (∑ i, x i)) * ((1 / (n : ℝ)) * (∑ i, y i))| ≤
      (m : ℝ) * (m+1) / (n : ℝ)^2 := by
  classical
  let X : ℝ := ∑ i, x i
  let c (i : Fin n) : ℝ := (n : ℝ) * x i - X
  let s : Finset (Fin n) := Finset.univ.filter (fun i => 0 ≤ c i)
  have hcard : s.card ≤ n := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ s)
  have hcardR : (s.card : ℝ) ≤ n := by exact_mod_cast hcard
  have hsx : (∑ i ∈ s, x i) ≤ s.card := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s := s) (fun i _ => (hx i).2)
  have hsX : (∑ i ∈ s, x i) ≤ X := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => (hx i).1)
  have hprod : (s.card : ℝ) * ((n : ℝ) - s.card) ≤ (m : ℝ) * (m+1) := by
    have hr : (n : ℝ) = 2*(m : ℝ)+1 := by exact_mod_cast hn
    have hcases : s.card ≤ m ∨ m+1 ≤ s.card := by omega
    have hfactor : 0 ≤ ((m : ℝ) - s.card) * ((m : ℝ)+1-s.card) := by
      rcases hcases with h | h
      · have hR : (s.card : ℝ) ≤ m := by exact_mod_cast h
        exact mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (hR.trans (le_add_of_nonneg_right zero_le_one)))
      · have hR : (m : ℝ)+1 ≤ s.card := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr ((le_add_of_nonneg_right zero_le_one).trans hR)) (sub_nonpos.mpr hR)
    rw [hr]
    nlinarith only [hfactor]
  have upper (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
      (∑ i, c i * z i) ≤ (m : ℝ) * (m+1) := by
    calc
      (∑ i, c i * z i) ≤ ∑ i : Fin n, if 0 ≤ c i then c i else 0 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hz i).2 h
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hz i).1
      _ = ∑ i ∈ s, c i := by
        dsimp only [s]
        rw [Finset.sum_filter]
      _ = (n : ℝ) * (∑ i ∈ s, x i) - (s.card : ℝ) * X := by
        simp only [c,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      _ ≤ (s.card : ℝ) * ((n : ℝ) - s.card) := by
        calc
          _ ≤ ((n : ℝ) - s.card) * (∑ i ∈ s, x i) := by
            rw [sub_mul]
            exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsX (Nat.cast_nonneg _)) _
          _ ≤ _ := by
            rw [mul_comm (s.card : ℝ)]
            exact mul_le_mul_of_nonneg_left hsx (sub_nonneg.mpr hcardR)
      _ ≤ _ := hprod
  have hzero : (∑ i, c i) = 0 := by
    simp only [c,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,X,sub_self]
  have hlower := upper (fun i => 1 - y i) (fun i => ⟨sub_nonneg.mpr (hy i).2, sub_le_self _ (hy i).1⟩)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hzero,zero_sub] at hlower
  have habs : |(∑ i, c i * y i)| ≤ (m : ℝ) * (m+1) :=
    abs_le.mpr ⟨neg_le.mp hlower, upper y hy⟩
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hform : (∑ i, c i * y i) =
      (n : ℝ) * (∑ i, x i * y i) - X * (∑ i, y i) := by
    simp only [c,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  have heq : (1 / (n : ℝ)) * (∑ i, x i * y i) -
      ((1 / (n : ℝ)) * X) * ((1 / (n : ℝ)) * (∑ i, y i)) =
      (∑ i, c i * y i) / (n : ℝ)^2 := by
    rw [hform]
    field_simp
  rw [heq,abs_div,abs_of_pos (pow_pos hpos 2)]
  exact div_le_div_of_nonneg_right habs (pow_pos hpos 2).le

end CrowdSharp.FiniteGruss

example (x y : Fin 3 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    |(1 / (3 : ℝ)) * (∑ i, x i * y i) -
      ((1 / (3 : ℝ)) * (∑ i, x i)) * ((1 / (3 : ℝ)) * (∑ i, y i))| ≤ 2/9 := by
  have h := CrowdSharp.FiniteGruss.odd_covariance (n := 3) (m := 1) (by decide) x y hx hy
  norm_num at h ⊢
  exact h

/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-discrete-gruss-odd-n43/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-discrete-gruss-odd-n43` — Classical Analysis · Discrete Grüss & Chebyshev Inequalities):
    Biernacki–Pidek–Ryll-Nardzewski Discrete Grüss Covariance Constant on Odd Sample Size n = 43.
    Biernacki, Pidek, and Ryll-Nardzewski's (1950) exact odd-sample discrete Grüss constant ⌊n/2⌋⌈n/2⌉/n² = 21·22/43² = 462/1849 at n = 43, strictly improving Grüss's continuous constant 1/4 by 1/(4·43²). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x y : Fin 43 → ℝ),
    (∀ i : Fin 43, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ y i ∧ y i ≤ 1) →
    |(1 / (43 : ℝ)) * (∑ i : Fin 43, x i * y i) -
      ((1 / (43 : ℝ)) * (∑ i : Fin 43, x i)) * ((1 / (43 : ℝ)) * (∑ i : Fin 43, y i))| ≤ C

theorem target_bound : target_pred (462/1849) := by
  refine ⟨by norm_num, ?_⟩
  intro x y h
  have hsharp := CrowdSharp.FiniteGruss.odd_covariance (n := 43) (m := 21) (by decide) x y
    (fun i => ⟨(h i).1,(h i).2.1⟩) (fun i => (h i).2.2)
  norm_num at hsharp ⊢
  exact hsharp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
