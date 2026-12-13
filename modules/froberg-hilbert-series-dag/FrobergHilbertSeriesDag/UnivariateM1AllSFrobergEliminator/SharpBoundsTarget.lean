import FrobergHilbertSeriesDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FrobergHilbertSeriesDag.UnivariateM1AllSFrobergEliminator

open Specs MvPolynomial

private theorem homogeneous_fin_one {g : MvPolynomial (Fin 1) ℝ} {k : ℕ}
    (hg : g.IsHomogeneous k) :
    g = (X 0 : MvPolynomial (Fin 1) ℝ) ^ k *
      C (g.coeff (Finsupp.single 0 k)) := by
  rw [X_pow_eq_monomial, mul_comm, C_mul_monomial, mul_one]
  ext a
  by_cases ha : Finsupp.single (0 : Fin 1) k = a
  · subst a
    simp
  · have hdeg : a.degree ≠ k := by
      intro hk
      apply ha
      have h0 : a 0 = k := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_one] using hk
      apply Finsupp.ext
      intro i
      rw [Subsingleton.elim i 0, Finsupp.single_eq_same, h0]
    rw [hg.coeff_eq_zero hdeg, coeff_monomial]
    simp [ha]

theorem m1_univariate_froberg_ok : UnivariateM1AllSFrobergEliminatorSpec := by
  classical
  intro s d hd
  refine ⟨fun i => X 0 ^ d i, fun i => ⟨isHomogeneous_X_pow _ _, pow_ne_zero _ (X_ne_zero _)⟩, ?_⟩
  intro k
  dsimp
  intro hcoeff g hg
  have hi : ∃ i, d i ≤ k := by
    by_contra! h
    have hz (S : Finset (Fin s)) (hne : S ≠ ∅) : ¬ (∑ i ∈ S, d i) ≤ k := by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact not_le_of_gt ((h i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hi))
    have he :
        (∑ S : Finset (Fin s),
          if (∑ i ∈ S, d i) ≤ k then (-1 : ℤ) ^ S.card *
            (Nat.choose (k - ∑ i ∈ S, d i) 0 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single (∅ : Finset (Fin s))]
      · simp
      · intro S _ hS
        rw [ite_eq_right (hz S hS)]
      · simp
    rw [he] at hcoeff
    omega
  obtain ⟨i, hi⟩ := hi
  let q : Fin s → MvPolynomial (Fin 1) ℝ := fun j =>
    if j = i then X 0 ^ (k - d i) * C (g.coeff (Finsupp.single 0 k)) else 0
  refine ⟨q, ?_⟩
  rw [Finset.sum_eq_single i]
  · simp only [q, ite_true, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
    exact homogeneous_fin_one hg
  · intro j _ hj
    simp [q, hj]
  · simp

#print axioms m1_univariate_froberg_ok

end FrobergHilbertSeriesDag.UnivariateM1AllSFrobergEliminator
