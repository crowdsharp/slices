import FrobergHilbertSeriesDag.Specs
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

open scoped Classical

namespace FrobergHilbertSeriesDag.AllLinearDegreesOneFrobergEliminator


open PowerSeries

private theorem coeff_linear (m s k : ℕ) (hm : 0 < m) :
    (∑ S : Finset (Fin s),
      if S.card ≤ k then (-1 : ℤ) ^ S.card * (Nat.choose (k - S.card + m - 1) (m - 1) : ℤ)
      else 0) =
    coeff k ((1 - X) ^ s * (invOneSubPow ℤ m).val) := by
  have hExp : (1 - X : PowerSeries ℤ) ^ s =
      ∑ S : Finset (Fin s), (-X : PowerSeries ℤ) ^ S.card := by
    simpa [Finset.prod_const, sub_eq_add_neg, add_comm] using
      (Fintype.prod_add (fun _ : Fin s => (-X : PowerSeries ℤ)) (fun _ => 1))
  rw [hExp, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro S _
  have hp : (-X : PowerSeries ℤ) ^ S.card = C ((-1 : ℤ) ^ S.card) * X ^ S.card := by
    rw [map_pow, ← mul_pow]
    simp
  rw [hp, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ m hm]
  have he : m - 1 + (k - S.card) = k - S.card + m - 1 := by omega
  simp [he, mul_ite]

theorem all_deg1_linear_froberg_ok : FrobergHilbertSeriesDag.Specs.AllLinearDegreesOneFrobergEliminatorSpec := by
  classical
  intro m s d hm hd
  let v (i : Fin s) : Fin m := if h : (i : ℕ) < m then ⟨i, h⟩ else ⟨0, hm⟩
  refine ⟨fun i => MvPolynomial.X (v i), ?_, ?_⟩
  · intro i
    rw [hd]
    exact ⟨MvPolynomial.isHomogeneous_X _ _, MvPolynomial.X_ne_zero _⟩
  intro k expected hExpected g hg
  dsimp only [expected] at hExpected
  simp only [hd, Finset.sum_const, nsmul_eq_mul, mul_one] at hExpected
  change (∑ S : Finset (Fin s), if S.card ≤ k then
    (-1 : ℤ) ^ S.card * (Nat.choose (k - S.card + m - 1) (m - 1) : ℤ) else 0) ≤ 0 at hExpected
  rw [coeff_linear m s k hm] at hExpected
  have hsm : m ≤ s := by
    by_contra hn
    have hpos : 0 < m - s := by omega
    rw [show m = (m - s) + s by omega,
      one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val,
      invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ _ hpos, coeff_mk] at hExpected
    have hp := Nat.choose_pos (show m - s - 1 ≤ m - s - 1 + k by omega)
    exact (not_le_of_gt (by exact_mod_cast hp)) hExpected
  have hk : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    rw [hk0, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_sub, map_one, constantCoeff_X,
      sub_zero, one_pow, one_mul,
      invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ _ hm, constantCoeff_mk, add_zero,
      Nat.choose_self] at hExpected
    norm_num at hExpected
  let q (i : Fin s) := if h : (i : ℕ) < m then
    (↑k : ℝ)⁻¹ • MvPolynomial.pderiv ⟨i, h⟩ g else 0
  let e : Fin m ↪ Fin s := Fin.castLEEmb hsm
  refine ⟨q, ?_⟩
  have hsum : (∑ i : Fin s, MvPolynomial.X (v i) * q i) =
      ∑ j : Fin m, MvPolynomial.X j * ((↑k : ℝ)⁻¹ • MvPolynomial.pderiv j g) := by
    calc
      _ = ∑ i ∈ Finset.univ.map e, MvPolynomial.X (v i) * q i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hn : ¬(i : ℕ) < m := by
          intro ht
          exact hi (Finset.mem_map.mpr ⟨⟨i, ht⟩, Finset.mem_univ _, by ext; rfl⟩)
        simp [q, hn]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j _
        have ht : (e j : ℕ) < m := j.isLt
        have he : (⟨(e j : ℕ), ht⟩ : Fin m) = j := by ext; rfl
        simp [v, q, ht, he]
  rw [hsum]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp_rw [mul_smul_comm, ← Finset.smul_sum]
  rw [hg.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hkR, one_smul]
end FrobergHilbertSeriesDag.AllLinearDegreesOneFrobergEliminator
