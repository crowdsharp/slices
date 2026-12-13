import FrobergHilbertSeriesDag.Specs
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Finsupp.Order

open scoped Classical

namespace FrobergHilbertSeriesDag.RegularSequencePurePowersSLeMEliminator


open PowerSeries

private noncomputable def geometric (d : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range d, X ^ j

private theorem geometric_factor (d : ℕ) :
    (1 - X ^ d) * (invOneSubPow ℤ 1).val = geometric d := by
  have h := geom_sum_mul (X : PowerSeries ℤ) d
  change geometric d * (X - 1) = X ^ d - 1 at h
  have h' : geometric d * (1 - X) = 1 - X ^ d := by
    rw [show (1 - X : PowerSeries ℤ) = -(X - 1) by ring, mul_neg, h]
    ring
  have hInv : (1 - X : PowerSeries ℤ) * (invOneSubPow ℤ 1).val = 1 := by
    simpa only [invOneSubPow_inv_eq_one_sub_pow, pow_one] using (invOneSubPow ℤ 1).inv_val
  rw [← h', mul_assoc, hInv, mul_one]

private theorem geometric_coeff_mul (d k : ℕ) (p : PowerSeries ℤ) :
    coeff k (geometric d * p) =
      ∑ j ∈ Finset.range d, if j ≤ k then coeff (k - j) p else 0 := by
  simp only [geometric, Finset.sum_mul, map_sum, coeff_X_pow_mul']

private theorem geometric_coeffs {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (S : Finset ι)
    (hd : ∀ i ∈ S, 0 < d i) :
    (∀ k : ℕ, 0 ≤ coeff k (∏ i ∈ S, geometric (d i))) ∧
    (∀ k : ℕ, k ≤ ∑ i ∈ S, (d i - 1) → 0 < coeff k (∏ i ∈ S, geometric (d i))) := by
  induction S using Finset.induction_on with
  | empty =>
    constructor
    · intro k
      by_cases h : k = 0 <;> simp [coeff_one, h]
    · simp [coeff_one]
  | insert i S hi ih =>
    have hd' := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i S)
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    constructor
    · intro k
      rw [geometric_coeff_mul]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [hd'.1])
    · intro k hk
      let j := min k (d i - 1)
      have hj : j ∈ Finset.range (d i) := Finset.mem_range.mpr (by
        have hj := min_le_right k (d i - 1)
        omega)
      have hjk : j ≤ k := min_le_left _ _
      have hks : k - j ≤ ∑ l ∈ S, (d l - 1) := by dsimp [j]; omega
      rw [geometric_coeff_mul]
      exact (show 0 < (if j ≤ k then coeff (k - j) (∏ a ∈ S, geometric (d a)) else 0) by
        rw [ite_eq_left hjk]; exact hd'.2 _ hks).trans_le
        (Finset.single_le_sum (f := fun l => if l ≤ k then
          coeff (k - l) (∏ a ∈ S, geometric (d a)) else 0)
          (fun l _ => by split_ifs <;> simp [hd'.1]) hj)

private theorem geometric_cancellation (m s : ℕ) (d : Fin s → ℕ) (hs : s ≤ m) :
    (∏ i, (1 - X ^ (d i) : PowerSeries ℤ)) * (invOneSubPow ℤ m).val =
      (∏ i, geometric (d i)) * (invOneSubPow ℤ (m - s)).val := by
  have hPow (a : ℕ) : (invOneSubPow ℤ a).val = (invOneSubPow ℤ 1).val ^ a := by
    induction a with
    | zero => simp [invOneSubPow_zero]
    | succ a ih => rw [invOneSubPow_add, Units.val_mul, ih, pow_succ]
  have hA : (invOneSubPow ℤ m).val =
      (invOneSubPow ℤ s).val * (invOneSubPow ℤ (m - s)).val := by
    rw [← Units.val_mul, ← invOneSubPow_add, Nat.add_sub_of_le hs]
  rw [hA, ← mul_assoc]
  congr 1
  rw [hPow]
  have hp : (invOneSubPow ℤ 1).val ^ s = ∏ _ : Fin s, (invOneSubPow ℤ 1).val := by simp
  rw [hp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => geometric_factor (d i))

private theorem coeff_expected (m s k : ℕ) (d : Fin s → ℕ) (hm : 0 < m) :
    (∑ S : Finset (Fin s),
      if (∑ i ∈ S, d i) ≤ k then (-1 : ℤ) ^ S.card *
        (Nat.choose (k - (∑ i ∈ S, d i) + m - 1) (m - 1) : ℤ) else 0) =
    coeff k ((∏ i, (1 - X ^ (d i) : PowerSeries ℤ)) * (invOneSubPow ℤ m).val) := by
  have hExp : (∏ i, (1 - X ^ (d i) : PowerSeries ℤ)) =
      ∑ S : Finset (Fin s), C ((-1 : ℤ) ^ S.card) * X ^ (∑ i ∈ S, d i) := by
    rw [show (∏ i, (1 - X ^ (d i) : PowerSeries ℤ)) =
        ∏ i, (-X ^ (d i) + 1 : PowerSeries ℤ) by congr 1; funext i; ring,
      Fintype.prod_add]
    simp only [Finset.prod_const_one, mul_one]
    apply Finset.sum_congr rfl
    intro S _
    calc
      _ = ∏ i ∈ S, C (-1 : ℤ) * (X : PowerSeries ℤ) ^ (d i) := by simp
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← map_pow]
  rw [hExp, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ m hm]
  have he : m - 1 + (k - ∑ i ∈ S, d i) = k - (∑ i ∈ S, d i) + m - 1 := by omega
  simp [he, mul_ite]

private theorem degree_exceeds_box (m s k : ℕ) (d : Fin s → ℕ)
    (_hm : 0 < m) (hs : s ≤ m) (hd : ∀ i, 0 < d i)
    (h : coeff k ((∏ i, (1 - X ^ (d i) : PowerSeries ℤ)) * (invOneSubPow ℤ m).val) ≤ 0) :
    m = s ∧ (∑ i, (d i - 1)) < k := by
  have hG := geometric_coeffs d Finset.univ (fun i _ => hd i)
  rw [geometric_cancellation m s d hs] at h
  have hEq : m = s := by
    by_contra! hne
    have hpos : 0 < m - s := by omega
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ _ hpos, coeff_mul] at h
    have hAll (p : ℕ × ℕ) : 0 ≤
        coeff p.1 (∏ i, geometric (d i)) *
          coeff p.2 (PowerSeries.mk fun n => (Nat.choose (m - s - 1 + n) (m - s - 1) : ℤ)) := by
      exact mul_nonneg (hG.1 _) (by simp)
    have hSingle := Finset.single_le_sum (f := fun p : ℕ × ℕ =>
      coeff p.1 (∏ i, geometric (d i)) *
        coeff p.2 (PowerSeries.mk fun n => (Nat.choose (m - s - 1 + n) (m - s - 1) : ℤ)))
      (fun p _ => hAll p) (show (0,k) ∈ Finset.antidiagonal k from Finset.mem_antidiagonal.mpr (zero_add k))
    have hVal : 0 < coeff 0 (∏ i, geometric (d i)) *
        (Nat.choose (m - s - 1 + k) (m - s - 1) : ℤ) := by
      apply mul_pos (hG.2 _ (Nat.zero_le _))
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    simp only [coeff_mk] at hSingle
    exact (not_le_of_gt (hVal.trans_le hSingle)) (by simpa only [coeff_mk] using h)
  refine ⟨hEq, ?_⟩
  rw [hEq, Nat.sub_self, invOneSubPow_zero, Units.val_one, mul_one] at h
  exact lt_of_not_ge (fun hk => (not_le_of_gt (hG.2 k hk)) h)

theorem s_le_m_pure_powers_froberg_ok : FrobergHilbertSeriesDag.Specs.RegularSequencePurePowersSLeMEliminatorSpec := by
  classical
  intro m s d hm hs hd
  let f (i : Fin s) : MvPolynomial (Fin m) ℝ := MvPolynomial.X (Fin.castLE hs i) ^ (d i)
  refine ⟨f, ?_, ?_⟩
  · intro i
    exact ⟨by simpa using (MvPolynomial.isHomogeneous_X ℝ (Fin.castLE hs i)).pow (d i),
      pow_ne_zero _ (MvPolynomial.X_ne_zero _)⟩
  intro k expected hExpected g hg
  dsimp only [expected] at hExpected
  rw [coeff_expected m s k d hm] at hExpected
  obtain ⟨he, hk⟩ := degree_exceeds_box m s k d hm hs hd hExpected
  subst m
  have hfi (i : Fin s) : f i = MvPolynomial.X i ^ (d i) := rfl
  let I : Ideal (MvPolynomial (Fin s) ℝ) := Ideal.span (Set.range f)
  have hMem : g ∈ I := by
    rw [g.as_sum]
    apply Ideal.sum_mem
    intro p hp
    have hpDeg : ∑ i : Fin s, p i = k := by
      rw [hg.degree_eq_sum_deg_support hp]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      exact fun i _ hi => Finsupp.notMem_support_iff.mp hi
    have hi : ∃ i, d i ≤ p i := by
      by_contra! hn
      have hle : (∑ i : Fin s, p i) ≤ ∑ i, (d i - 1) :=
        Finset.sum_le_sum (fun i _ => by have := hn i; omega)
      omega
    obtain ⟨i, hi⟩ := hi
    have hsl : Finsupp.single i (d i) ≤ p := Finsupp.single_le_iff.mpr hi
    have hfac : MvPolynomial.monomial p (g.coeff p) =
        MvPolynomial.monomial (p - Finsupp.single i (d i)) (g.coeff p) * f i := by
      rw [hfi, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one, tsub_add_cancel_of_le hsl]
    rw [hfac]
    exact I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hMem
  exact ⟨q, by simpa [mul_comm] using hq.symm⟩

end FrobergHilbertSeriesDag.RegularSequencePurePowersSLeMEliminator
