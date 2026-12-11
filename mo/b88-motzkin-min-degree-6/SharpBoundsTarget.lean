import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimum degree of a nonnegative non-SOS bivariate polynomial (Hilbert 1888): `6 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (P : MvPolynomial (Fin 2) ℝ),
    (P.totalDegree : ℝ) ≤ C ∧
    (∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x P) ∧
    ¬ ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin 2) ℝ), P = ∑ i : Fin m, (Q i) ^ 2

end SharpBounds

namespace SharpBounds

open MvPolynomial Finsupp MonomialOrder
open scoped MonomialOrder

/-- If the sum of real polynomial squares has total degree at most 2d, every summand
has total degree at most d. The largest graded-lexicographic square term cannot cancel. -/
private theorem squareSummandDegree {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {m d : ℕ} {P : MvPolynomial σ ℝ} {Q : Fin m → MvPolynomial σ ℝ}
    (hP : P = ∑ j, Q j ^ 2) (hD : P.totalDegree ≤ 2*d) (j : Fin m) :
    (Q j).totalDegree ≤ d := by
  classical
  let o : MonomialOrder σ := degLex
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin m => o.toSyn (o.degree (Q k))) ⟨j, Finset.mem_univ j⟩
  let e := o.degree (Q i)
  have hd (k : Fin m) : o.degree (Q k) ≼[o] e := hmax k (Finset.mem_univ k)
  have hind : (Q j).totalDegree ≤ (Q i).totalDegree :=
    MvPolynomial.degLex_totalDegree_monotone (hd j)
  by_cases hz : Q i = 0
  · simp [hz] at hind
    omega
  have hc (k : Fin m) : 0 ≤ (Q k ^ 2).coeff (e+e) := by
    by_cases he : o.degree (Q k) = e
    · rw [pow_two, ← he, o.coeff_mul_of_degree_add]
      exact mul_self_nonneg _
    · apply ge_of_eq
      by_cases hk : Q k = 0
      · simp [hk]
      · rw [pow_two]
        apply o.coeff_eq_zero_of_lt
        rw [o.degree_mul hk hk]
        have hl : o.toSyn (o.degree (Q k)) < o.toSyn e :=
          lt_of_le_of_ne (hd k) (fun hh => he (o.toSyn.injective hh))
        simpa only [map_add] using add_lt_add hl hl
  have hpos : 0 < (Q i ^ 2).coeff (e+e) := by
    rw [pow_two, show e = o.degree (Q i) from rfl, o.coeff_mul_of_degree_add]
    exact mul_self_pos.mpr (o.leadingCoeff_ne_zero_iff.mpr hz)
  have hcs : 0 < P.coeff (e+e) := by
    rw [hP, MvPolynomial.coeff_sum]
    exact Finset.sum_pos' (fun k _ => hc k) ⟨i, hi, hpos⟩
  have hedeg : (e+e).degree ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcs.ne')
  rw [map_add, show e.degree = (Q i).totalDegree from MvPolynomial.degree_degLexDegree] at hedeg
  omega

private theorem axisOfAntidiagonal {σ : Type*} [DecidableEq σ]
    {u v : σ →₀ ℕ} (a : σ) (k : ℕ) (h : u+v = single a k) :
    u = single a (u a) ∧ v = single a (v a) ∧ u a + v a = k := by
  have hu (b : σ) (hb : b ≠ a) : u b + v b = 0 := by
    have h' := DFunLike.congr_fun h b
    simpa [Finsupp.single_eq_of_ne hb] using h'
  refine ⟨?_,?_,?_⟩
  · ext b
    by_cases hb : b = a
    · simp [hb]
    · simp only [Finsupp.single_eq_of_ne hb]
      have := hu b hb
      omega
  · ext b
    by_cases hb : b = a
    · simp [hb]
    · simp only [Finsupp.single_eq_of_ne hb]
      have := hu b hb
      omega
  · simpa using DFunLike.congr_fun h a

private theorem axisSquareCoeff {σ : Type*} [DecidableEq σ] (a : σ) (k : ℕ)
    (Q : MvPolynomial σ ℝ) (h : ∀ t : ℕ, k < t → Q.coeff (single a t) = 0) :
    (Q ^ 2).coeff (single a (k+k)) = (Q.coeff (single a k))^2 := by
  classical
  rw [pow_two, MvPolynomial.coeff_mul, pow_two]
  refine Finset.sum_eq_single (single a k, single a k) ?_ ?_
  · rintro ⟨u,v⟩ huv hne
    have hh : u+v = single a (k+k) := Finset.mem_antidiagonal.mp huv
    obtain ⟨hu,hv,hadd⟩ := axisOfAntidiagonal a (k+k) hh
    by_cases hk : k < u a
    · have h0 : Q.coeff u = 0 := (congrArg Q.coeff hu).trans (h (u a) hk)
      simp [h0]
    by_cases hl : k < v a
    · have h0 : Q.coeff v = 0 := (congrArg Q.coeff hv).trans (h (v a) hl)
      simp [h0]
    have hua : u a = k := by omega
    have hva : v a = k := by omega
    exfalso
    apply hne
    exact Prod.ext (hu.trans (congrArg (single a) hua)) (hv.trans (congrArg (single a) hva))
  · intro hh
    exact (hh (Finset.mem_antidiagonal.mpr (by
      ext b
      by_cases hb : b = a <;> simp [hb,Finsupp.single_eq_of_ne]))).elim

private theorem squareSummandAxisZero {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {m d : ℕ} {P : MvPolynomial σ ℝ} {Q : Fin m → MvPolynomial σ ℝ} (a : σ)
    (hP : P = ∑ j, Q j ^ 2) (hD : P.totalDegree ≤ 2*d)
    (hAxis : ∀ k : ℕ, 0 < k → P.coeff (single a (k+k)) = 0)
    (k : ℕ) (hk : 0 < k) (i : Fin m) : (Q i).coeff (single a k) = 0 := by
  classical
  by_contra hn
  let S := fun k : ℕ => ∃ j : Fin m, (Q j).coeff (single a k) ≠ 0
  let t := Nat.findGreatest S d
  have hbound : ∀ l, S l → l ≤ d := by
    rintro l ⟨j,hj⟩
    have hh := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hj)
    change (single a l).degree ≤ (Q j).totalDegree at hh
    rw [Finsupp.degree_single] at hh
    exact hh.trans (squareSummandDegree hP hD j)
  have hSt : S t := Nat.findGreatest_spec (hbound k ⟨i,hn⟩) ⟨i,hn⟩
  have ht : 0 < t := hk.trans_le (Nat.le_findGreatest (hbound k ⟨i,hn⟩) ⟨i,hn⟩)
  have hzero (j : Fin m) (l : ℕ) (hl : t < l) : (Q j).coeff (single a l) = 0 := by
    by_contra h
    have hp : S l := ⟨j,h⟩
    exact (not_le_of_gt hl) (Nat.le_findGreatest (hbound l hp) hp)
  have hsum : (∑ j : Fin m, ((Q j).coeff (single a t))^2) = 0 := by
    have h := hAxis t ht
    rw [hP, MvPolynomial.coeff_sum] at h
    simpa only [axisSquareCoeff a t _ (hzero _)] using h
  obtain ⟨j,hj⟩ := hSt
  have hpos : 0 < (∑ j : Fin m, ((Q j).coeff (single a t))^2) :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  exact hpos.ne' hsum

private theorem motzkinNonneg :
    ∀ x y : ℝ, 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 1 - 3 * x ^ 2 * y ^ 2 := by
  intro x y
  let a := |x*y|
  have ha : 0 ≤ a := abs_nonneg _
  have ha2 : a^2 = x^2*y^2 := by
    dsimp [a]
    rw [sq_abs, mul_pow]
  have hxy : 2*a ≤ x^2+y^2 := by
    dsimp [a]
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hmul := mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg a)
  have hfac : 0 ≤ (a-1)^2*(2*a+1) := mul_nonneg (sq_nonneg _) (by linarith)
  calc
    _ = (x^2+y^2-2*a)*a^2 + (a-1)^2*(2*a+1) := by
      linear_combination -(x^2+y^2-3)*ha2
    _ ≥ 0 := add_nonneg hmul hfac

private noncomputable def xy (a b : ℕ) : Fin 2 →₀ ℕ := single 0 a + single 1 b

private theorem xy_eq (u : Fin 2 →₀ ℕ) : u = xy (u 0) (u 1) := by
  ext i
  fin_cases i <;> simp [xy, Finsupp.single_apply]

private theorem xy0 (a b : ℕ) : xy a b 0 = a := by simp [xy, Finsupp.single_apply]
private theorem xy1 (a b : ℕ) : xy a b 1 = b := by simp [xy, Finsupp.single_apply]

private theorem xy_pos_not_axis (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (j : Fin 2) (t : ℕ) : xy a b ≠ single j t := by
  intro h
  fin_cases j
  · have hc := DFunLike.congr_fun h (1 : Fin 2)
    simp [xy1, Finsupp.single_apply] at hc
    omega
  · have hc := DFunLike.congr_fun h (0 : Fin 2)
    simp [xy0, Finsupp.single_apply] at hc
    omega

private noncomputable def motzkin : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + 1 - C 3 * (X 0 ^ 2 * X 1 ^ 2)

private theorem motzkin_terms :
    motzkin = monomial (xy 4 2) 1 + monomial (xy 2 4) 1 + C 1 - monomial (xy 2 2) 3 := by
  simp [motzkin, xy, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial]

private theorem motzkinDegree : motzkin.totalDegree ≤ 6 := by
  rw [motzkin_terms]
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le <;> exact (totalDegree_monomial_le _ _).trans (by
        change (xy _ _).degree ≤ 6
        norm_num [xy, Finsupp.degree_single])
    · simp
  · exact (totalDegree_monomial_le _ _).trans (by
      change (xy _ _).degree ≤ 6
      norm_num [xy,Finsupp.degree_single])

private theorem motzkinAxis (a : Fin 2) (t : ℕ) (ht : 0<t) :
    motzkin.coeff (single a (t+t)) = 0 := by
  classical
  rw [motzkin_terms]
  have h : (0 : Fin 2 →₀ ℕ) ≠ single a (t+t) := by
    intro he
    have he' := DFunLike.congr_fun he a
    simp at he'
    omega
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
    MvPolynomial.coeff_monomial, if_neg h,
    if_neg (xy_pos_not_axis 4 2 (by decide) (by decide) a (t+t)),
    if_neg (xy_pos_not_axis 2 4 (by decide) (by decide) a (t+t)),
    if_neg (xy_pos_not_axis 2 2 (by decide) (by decide) a (t+t)), add_zero, sub_zero]

private theorem coeffSquareMiddle (Q : MvPolynomial (Fin 2) ℝ)
    (hQ : Q.totalDegree ≤ 3)
    (hAxis : ∀ a : Fin 2, ∀ k : ℕ, 0<k → Q.coeff (single a k) = 0) :
    (Q ^ 2).coeff (xy 2 2) = (Q.coeff (xy 1 1))^2 := by
  classical
  have hhigh : Q.coeff (xy 2 2) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change Q.totalDegree < (xy 2 2).degree
    have hh : (xy 2 2).degree = 4 := by norm_num [xy,Finsupp.degree_single]
    omega
  have hpos (u : Fin 2 →₀ ℕ) (hu : Q.coeff u ≠ 0) :
      u = 0 ∨ 0 < u 0 ∧ 0 < u 1 := by
    have hu' := xy_eq u
    rcases Nat.eq_zero_or_pos (u 0) with h0 | h0
    · rcases Nat.eq_zero_or_pos (u 1) with h1 | h1
      · left
        simpa [xy,h0,h1] using hu'
      · exfalso
        apply hu
        have : u = single 1 (u 1) := by simpa [xy,h0] using hu'
        exact (congrArg Q.coeff this).trans (hAxis 1 _ h1)
    · rcases Nat.eq_zero_or_pos (u 1) with h1 | h1
      · exfalso
        apply hu
        have : u = single 0 (u 0) := by simpa [xy,h1] using hu'
        exact (congrArg Q.coeff this).trans (hAxis 0 _ h0)
      · exact Or.inr ⟨h0,h1⟩
  rw [pow_two, coeff_mul, pow_two]
  refine Finset.sum_eq_single (xy 1 1,xy 1 1) ?_ ?_
  · rintro ⟨u,v⟩ huv hne
    by_contra hprod
    have hs := Finset.mem_antidiagonal.mp huv
    have hu := hpos u (left_ne_zero_of_mul hprod)
    have hv := hpos v (right_ne_zero_of_mul hprod)
    rcases hu with hu | ⟨hu0,hu1⟩
    · simp only [hu,zero_add] at hs
      exact (right_ne_zero_of_mul hprod) ((congrArg Q.coeff hs).trans hhigh)
    rcases hv with hv | ⟨hv0,hv1⟩
    · simp only [hv,add_zero] at hs
      exact (left_ne_zero_of_mul hprod) ((congrArg Q.coeff hs).trans hhigh)
    have h0 : u 0+v 0 = 2 := by simpa only [Finsupp.add_apply,xy0] using DFunLike.congr_fun hs (0:Fin 2)
    have h1 : u 1+v 1 = 2 := by simpa only [Finsupp.add_apply,xy1] using DFunLike.congr_fun hs (1:Fin 2)
    exact hne (Prod.ext (by simpa only [show u 0 = 1 by omega, show u 1 = 1 by omega] using xy_eq u)
      (by simpa only [show v 0 = 1 by omega, show v 1 = 1 by omega] using xy_eq v))
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr (by
      ext i
      fin_cases i <;> simp [xy0,xy1]))).elim

private theorem motzkinNotSOS :
    ¬ ∃ m : ℕ, ∃ Q : Fin m → MvPolynomial (Fin 2) ℝ, motzkin = ∑ i, Q i^2 := by
  rintro ⟨m,Q,h⟩
  have hneg : motzkin.coeff (xy 2 2) = -3 := by
    classical
    rw [motzkin_terms]
    have h₁ : xy 4 2 ≠ xy 2 2 := by
      intro he
      have := DFunLike.congr_fun he (0:Fin 2)
      norm_num [xy0] at this
    have h₂ : xy 2 4 ≠ xy 2 2 := by
      intro he
      have := DFunLike.congr_fun he (1:Fin 2)
      norm_num [xy1] at this
    have h₃ : (0 : Fin 2 →₀ ℕ) ≠ xy 2 2 := by
      intro he
      have := DFunLike.congr_fun he (0:Fin 2)
      norm_num [xy0] at this
    simp [h₁,h₂,h₃, MvPolynomial.coeff_one]
  have hbound (i : Fin m) : (Q i).totalDegree ≤ 3 := squareSummandDegree h motzkinDegree i
  have ha (i : Fin m) (a : Fin 2) (k : ℕ) (hk : 0<k) :
      (Q i).coeff (single a k) = 0 :=
    squareSummandAxisZero (d := 3) a h motzkinDegree (motzkinAxis a) k hk i
  have hn : 0 ≤ (∑ i : Fin m, ((Q i).coeff (xy 1 1))^2) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [h,coeff_sum] at hneg
  have hcoeff (i : Fin m) := coeffSquareMiddle (Q i) (hbound i) (ha i)
  simp only [hcoeff] at hneg
  linarith

theorem target_bound : target_pred (6 : ℝ) := by
  refine ⟨motzkin, by exact_mod_cast motzkinDegree, ?_, motzkinNotSOS⟩
  intro z
  simpa [motzkin, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using motzkinNonneg (z 0) (z 1)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
