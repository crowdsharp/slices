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

/-- Minimum degree of a nonnegative non-SOS polynomial in 3 inhomogeneous variables: `4 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (P : MvPolynomial (Fin 3) ℝ),
    (P.totalDegree : ℝ) ≤ C ∧
    (∀ x : Fin 3 → ℝ, 0 ≤ MvPolynomial.eval x P) ∧
    ¬ ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin 3) ℝ), P = ∑ i : Fin m, (Q i) ^ 2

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

private noncomputable def xyz (a b c : ℕ) : Fin 3 →₀ ℕ :=
  single 0 a + single 1 b + single 2 c

private theorem xyz0 (a b c : ℕ) : xyz a b c 0 = a := by simp [xyz,Finsupp.single_apply]
private theorem xyz1 (a b c : ℕ) : xyz a b c 1 = b := by simp [xyz,Finsupp.single_apply]
private theorem xyz2 (a b c : ℕ) : xyz a b c 2 = c := by simp [xyz,Finsupp.single_apply]

private theorem xyzDegree (a b c : ℕ) : (xyz a b c).degree = a+b+c := by
  simp only [xyz,map_add,Finsupp.degree_single]

private theorem multiNotAxis {e : Fin 3 →₀ ℕ} {i j : Fin 3} (hij : i ≠ j)
    (hi : 0<e i) (hj : 0<e j) (s : Fin 3) (k : ℕ) : e ≠ single s k := by
  intro h
  by_cases hz : i = s
  · have hp : j ≠ s := fun hh => hij (hz.trans hh.symm)
    exact hj.ne' ((DFunLike.congr_fun h j).trans (Finsupp.single_eq_of_ne hp))
  · exact hi.ne' ((DFunLike.congr_fun h i).trans (Finsupp.single_eq_of_ne hz))

private noncomputable def choiLam : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + 1 -
    C 4 * (X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 1)

private theorem choiLam_terms :
    choiLam = monomial (xyz 2 2 0) 1 + monomial (xyz 0 2 2) 1 +
      monomial (xyz 2 0 2) 1 + C 1 - monomial (xyz 1 1 1) 4 := by
  simp only [choiLam,xyz,X_pow_eq_monomial,monomial_mul_monomial,C_mul_monomial,
    Finsupp.single_zero,zero_add,add_zero,one_mul,mul_one,MvPolynomial.C_1]

private theorem choiLamDegree : choiLam.totalDegree ≤ 4 := by
  rw [choiLam_terms]
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_add _ _).trans
        apply max_le <;> exact (totalDegree_monomial_le _ _).trans (by
          change (xyz _ _ _).degree ≤ 4
          norm_num [xyzDegree])
      · exact (totalDegree_monomial_le _ _).trans (by
          change (xyz _ _ _).degree ≤ 4
          norm_num [xyzDegree])
    · simp
  · exact (totalDegree_monomial_le _ _).trans (by
      change (xyz _ _ _).degree ≤ 4
      norm_num [xyzDegree])

private theorem choiLamAxis (s : Fin 3) (k : ℕ) (hk : 0<k) :
    choiLam.coeff (single s (k+k)) = 0 := by
  classical
  have h₁ := multiNotAxis (e := xyz 2 2 0) (i := 0) (j := 1)
    (by decide) (by simp [xyz0]) (by simp [xyz1]) s (k+k)
  have h₂ := multiNotAxis (e := xyz 0 2 2) (i := 1) (j := 2)
    (by decide) (by simp [xyz1]) (by simp [xyz2]) s (k+k)
  have h₃ := multiNotAxis (e := xyz 2 0 2) (i := 0) (j := 2)
    (by decide) (by simp [xyz0]) (by simp [xyz2]) s (k+k)
  have h₄ := multiNotAxis (e := xyz 1 1 1) (i := 0) (j := 1)
    (by decide) (by simp [xyz0]) (by simp [xyz1]) s (k+k)
  have h₅ : (0 : Fin 3 →₀ ℕ) ≠ single s (k+k) := by
    intro he
    have he' := DFunLike.congr_fun he s
    simp at he'
    omega
  rw [choiLam_terms]
  simp only [MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_C,
    MvPolynomial.coeff_monomial,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,if_neg h₅,add_zero,sub_zero]

private theorem lowDegreeSupport (Q : MvPolynomial (Fin 3) ℝ)
    (ha : ∀ s : Fin 3, Q.coeff (single s 1) = 0)
    {e : Fin 3 →₀ ℕ} (he : Q.coeff e ≠ 0) (h : e.degree ≤ 1) : e = 0 := by
  have hd : e.degree = e 0 + e 1 + e 2 := by
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
  have hcases : e.degree = 0 ∨ e 0 = 1 ∨ e 1 = 1 ∨ e 2 = 1 := by omega
  rcases hcases with hz|hz|hz|hz
  · exact (Finsupp.degree_eq_zero_iff e).mp hz
  · have hu : e = single 0 1 := by
      have h1 : e 1 = 0 := by omega
      have h2 : e 2 = 0 := by omega
      ext i
      fin_cases i <;> simp [Finsupp.single_apply,hz,h1,h2]
    exact (he ((congrArg Q.coeff hu).trans (ha 0))).elim
  · have hu : e = single 1 1 := by
      have h0 : e 0 = 0 := by omega
      have h2 : e 2 = 0 := by omega
      ext i
      fin_cases i <;> simp [Finsupp.single_apply,hz,h0,h2]
    exact (he ((congrArg Q.coeff hu).trans (ha 1))).elim
  · have hu : e = single 2 1 := by
      have h0 : e 0 = 0 := by omega
      have h1 : e 1 = 0 := by omega
      ext i
      fin_cases i <;> simp [Finsupp.single_apply,hz,h0,h1]
    exact (he ((congrArg Q.coeff hu).trans (ha 2))).elim

private theorem squareCoeffXYZ (Q : MvPolynomial (Fin 3) ℝ)
    (hQ : Q.totalDegree ≤ 2) (ha : ∀ s : Fin 3, Q.coeff (single s 1) = 0) :
    (Q^2).coeff (xyz 1 1 1) = 0 := by
  classical
  rw [pow_two,coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨u,v⟩ huv
  by_contra hprod
  have hu : Q.coeff u ≠ 0 := left_ne_zero_of_mul hprod
  have hv : Q.coeff v ≠ 0 := right_ne_zero_of_mul hprod
  have huD : u.degree ≤ Q.totalDegree := le_totalDegree (MvPolynomial.mem_support_iff.mpr hu)
  have hvD : v.degree ≤ Q.totalDegree := le_totalDegree (MvPolynomial.mem_support_iff.mpr hv)
  have hsum := congrArg (Finsupp.degree (σ:=Fin 3) (R:=ℕ)) (Finset.mem_antidiagonal.mp huv)
  change (u+v).degree = (xyz 1 1 1).degree at hsum
  norm_num [map_add,xyzDegree] at hsum
  rcases le_or_gt u.degree 1 with hU|hU
  · rw [lowDegreeSupport Q ha hu hU, map_zero] at hsum
    omega
  · have hV : v.degree ≤ 1 := by omega
    rw [lowDegreeSupport Q ha hv hV, map_zero] at hsum
    omega

private theorem choiLamNotSOS :
    ¬ ∃ m : ℕ, ∃ Q : Fin m → MvPolynomial (Fin 3) ℝ, choiLam = ∑ i, Q i^2 := by
  classical
  rintro ⟨m,Q,h⟩
  have hneg : choiLam.coeff (xyz 1 1 1) = -4 := by
    rw [choiLam_terms]
    have h₁ : xyz 2 2 0 ≠ xyz 1 1 1 := by
      intro he
      have := DFunLike.congr_fun he (0:Fin 3)
      norm_num [xyz0] at this
    have h₂ : xyz 0 2 2 ≠ xyz 1 1 1 := by
      intro he
      have := DFunLike.congr_fun he (0:Fin 3)
      norm_num [xyz0] at this
    have h₃ : xyz 2 0 2 ≠ xyz 1 1 1 := by
      intro he
      have := DFunLike.congr_fun he (0:Fin 3)
      norm_num [xyz0] at this
    have h₄ : (0 : Fin 3 →₀ ℕ) ≠ xyz 1 1 1 := by
      intro he
      have := DFunLike.congr_fun he (0:Fin 3)
      norm_num [xyz0] at this
    simp [h₁,h₂,h₃,h₄,MvPolynomial.coeff_one]
  have hcoeff (i : Fin m) : (Q i^2).coeff (xyz 1 1 1)=0 :=
    squareCoeffXYZ (Q i) (squareSummandDegree h choiLamDegree i)
      (fun s => squareSummandAxisZero (d := 2) s h choiLamDegree (choiLamAxis s) 1 Nat.one_pos i)
  rw [h,coeff_sum] at hneg
  simp [hcoeff] at hneg

private theorem choiLamNonneg (x y z : ℝ) :
    0 ≤ x^2*y^2+y^2*z^2+x^2*z^2+1-4*(x*y*z) := by
  let a := |y*z|
  have ha : 0≤a := abs_nonneg _
  have ha2 : a^2 = y^2*z^2 := by dsimp [a]; rw [sq_abs,mul_pow]
  have hyz : 2*a ≤ y^2+z^2 := by
    dsimp [a]
    rw [abs_mul]
    nlinarith only [sq_nonneg (|y|-|z|),sq_abs y,sq_abs z]
  have hm := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hyz)
  have hn := sq_nonneg (a-1)
  have hs := mul_nonneg (show 0≤2*a by positivity) (sq_nonneg (|x|-1))
  have hp : x*y*z ≤ |x| * a := by
    rw [← abs_mul,←mul_assoc]
    exact le_abs_self _
  calc
    _ = x^2*(y^2+z^2-2*a) + (a-1)^2 + 2*a*(|x|-1)^2 + 4*(|x| * a-x*y*z) := by
      linear_combination -ha2 - (2*a)*sq_abs x
    _ ≥ 0 := add_nonneg (add_nonneg (add_nonneg hm hn) hs) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp))

theorem target_bound : target_pred (4 : ℝ) := by
  refine ⟨choiLam, by exact_mod_cast choiLamDegree, ?_, choiLamNotSOS⟩
  intro f
  simpa [choiLam] using choiLamNonneg (f 0) (f 1) (f 2)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
