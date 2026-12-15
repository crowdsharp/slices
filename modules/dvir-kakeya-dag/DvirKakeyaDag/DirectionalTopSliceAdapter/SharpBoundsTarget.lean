import DvirKakeyaDag.Specs
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.ZMod

open scoped BigOperators

namespace DvirKakeyaDag.DirectionalTopSliceAdapter
open DvirKakeyaDag.Specs
open Polynomial

private theorem coeff_mul_bound {F : Type*} [Semiring F] {p q : Polynomial F} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  by_cases hpa : p.natDegree = a
  · by_cases hqb : q.natDegree = b
    · rw [← hpa, ← hqb, Polynomial.coeff_mul_degree_add_degree]
      rfl
    · have hl := lt_of_le_of_ne hq hqb
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl, mul_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_mul_le.trans_lt) (by omega))
  · have hl := lt_of_le_of_ne hp hpa
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl, zero_mul]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_mul_le.trans_lt) (by omega))

private theorem affine_degree {F : Type*} [Semiring F] [Nontrivial F] (a v : F) :
    (C a + C v * X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)

private theorem affine_pow {F : Type*} [Semiring F] [Nontrivial F] (a v : F) (k : ℕ) :
    ((C a + C v * X) ^ k).coeff k = v ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : ((C a + C v * X) ^ k).natDegree ≤ k := by
      simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le k (affine_degree a v)
    rw [pow_succ, coeff_mul_bound hd (affine_degree a v), ih, pow_succ]
    simp [Polynomial.coeff_C_mul_X]

private theorem prod_degree {F ι : Type*} [CommSemiring F] (s : Finset ι)
    (f : ι → Polynomial F) (d : ι → ℕ) (hd : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
  (Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum fun i _ => hd i)

private theorem prod_top {F ι : Type*} [CommSemiring F] (s : Finset ι)
    (f : ι → Polynomial F) (d : ι → ℕ) (hd : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_mul_bound (hd i) (prod_degree s f d hd), ih]

private theorem mem_box {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialBox n d ↔ (∑ i, α i) ≤ d := by
  simp only [monomialBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
  have hi : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

private theorem mem_slice {n m : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialSlice n m ↔ (∑ i, α i) = m := by
  simp only [monomialSlice, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
  have hi : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

private theorem direction_vanish {q n m : ℕ} [Fact (Nat.Prime q)] (hm : m ≤ q - 1)
    (c : (Fin n → ℕ) → ZMod q) (a v : Fin n → ZMod q)
    (hline : ∀ t : ZMod q, evalPoly q n (q - 1) c (fun i => a i + t * v i) = 0)
    (hcut : ∀ α ∈ monomialBox n (q - 1), m < (∑ i : Fin n, α i) → c α = 0) :
    evalSlice q n m c v = 0 := by
  classical
  let f (α : Fin n → ℕ) (i : Fin n) : Polynomial (ZMod q) := (C (a i) + C (v i) * X) ^ α i
  have hf (α : Fin n → ℕ) (i : Fin n) : (f α i).natDegree ≤ α i := by
    simpa only [f, mul_one] using Polynomial.natDegree_pow_le_of_le (α i) (affine_degree (a i) (v i))
  let term (α : Fin n → ℕ) := C (c α) * ∏ i : Fin n, f α i
  let P := ∑ α ∈ monomialBox n (q - 1), term α
  have hterm (α : Fin n → ℕ) : (term α).natDegree ≤ ∑ i : Fin n, α i :=
    (Polynomial.natDegree_C_mul_le _ _).trans (prod_degree Finset.univ (f α) α (hf α))
  have hP : P.natDegree ≤ m := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro α hα
    by_cases h : (∑ i : Fin n, α i) ≤ m
    · exact (hterm α).trans h
    · simp [term, hcut α hα (Nat.lt_of_not_ge h)]
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card
    · intro t
      simpa [P, term, f, evalPoly, Polynomial.eval_finsetSum, Polynomial.eval_prod, mul_comm t] using hline t
    · simpa only [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt] using (show P.natDegree < q by
        have hq := (Fact.out : Nat.Prime q).two_le
        omega)
  have hcoeff : P.coeff m = evalSlice q n m c v := by
    simp only [P, Polynomial.finsetSum_coeff, evalSlice]
    calc
      _ = ∑ α ∈ monomialSlice n m, (term α).coeff m := by
        symm
        apply Finset.sum_subset
        · intro α hα
          exact mem_box.mpr ((mem_slice.mp hα).le.trans hm)
        · intro α hα hαm
          rcases lt_or_gt_of_ne (show (∑ i : Fin n, α i) ≠ m from
              fun h => hαm (mem_slice.mpr h)) with h | h
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hterm α).trans_lt h)
          · simp [term, hcut α hα h]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro α hα
        dsimp only [term]
        rw [Polynomial.coeff_C_mul, ← mem_slice.mp hα,
          prod_top Finset.univ (f α) α (hf α)]
        congr 1
        exact Finset.prod_congr rfl (fun i _ => affine_pow (a i) (v i) (α i))
  rw [← hcoeff, hP0, Polynomial.coeff_zero]

set_option maxHeartbeats 1600000 in
theorem directional_top_slice_ok : DirectionalTopSliceAdapterSpec := by
  classical
  intro q n m hq _ hm₀ hm K c hK hvanish hcut
  have hv (v : Fin n → ZMod q) : evalSlice q n m c v = 0 := by
    by_cases h : ∃ i, v i ≠ 0
    · obtain ⟨a, ha⟩ := hK v h
      exact direction_vanish hm c a v (fun t => hvanish _ (ha t)) hcut
    · push Not at h
      unfold evalSlice
      apply Finset.sum_eq_zero
      intro α hα
      have hi : ∃ i, 0 < α i := by
        by_contra! hz
        have hf : α = 0 := funext fun i => Nat.eq_zero_of_le_zero (hz i)
        have he := mem_slice.mp hα
        simp [hf] at he
        omega
      obtain ⟨i, hi⟩ := hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h i, Nat.ne_of_gt hi]), mul_zero]
  let e : (Fin n → ℕ) ≃ (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let Q : MvPolynomial (Fin n) (ZMod q) :=
    ∑ α ∈ monomialSlice n m, MvPolynomial.monomial (e α) (c α)
  have hdeg : Q.totalDegree ≤ m := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro α hα
    apply (MvPolynomial.totalDegree_monomial_le (e α) (c α)).trans
    simpa [e, Finsupp.sum_fintype] using (mem_slice.mp hα).le
  have heval (v : Fin n → ZMod q) : MvPolynomial.eval v Q = 0 := by
    simpa [Q, MvPolynomial.eval_monomial, Finsupp.prod_fintype, e, evalSlice] using hv v
  have hQ : Q = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q (fun _ => Finset.univ)
    · intro i
      simp only [Finset.card_univ, ZMod.card]
      have hq₂ := hq.out.two_le
      exact (MvPolynomial.degreeOf_le_totalDegree Q i).trans_lt (by omega)
    · exact fun v _ => heval v
  intro α hα
  have he : Q.coeff (e α) = c α := by
    simp [Q, MvPolynomial.coeff_monomial, e.injective.eq_iff, hα]
  rw [← he, hQ]
  rfl

#print axioms directional_top_slice_ok
end DvirKakeyaDag.DirectionalTopSliceAdapter
