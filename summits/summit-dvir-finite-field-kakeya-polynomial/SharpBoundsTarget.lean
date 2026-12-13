import Mathlib.Data.Sym.Card
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Field.ZMod

/- Dvir Kakeya. CrowdSharp specs #2169 and proof modules #2173, #2175, #2191, #2197, #2202 by albenweeks.
   Upstream: Luke Sernau and Levent Alpöge, lsernau/grh-lean. -/

open scoped Classical

namespace DvirKakeyaDag

namespace Specs

def isFiniteFieldKakeya {q n : ℕ} [Fact (Nat.Prime q)] (K : Finset (Fin n → ZMod q)) : Prop :=
  ∀ v : Fin n → ZMod q, (∃ i : Fin n, v i ≠ 0) →
    ∃ a : Fin n → ZMod q, ∀ t : ZMod q, (fun i => a i + t * v i) ∈ K

/-- Exponent tuples of total degree at most d. -/
def monomialBox (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1))).filter (fun α => (∑ i : Fin n, α i) ≤ d)

/-- Exponent tuples of total degree exactly m. -/
def monomialSlice (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (m + 1))).filter (fun α => (∑ i : Fin n, α i) = m)

def evalPoly (q n d : ℕ) (c : (Fin n → ℕ) → ZMod q) (x : Fin n → ZMod q) : ZMod q :=
  ∑ α ∈ monomialBox n d, (c α * (∏ i : Fin n, (x i) ^ (α i)))

def evalSlice (q n m : ℕ) (c : (Fin n → ℕ) → ZMod q) (v : Fin n → ZMod q) : ZMod q :=
  ∑ α ∈ monomialSlice n m, (c α * (∏ i : Fin n, (v i) ^ (α i)))

/-- Stars-and-bars count for bounded-degree monomials. -/
def SimplexMonomialCountAdapterSpec : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → (monomialBox n d).card = Nat.choose (d + n) n

/-- A nonzero polynomial of degree at most q − 1 vanishes on any smaller set K. -/
def HomogeneousInterpolationWitnessSpec : Prop :=
  ∀ (q n : ℕ) [Fact (Nat.Prime q)], 1 ≤ n →
    ∀ K : Finset (Fin n → ZMod q),
      K.card < (monomialBox n (q - 1)).card →
      ∃ c : (Fin n → ℕ) → ZMod q,
        (∃ α ∈ monomialBox n (q - 1), c α ≠ 0) ∧
        (∀ x ∈ K, evalPoly q n (q - 1) c x = 0)

/-- The highest homogeneous slice vanishes on the grid. -/
def DirectionalTopSliceAdapterSpec : Prop :=
  ∀ (q n m : ℕ) [Fact (Nat.Prime q)], 1 ≤ n → 1 ≤ m → m ≤ q - 1 →
    ∀ (K : Finset (Fin n → ZMod q)) (c : (Fin n → ℕ) → ZMod q),
      isFiniteFieldKakeya K →
      (∀ x ∈ K, evalPoly q n (q - 1) c x = 0) →
      (∀ α ∈ monomialBox n (q - 1), m < (∑ i : Fin n, α i) → c α = 0) →
      (∀ α ∈ monomialSlice n m, c α = 0)

/-- Dvir’s finite-field Kakeya bound. -/
def ApexTargetSpec : Prop :=
  ∀ (q n : ℕ) [Fact (Nat.Prime q)], 1 ≤ n →
    ∀ K : Finset (Fin n → ZMod q),
      isFiniteFieldKakeya K →
      Nat.choose (q + n - 1) n ≤ K.card

/-- Reduction to counting, interpolation, and top-slice vanishing. -/
def ReductionGateSpec : Prop :=
  SimplexMonomialCountAdapterSpec → HomogeneousInterpolationWitnessSpec → DirectionalTopSliceAdapterSpec → ApexTargetSpec

private theorem exponent_le_sum {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    α i ≤ ∑ j, α j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)

private theorem mem_box {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialBox n d ↔ (∑ i, α i) ≤ d := by
  simp only [monomialBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨fun i => Nat.lt_succ_of_le ((exponent_le_sum α i).trans h), h⟩⟩

private theorem mem_slice {n m : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialSlice n m ↔ (∑ i, α i) = m := by
  simp only [monomialSlice, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
  have hi := exponent_le_sum α i
  omega

end Specs

namespace SimplexMonomialCountAdapter
open Specs

private def slackEquiv (n d : ℕ) :
    (↥(monomialBox n d)) ≃ {β : Fin (n + 1) → ℕ // ∑ i, β i = d} where
  toFun α := ⟨Fin.cons (d - ∑ i, α.1 i) α.1, by
    rw [Fin.sum_univ_succ]
    simpa using Nat.sub_add_cancel (mem_box.mp α.2)⟩
  invFun β := ⟨Fin.tail β.1, mem_box.mpr (by
    have h := β.2
    rw [Fin.sum_univ_succ] at h
    change (∑ i : Fin n, β.1 i.succ) ≤ d
    omega)⟩
  left_inv α := by
    apply Subtype.ext
    funext i
    simp
  right_inv β := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := β.2
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.cons_zero, Fin.tail]
      omega
    · simp [Fin.tail]

theorem simplex_monomial_count_ok : SimplexMonomialCountAdapterSpec := by
  intro n d _
  let e := (Sym.equivNatSumOfFintype (Fin (n + 1)) d).trans (slackEquiv n d).symm
  have h := Fintype.card_congr e
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_coe] at h
  rw [show n + 1 + d - 1 = d + n by omega, Nat.choose_symm_add] at h
  exact h.symm

end SimplexMonomialCountAdapter

namespace HomogeneousInterpolationWitness
open Specs

theorem homogeneous_interpolation_ok : HomogeneousInterpolationWitnessSpec := by
  classical
  intro q n hq _ K hK
  let M := monomialBox n (q - 1)
  let extend (u : M → ZMod q) (α : Fin n → ℕ) : ZMod q :=
    if h : α ∈ M then u ⟨α, h⟩ else 0
  let evaluate (u : M → ZMod q) (x : K) : ZMod q := evalPoly q n (q - 1) (extend u) x
  have hcard : Fintype.card (K → ZMod q) < Fintype.card (M → ZMod q) := by
    simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card]
    exact pow_lt_pow_right₀ hq.out.one_lt hK
  obtain ⟨u, v, hne, huv⟩ := Fintype.exists_ne_map_eq_of_card_lt evaluate hcard
  refine ⟨extend (fun α => u α - v α), ?_, ?_⟩
  · by_contra! hz
    apply hne
    funext α
    exact sub_eq_zero.mp (by simpa only [extend, dif_pos α.property] using hz α α.property)
  · intro x hx
    have he : evalPoly q n (q - 1) (extend u) x = evalPoly q n (q - 1) (extend v) x :=
      congrFun huv ⟨x, hx⟩
    calc
      _ = evalPoly q n (q - 1) (extend u) x - evalPoly q n (q - 1) (extend v) x := by
        simp only [evalPoly, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun α hα => ?_)
        simp only [extend, dif_pos (show α ∈ M from hα), sub_mul]
      _ = 0 := sub_eq_zero.mpr he

end HomogeneousInterpolationWitness

namespace DirectionalTopSliceAdapter
open Specs
open Polynomial

private theorem affine_degree {F : Type*} [Semiring F] [Nontrivial F] (a v : F) :
    (C a + C v * X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)

private theorem affine_pow {F : Type*} [Semiring F] [Nontrivial F] (a v : F) (k : ℕ) :
    ((C a + C v * X) ^ k).coeff k = v ^ k := by
  simpa [Polynomial.coeff_C_mul_X] using
    (Polynomial.coeff_pow_of_natDegree_le (m := k) (affine_degree a v))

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
      coeff_mul_add_eq_of_natDegree_le (hd i) (prod_degree s f d hd), ih]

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
    · simpa only [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt] using
        hP.trans_lt (hm.trans_lt (Nat.sub_lt (Fact.out : Nat.Prime q).pos Nat.one_pos))
  have hcoeff : P.coeff m = evalSlice q n m c v := by
    simp only [P, Polynomial.finsetSum_coeff, evalSlice]
    calc
      _ = ∑ α ∈ monomialSlice n m, (term α).coeff m := by
        refine (Finset.sum_subset ?_ ?_).symm
        · exact fun _ hα => mem_box.mpr ((mem_slice.mp hα).le.trans hm)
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
        have hs := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => Nat.eq_zero_of_le_zero (hz i))
        exact (Nat.ne_of_gt hm₀) ((mem_slice.mp hα).symm.trans hs)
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

end DirectionalTopSliceAdapter

namespace ReductionGate
open Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro dimension interpolate topSlice q n hq hn K hK
  have heq : q + n - 1 = (q - 1) + n := by
    have := hq.out.pos
    omega
  rw [heq, ← dimension n (q - 1) hn]
  by_contra h
  obtain ⟨c, ⟨α, hα, hαc⟩, vanish⟩ := interpolate q n hn K (Nat.lt_of_not_ge h)
  let support := (monomialBox n (q - 1)).filter fun β => c β ≠ 0
  let deg (β : Fin n → ℕ) : ℕ := ∑ i, β i
  have hsupport : support.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hα, hαc⟩⟩
  obtain ⟨β, hβ, hmax⟩ := Finset.exists_mem_eq_sup' hsupport deg
  have hbound (γ : Fin n → ℕ) (hγ : γ ∈ support) : deg γ ≤ deg β :=
    hmax ▸ Finset.le_sup' deg hγ
  have hβdata := Finset.mem_filter.mp hβ
  by_cases hpos : 1 ≤ deg β
  · apply hβdata.2
    apply topSlice q n (deg β) hn hpos (mem_box.mp hβdata.1) K c hK vanish
    · intro γ hγ hd
      by_contra hz
      exact (not_le_of_gt hd) (hbound γ (Finset.mem_filter.mpr ⟨hγ, hz⟩))
    · exact mem_slice.mpr rfl
  · have hz (γ : Fin n → ℕ) (hγ : γ ∈ support) (i : Fin n) : γ i = 0 := by
      have hsingle : γ i ≤ deg γ := exponent_le_sum γ i
      have := hbound γ hγ
      omega
    let i : Fin n := ⟨0, by omega⟩
    obtain ⟨x, hall⟩ := hK (fun _ => 1) ⟨i, one_ne_zero⟩
    have hx : x ∈ K := by simpa using hall 0
    have hm := vanish x hx
    unfold evalPoly at hm
    rw [Finset.sum_eq_single_of_mem β hβdata.1] at hm
    · exact hβdata.2 (by simpa [hz β hβ] using hm)
    · intro γ hγ hne
      have hc : c γ = 0 := by
        by_contra hw
        have hγs : γ ∈ support := Finset.mem_filter.mpr ⟨hγ, hw⟩
        apply hne
        funext j
        rw [hz γ hγs, hz β hβ]
      simp [hc]

end ReductionGate

end DvirKakeyaDag

namespace SharpBounds
open DvirKakeyaDag

def isFiniteFieldKakeya {q n : ℕ} [Fact (Nat.Prime q)] (K : Finset (Fin n → ZMod q)) : Prop :=
  ∀ v : Fin n → ZMod q, (∃ i : Fin n, v i ≠ 0) →
    ∃ a : Fin n → ZMod q, ∀ t : ZMod q, (fun i => a i + t * v i) ∈ K

def target_conjecture : Prop :=
  ∀ (q n : ℕ) [Fact (Nat.Prime q)], 1 ≤ n →
    ∀ K : Finset (Fin n → ZMod q),
      isFiniteFieldKakeya K →
      Nat.choose (q + n - 1) n ≤ K.card

theorem target_theorem : target_conjecture :=
  DvirKakeyaDag.ReductionGate.reduction_gate_ok
    SimplexMonomialCountAdapter.simplex_monomial_count_ok
    HomogeneousInterpolationWitness.homogeneous_interpolation_ok
    DirectionalTopSliceAdapter.directional_top_slice_ok

#print axioms target_theorem

end SharpBounds
