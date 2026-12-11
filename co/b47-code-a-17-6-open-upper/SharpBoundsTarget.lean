import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: upper bound `A(17, 6) ≤ M` for every binary code
    `C ⊆ (Fin 17 → Bool)` of minimum Hamming distance `≥ 6`. -/
def target_pred (M : ℝ) : Prop :=
  ∀ C : Finset (Fin 17 → Bool),
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      6 ≤ (Finset.univ.filter (fun i : Fin 17 => u i ≠ v i)).card) →
    (C.card : ℝ) ≤ M

end SharpBounds

namespace SharpBounds

private abbrev Word := Fin 17 → Bool

private def dist (u v : Word) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0
private def parity (u : Word) : ZMod 2 := ∑ i, bit (u i)

private def evenWord (u : Word) (i : Fin 17) : Bool :=
  if i = 0 then decide ((∑ j ∈ Finset.univ.erase (0 : Fin 17), bit (u j)) = 1) else u i

private theorem evenWord_parity (u : Word) : parity (evenWord u) = 0 := by
  unfold parity
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 17))]
  have hsum : (∑ j ∈ Finset.univ.erase (0 : Fin 17), bit (evenWord u j)) =
      ∑ j ∈ Finset.univ.erase (0 : Fin 17), bit (u j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [evenWord, (Finset.mem_erase.mp hj).1]
  rw [hsum]
  simp only [evenWord, ite_true]
  generalize (∑ j ∈ Finset.univ.erase (0 : Fin 17), bit (u j)) = a
  fin_cases a <;> decide

private theorem dist_cast (u v : Word) : (dist u v : ZMod 2) = parity u + parity v := by
  unfold dist parity
  rw [Finset.natCast_card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases u i <;> cases v i <;> decide

private theorem dist_even {u v : Word} (hu : parity u = 0) (hv : parity v = 0) :
    dist u v % 2 = 0 := by
  have hh := dist_cast u v
  rw [hu, hv, add_zero] at hh
  simpa using (ZMod.natCast_eq_natCast_iff' (dist u v) 0 2).mp (by simpa using hh)

private theorem dist_evenWord_le (u v : Word) : dist u v ≤ dist (evenWord u) (evenWord v) + 1 := by
  unfold dist
  have hs : Finset.univ.filter (fun i => u i ≠ v i) ⊆
      insert 0 (Finset.univ.filter (fun i => evenWord u i ≠ evenWord v i)) := by
    intro i hi
    by_cases h : i = 0
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (by simpa [evenWord, h] using hi))
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)

private theorem dist_self (u : Word) : dist u u = 0 := by simp [dist]
private theorem dist_le (u v : Word) : dist u v ≤ 17 := by
  simpa [dist] using (Finset.card_le_univ (Finset.univ.filter (fun i => u i ≠ v i)))

private def coincide (u v : Word) : Finset (Fin 17) := Finset.univ.filter (fun i => u i = v i)

private theorem partition_coords (u v : Word) : dist u v + (coincide u v).card = 17 := by
  have hd : Disjoint (Finset.univ.filter (fun i => u i ≠ v i)) (coincide u v) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have he : Finset.univ.filter (fun i => u i ≠ v i) ∪ coincide u v = Finset.univ := by
    ext i
    by_cases h : u i = v i <;> simp [coincide, h]
  simpa [dist, he] using (Finset.card_union_of_disjoint hd).symm

private theorem dist_union (u v w : Word) : dist v w ≤ (coincide u v ∪ coincide u w).card := by
  apply Finset.card_le_card
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  simp only [coincide, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hU : u i <;> cases hV : v i <;> cases hW : w i <;> simp_all

private def extra (d : ℕ) : ℤ :=
  (if d = 14 then 1 else 0) + 5 * (if d = 16 then 1 else 0)

private theorem extra_sum (C : Finset Word)
    (hsep : ∀ v ∈ C, ∀ w ∈ C, v ≠ w → 6 ≤ dist v w) (u : Word) :
    (∑ v ∈ C, extra (dist u v)) ≤ 5 := by
  classical
  let A := C.filter (fun v => dist u v = 14)
  let B := C.filter (fun v => dist u v = 16)
  have hA : ∀ v ∈ A, (coincide u v).card = 3 := by
    intro v hv
    have he := (Finset.mem_filter.mp hv).2
    have hd := partition_coords u v
    omega
  have hB : ∀ v ∈ B, (coincide u v).card = 1 := by
    intro v hv
    have he := (Finset.mem_filter.mp hv).2
    have hd := partition_coords u v
    omega
  have hAd : (A : Set Word).PairwiseDisjoint (coincide u) := by
    intro v hv w hw hvw
    have h := hsep v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hvw
    have hsum := Finset.card_union_add_card_inter (coincide u v) (coincide u w)
    have hz : (coincide u v ∩ coincide u w).card = 0 := by
      have hh := dist_union u v w
      have hv' := hA v hv
      have hw' := hA w hw
      omega
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
  have hA5 : A.card ≤ 5 := by
    have hu := Finset.card_le_univ (A.biUnion (coincide u))
    rw [Finset.card_biUnion hAd, Finset.sum_congr rfl hA] at hu
    simp at hu
    omega
  have hB1 : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    by_contra hne
    have h := hsep v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hne
    have hsum := Finset.card_union_add_card_inter (coincide u v) (coincide u w)
    have hh := dist_union u v w
    have hv' := hB v hv
    have hw' := hB w hw
    omega
  have hAB : B.Nonempty → A.card = 0 := by
    rintro ⟨w, hw⟩
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hne : v ≠ w := by
      intro he
      have h14 := (Finset.mem_filter.mp hv).2
      have h16 := (Finset.mem_filter.mp hw).2
      rw [he] at h14
      omega
    have h := hsep v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hne
    have hsum := Finset.card_union_add_card_inter (coincide u v) (coincide u w)
    have hh := dist_union u v w
    have hv' := hA v hv
    have hw' := hB w hw
    omega
  have hcap : A.card + 5*B.card ≤ 5 := by
    by_cases h : B.Nonempty
    · have hz := hAB h
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      simpa using hA5
  unfold extra
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
  exact_mod_cast hcap

open scoped Polynomial

private def sign (b : Bool) : ℤ := if b then -1 else 1
private def χ (s : Finset (Fin 17)) (u : Word) : ℤ := ∏ i ∈ s, sign (u i)
private def kernel (j : ℕ) (u v : Word) : ℤ :=
  ∑ s ∈ Finset.univ.powersetCard j, χ s u * χ s v

private theorem kernel_lower (C : Finset Word) (hc : C.card = 341) (j : ℕ) :
    (Nat.choose 17 j : ℤ) ≤ ∑ u ∈ C, ∑ v ∈ C, kernel j u v := by
  have hcast (s : Finset (Fin 17)) (u : Word) : (χ s u : ZMod 2) = 1 := by
    simp only [χ, Int.cast_prod]
    apply Finset.prod_eq_one
    intro i hi
    cases u i <;> decide
  have hs (s : Finset (Fin 17)) : (1 : ℤ) ≤ (∑ u ∈ C, χ s u)^2 := by
    have h : ((∑ u ∈ C, χ s u : ℤ) : ZMod 2) = 1 := by
      rw [Int.cast_sum]
      simp only [hcast, Finset.sum_const, nsmul_eq_mul, mul_one, hc]
      decide
    have hn : (∑ u ∈ C, χ s u : ℤ) ≠ 0 := by
      intro hz
      rw [hz] at h
      exact (by decide : (0 : ZMod 2) ≠ 1) h
    have hb : (∑ u ∈ C, χ s u : ℤ) ≤ -1 ∨ 1 ≤ ∑ u ∈ C, χ s u := by omega
    rcases hb with hneg | hpos
    · nlinarith [mul_nonneg (show 0 ≤ -(∑ u ∈ C, χ s u) - 1 by omega)
        (show 0 ≤ -(∑ u ∈ C, χ s u) + 1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ (∑ u ∈ C, χ s u) - 1 by omega)
        (show 0 ≤ (∑ u ∈ C, χ s u) + 1 by omega)]
  calc
    _ = ∑ s ∈ (Finset.univ : Finset (Fin 17)).powersetCard j, (1 : ℤ) := by
      simp [Finset.card_powersetCard]
    _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin 17)).powersetCard j, (∑ u ∈ C, χ s u)^2 :=
      Finset.sum_le_sum fun s _ => hs s
    _ = _ := by
      simp only [pow_two, Finset.sum_mul_sum, kernel]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]

private theorem kernel_as_coeff (j : ℕ) (hj : j ≤ 17) (u v : Word) :
    kernel j u v = ((((Polynomial.X : ℤ[X]) + Polynomial.C (-1)) ^ (dist u v)) *
      (Polynomial.X + Polynomial.C 1) ^ (17 - dist u v)).coeff (17-j) := by
  let f (i : Fin 17) : ℤ := if u i ≠ v i then -1 else 1
  have hχ (s : Finset (Fin 17)) : χ s u * χ s v = ∏ i ∈ s, f i := by
    rw [χ, χ, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    cases hU : u i <;> cases hV : v i <;> simp [sign, f, hU, hV]
  have h₁ :
      (∏ i ∈ Finset.univ.filter (fun i : Fin 17 => u i ≠ v i),
        (Polynomial.X + Polynomial.C (f i))) =
        (Polynomial.X + Polynomial.C (-1 : ℤ)) ^ dist u v := by
    apply Finset.prod_eq_pow_card
    intro i hi
    simp [f, (Finset.mem_filter.mp hi).2]
  have h₂ :
      (∏ i ∈ Finset.univ.filter (fun i : Fin 17 => ¬u i ≠ v i),
        (Polynomial.X + Polynomial.C (f i))) =
        (Polynomial.X + Polynomial.C (1 : ℤ)) ^ (17 - dist u v) := by
    have hcount := partition_coords u v
    rw [show 17-dist u v = (coincide u v).card by omega]
    simp only [not_ne_iff]
    change (∏ i ∈ coincide u v, (Polynomial.X + Polynomial.C (f i))) = _
    apply Finset.prod_eq_pow_card
    intro i hi
    simp [f, (Finset.mem_filter.mp hi).2]
  rw [← h₁, ← h₂, Finset.prod_filter_mul_prod_filter_not]
  rw [Finset.prod_X_add_C_coeff _ f (show 17-j ≤ (Finset.univ : Finset (Fin 17)).card by simp)]
  simp [kernel, hχ, show 17-(17-j)=j by omega]

private def combined (u v : Word) : ℤ :=
  5*kernel 1 u v + 5*kernel 2 u v + kernel 3 u v + kernel 4 u v

set_option maxHeartbeats 1200000 in
private theorem combined_at_dist (u v : Word) :
    let d := dist u v
    d % 2 = 0 → (d = 0 → combined u v = 3825) ∧
      (6 ≤ d → combined u v ≤ -15+256*extra d) := by
  dsimp
  generalize hd : dist u v = d
  have hb : d ≤ 17 := hd ▸ dist_le u v
  intro he
  unfold combined
  rw [kernel_as_coeff 1 (by decide), kernel_as_coeff 2 (by decide),
    kernel_as_coeff 3 (by decide), kernel_as_coeff 4 (by decide), hd]
  simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_X_add_C_pow]
  interval_cases d <;> try norm_num at he
  all_goals norm_num [Finset.sum_range_succ,
      Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial, extra]

private theorem impossible (C : Finset Word) (hc : C.card = 341)
    (hpar : ∀ u ∈ C, parity u = 0)
    (hsep : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 6 ≤ dist u v) : False := by
  have hrow (u : Word) (hu : u ∈ C) : (∑ v ∈ C, combined u v) ≤ 5 := by
    have hdiag := ((combined_at_dist u u) (by simp [dist_self])).1 (dist_self u)
    have hrest : (∑ v ∈ C.erase u, combined u v) ≤
        ∑ v ∈ C.erase u, (-15+256*extra (dist u v)) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hvne, hvC⟩ := Finset.mem_erase.mp hv
      exact ((combined_at_dist u v) (dist_even (hpar u hu) (hpar v hvC))).2
        (hsep u hu v hvC hvne.symm)
    have hcap := extra_sum (C.erase u)
      (fun v hv w hw hne => hsep v (Finset.mem_of_mem_erase hv) w (Finset.mem_of_mem_erase hw) hne) u
    have hn : (C.erase u).card = 340 := by rw [Finset.card_erase_of_mem hu, hc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hn] at hrest
    norm_num at hrest
    rw [← Finset.sum_erase_add _ _ hu, hdiag]
    linarith
  have ht : (∑ u ∈ C, ∑ v ∈ C, combined u v) ≤ 1705 := by
    calc
      _ ≤ ∑ _ ∈ C, (5 : ℤ) := Finset.sum_le_sum hrow
      _ = _ := by simp [hc]
  have h₁ := kernel_lower C hc 1
  have h₂ := kernel_lower C hc 2
  have h₃ := kernel_lower C hc 3
  have h₄ := kernel_lower C hc 4
  simp only [combined, Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial] at h₁ h₂ h₃ h₄
  linarith

theorem target_bound : target_pred (340) := by
  intro C hC
  change ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 6 ≤ dist u v at hC
  apply Nat.cast_le.mpr
  by_contra! hlarge
  obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq (show 341 ≤ C.card by omega)
  let E := D.image evenWord
  have hinj : Set.InjOn evenWord (D : Set Word) := by
    intro u hu v hv h
    by_contra hne
    have hmin := hC u (hDC hu) v (hDC hv) hne
    have hdist := dist_evenWord_le u v
    rw [h, dist_self] at hdist
    omega
  have hE : E.card = 341 := (Finset.card_image_of_injOn hinj).trans hD
  have hpar : ∀ u ∈ E, parity u = 0 := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact evenWord_parity v
  apply impossible E hE hpar
  intro u hu v hv huv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  have hmin := hC a (hDC ha) b (hDC hb) (ne_of_apply_ne evenWord huv)
  have hdist := dist_evenWord_le a b
  have hmod := dist_even (evenWord_parity a) (evenWord_parity b)
  omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
