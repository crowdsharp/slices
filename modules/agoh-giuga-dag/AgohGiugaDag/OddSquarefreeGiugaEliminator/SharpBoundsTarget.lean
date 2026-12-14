import AgohGiugaDag.Specs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace AgohGiugaDag.OddSquarefreeGiugaEliminator

open AgohGiugaDag.Specs
open scoped BigOperators

private theorem block_sum (p m e : ℕ) :
    (∑ k ∈ Finset.range (m*p), (k : ZMod p)^e) =
      (m : ZMod p) * ∑ k ∈ Finset.range p, (k : ZMod p)^e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]

private theorem field_sum (p e : ℕ) [Fact p.Prime] (he : e ≠ 0) :
    (∑ x : ZMod p, x^e) = if p - 1 ∣ e then -1 else 0 := by
  classical
  let embedding : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hMap : Finset.univ.map embedding = Finset.univ \ ({0} : Finset (ZMod p)) := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, embedding] using! (isUnit_iff_ne_zero (a := x))
  calc
    (∑ x : ZMod p, x^e) = ∑ x ∈ Finset.univ \ ({0} : Finset (ZMod p)), x^e := by
      rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ,
        Finset.sum_singleton, zero_pow he, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x^e : ZMod p) := by
      simp [embedding, ← hMap, Finset.sum_map]
    _ = _ := by rw [FiniteField.sum_pow_units,ZMod.card]

private theorem residues_sum (p e : ℕ) [Fact p.Prime] :
    (∑ i ∈ Finset.range p, (i : ZMod p)^e) = ∑ x : ZMod p, x^e := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro i
  have h : (i.val : ZMod p) = ZMod.finEquiv p i := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p =>
      apply Fin.ext
      show ((i.val : ZMod (p + 1))).val = i.val
      exact ZMod.val_natCast_of_lt i.isLt
  rw [h]
  rfl

private theorem giuga_necessary {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hd : p ∣ n) (h : IsGiugaMatch n) : (p-1) ∣ (n-1) ∧ (n/p)%p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have he : n-1 ≠ 0 := by omega
  have hN : n ∣ (∑ k ∈ Finset.Icc 1 (n-1), k^(n-1)) + 1 :=
    Nat.dvd_iff_mod_eq_zero.mpr h
  have hZ := (ZMod.natCast_eq_zero_iff _ p).mpr (hd.trans hN)
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_one] at hZ
  simp only [Nat.cast_pow] at hZ
  have hRange : (∑ k ∈ Finset.Icc 1 (n-1), (k : ZMod p)^(n-1)) =
      ∑ k ∈ Finset.range n, (k : ZMod p)^(n-1) := by
    apply Finset.sum_subset
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hk'
      have hkn := Finset.mem_range.mp hk
      have hk0 : k = 0 := by
        by_contra hne
        exact hk' (Finset.mem_Icc.mpr (by omega))
      simp [hk0,he]
  have hBlock := block_sum p (n/p) (n-1)
  rw [Nat.div_mul_cancel hd,residues_sum,field_sum p (n-1) he] at hBlock
  rw [hRange,hBlock] at hZ
  have hDiv : (p-1) ∣ (n-1) := by
    by_contra hNot
    simp [hNot] at hZ
  refine ⟨hDiv,?_⟩
  rw [ite_eq_left hDiv,mul_neg_one,neg_add_eq_sub] at hZ
  have hOne := congrArg ZMod.val (eq_of_sub_eq_zero hZ)
  rw [ZMod.val_one_eq_one_mod,ZMod.val_natCast,Nat.mod_eq_of_lt hp.one_lt] at hOne
  exact hOne.symm

theorem odd_squarefree_giuga_ok : AgohGiugaDag.Specs.OddSquarefreeGiugaEliminatorSpec := by
  intro n hn _ hMatch
  refine ⟨?_,?_⟩
  · by_contra hOdd
    have hEven : n % 2 = 0 := by omega
    have hTwo : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hEven
    have hQuot := (giuga_necessary (by omega) Nat.prime_two hTwo hMatch).2
    let p := (n/2).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : n/2 ≠ 1)
    have hpQ : p ∣ n/2 := Nat.minFac_dvd _
    have hpN : p ∣ n := by
      simpa only [Nat.div_mul_cancel hTwo] using dvd_mul_of_dvd_left hpQ 2
    by_cases hpTwo : p = 2
    · rw [hpTwo,Nat.dvd_iff_mod_eq_zero] at hpQ
      omega
    · obtain ⟨k,hk⟩ := hp.odd_of_ne_two hpTwo
      have hEvenPred : 2 ∣ p-1 := ⟨k,by omega⟩
      have hOddPred := hEvenPred.trans (giuga_necessary (by omega) hp hpN hMatch).1
      rw [Nat.dvd_iff_mod_eq_zero] at hOddPred
      omega
  · intro p hp hp2
    rw [pow_two] at hp2
    have hpN : p ∣ n := (dvd_mul_right p p).trans hp2
    have hpDiv : p ∣ n/p := (Nat.dvd_div_iff_mul_dvd hpN).mpr hp2
    have hQ := (giuga_necessary (by omega) hp hpN hMatch).2
    rw [Nat.dvd_iff_mod_eq_zero,hQ] at hpDiv
    omega


end AgohGiugaDag.OddSquarefreeGiugaEliminator
