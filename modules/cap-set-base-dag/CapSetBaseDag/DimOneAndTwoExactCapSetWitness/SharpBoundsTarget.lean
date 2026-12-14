import CapSetBaseDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CapSetBaseDag.DimOneAndTwoExactCapSetWitness


private def planePoint : Fin 9 ≃ (Fin 2 → Fin 3) :=
  (finProdFinEquiv (m := 3) (n := 3)).symm.trans (finTwoArrowEquiv (Fin 3)).symm

private lemma planeLineCase (b0 b1 : Bool) :
    ∀ b2 b3 b4 b5 b6 b7 b8 : Bool,
    5 ≤ b0.toNat + (b1.toNat + (b2.toNat + (b3.toNat + (b4.toNat +
      (b5.toNat + (b6.toNat + (b7.toNat + (b8.toNat + 0)))))))) →
    (b0 = true ∧ b1 = true ∧ b2 = true) ∨
    (b0 = true ∧ b3 = true ∧ b6 = true) ∨
    (b0 = true ∧ b4 = true ∧ b8 = true) ∨
    (b0 = true ∧ b5 = true ∧ b7 = true) ∨
    (b1 = true ∧ b3 = true ∧ b8 = true) ∨
    (b1 = true ∧ b4 = true ∧ b7 = true) ∨
    (b1 = true ∧ b5 = true ∧ b6 = true) ∨
    (b2 = true ∧ b3 = true ∧ b7 = true) ∨
    (b2 = true ∧ b4 = true ∧ b6 = true) ∨
    (b2 = true ∧ b5 = true ∧ b8 = true) ∨
    (b3 = true ∧ b4 = true ∧ b5 = true) ∨
    (b6 = true ∧ b7 = true ∧ b8 = true) := by
  cases b0 <;> cases b1 <;> decide

theorem dim_one_two_cap_set_ok : CapSetBaseDag.Specs.DimOneAndTwoExactCapSetWitnessSpec := by

  constructor
  · intro A hA
    by_contra hcard
    have hb : A.card ≤ 3 := by
      simpa using Finset.card_le_univ A
    have he : A = Finset.univ := A.eq_univ_of_card (by
      have hh : A.card = 3 := by omega
      simpa using hh)
    let x : Fin 1 → Fin 3 := fun _ => 0
    let y : Fin 1 → Fin 3 := fun _ => 1
    let z : Fin 1 → Fin 3 := fun _ => 2
    have ha := hA x (by simp [he]) y (by simp [he]) z (by simp [he])
      (fun _ => by decide)
    have hxy := congrFun ha.1 (0 : Fin 1)
    exact (by decide : (0 : Fin 3) ≠ 1) hxy
  · intro A hA
    classical
    by_contra hcard
    let p : Fin 9 → Prop := fun i => planePoint i ∈ A
    let b : Fin 9 → Bool := fun i => decide (p i)
    have mapEq : (Finset.univ.filter p).map planePoint.toEmbedding = A := by
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      exact ⟨fun ⟨i, hi, ha⟩ => ha ▸ hi,
        fun ha => ⟨planePoint.symm a, by simpa [p] using ha, planePoint.apply_symm_apply a⟩⟩
    have hcount : (∑ i : Fin 9, (b i).toNat) = A.card := by
      have hsum : ∀ i, (b i).toNat = if p i then 1 else 0 := by
        intro i
        by_cases hi : p i <;> simp [b, hi]
      simp_rw [hsum]
      rw [Finset.sum_boole, ← Finset.card_map planePoint.toEmbedding, mapEq, Nat.cast_id]
    have hbig : 5 ≤ ∑ i : Fin 9, (b i).toNat := by omega
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hbig
    have hline := planeLineCase (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) hbig
    have reject (i j k : Fin 9) (hi : b i = true) (hj : b j = true) (hk : b k = true)
        (hne : i ≠ j) (hs : ∀ t, planePoint i t + planePoint j t + planePoint k t = 0) :
        False := by
      have hm : ∀ v, b v = true → planePoint v ∈ A := by
        intro v hv
        exact of_decide_eq_true hv
      have hEq := (hA _ (hm _ hi) _ (hm _ hj) _ (hm _ hk) hs).1
      exact hne (planePoint.injective hEq)
    rcases hline with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · exact reject 0 1 2 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 0 3 6 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 0 4 8 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 0 5 7 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 1 3 8 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 1 4 7 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 1 5 6 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 2 3 7 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 2 4 6 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 2 5 8 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 3 4 5 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)
    · exact reject 6 7 8 hi hj hk (by decide) (by intro t; fin_cases t <;> decide)


end CapSetBaseDag.DimOneAndTwoExactCapSetWitness
