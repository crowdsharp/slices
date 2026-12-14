import SingmasterMultiplicityDag.Specs
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace SingmasterMultiplicityDag.PerRowAtMostTwoSolutionsWitness


private lemma choose_succ_lt_left {n k : ℕ} (hk : k < n/2) :
    Nat.choose n k < Nat.choose n (k+1) := by
  have hPos : 0 < Nat.choose n k := Nat.choose_pos (by omega)
  have hLt : k+1 < n-k := by omega
  by_contra! h
  have hweak := Nat.mul_le_mul_right (k+1) h
  have hstrict := Nat.mul_lt_mul_of_pos_left hLt hPos
  have hPascal := Nat.choose_succ_right_eq n k
  exact (not_le_of_gt (hPascal ▸ hstrict)) hweak

private lemma choose_lt_left {n i j : ℕ} (hij : i<j) (hj : j≤n/2) :
    Nat.choose n i < Nat.choose n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < n/2 := by omega
    by_cases h : i=j
    · subst i
      exact choose_succ_lt_left hj'
    · exact (ih (by omega) (by omega)).trans (choose_succ_lt_left hj')

private lemma fold_choose (n k : ℕ) (hk : k≤n) :
    Nat.choose n (min k (n-k)) = Nat.choose n k := by
  by_cases h : k≤n-k
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm hk]

theorem per_row_at_most_two_ok : SingmasterMultiplicityDag.Specs.PerRowAtMostTwoSolutionsWitnessSpec := by

  intro n t _hn _ht
  let S := (Finset.Icc 1 (n-1)).filter (fun k => Nat.choose n k = t)
  change S.card ≤ 2
  by_cases he : S.Nonempty
  · obtain ⟨j,hj⟩ := he
    have hjN : j≤n := by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      omega
    have hSub : S ⊆ {j,n-j} := by
      intro i hi
      have hiN : i≤n := by
        have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
        omega
      have hEq : Nat.choose n (min i (n-i)) = Nat.choose n (min j (n-j)) := by
        rw [fold_choose n i hiN, fold_choose n j hjN,
          (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
      have hiFold : min i (n-i) ≤ n/2 := by omega
      have hjFold : min j (n-j) ≤ n/2 := by omega
      have hSame : min i (n-i) = min j (n-j) := by
        rcases lt_trichotomy (min i (n-i)) (min j (n-j)) with h | h | h
        · exact ((choose_lt_left h hjFold).ne hEq).elim
        · exact h
        · exact ((choose_lt_left h hiFold).ne hEq.symm).elim
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hSub).trans Finset.card_le_two
  · have he' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [he']


end SingmasterMultiplicityDag.PerRowAtMostTwoSolutionsWitness
