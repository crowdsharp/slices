import SumnerTournamentTreesDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Embedding

open scoped Classical

namespace SumnerTournamentTreesDag.PureOutAndInStarPigeonholeSumnerEliminator

private theorem outdegree_ge_half (n : ℕ) (hn : 2 ≤ n)
    (tour : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop)
    (htot : ∀ u v, u ≠ v → (tour u v ∨ tour v u)) :
    ∃ u : Fin (2 * n - 2), n - 1 ≤ (Finset.univ.filter (tour u)).card := by
  classical
  let m := 2 * n - 2
  let d (u : Fin m) := (Finset.univ.filter (fun v => tour u v)).card
  by_contra! hn'
  have hdeg (u : Fin m) : d u ≤ n - 2 := by
    have := hn' u
    change d u < n - 1 at this
    omega
  let b (u v : Fin m) : ℕ := if tour u v then 1 else 0
  have hsum (u : Fin m) : (∑ v : Fin m, b u v) = d u := by
    simp only [b, d, Finset.sum_boole, Nat.cast_id]
    rfl
  have hp (u v : Fin m) : (if v = u then 0 else 1 : ℕ) ≤ b u v + b v u := by
    by_cases he : v = u
    · simp only [ite_eq_left he, Nat.zero_le]
    · rw [ite_eq_right he]
      rcases htot u v (fun h => he h.symm) with h | h
      · simp only [b, ite_eq_left h]
        omega
      · simp only [b, ite_eq_left h]
        omega
  have hloc (u : Fin m) : m - 1 ≤ ∑ v : Fin m, (b u v + b v u) := by
    have he : ((Finset.univ : Finset (Fin m)).filter fun v => v ≠ u) = Finset.univ.erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    calc
      _ = ∑ v : Fin m, (if v = u then 0 else 1 : ℕ) := by
        have hfilter : (∑ v : Fin m, (if v = u then 0 else 1 : ℕ)) =
            ∑ v : Fin m, (if v ≠ u then 1 else 0 : ℕ) := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases h : v = u
          · rw [ite_eq_left h, ite_eq_right (fun hn => hn h)]
          · rw [ite_eq_right h, ite_eq_left h]
        rw [hfilter, Finset.sum_boole, Nat.cast_id, he, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.sum_le_sum fun v _ => hp u v
  have htotals : m * (m - 1) ≤ 2 * ∑ u : Fin m, d u := by
    have hS := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin m))) => hloc u)
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin] at hS
    simp only [Finset.sum_add_distrib] at hS
    have hswap : (∑ u : Fin m, ∑ v : Fin m, b v u) = ∑ u : Fin m, ∑ v : Fin m, b u v := Finset.sum_comm
    rw [hswap] at hS
    simpa only [hsum, two_mul] using hS
  have hbnd : (∑ u : Fin m, d u) ≤ m * (n - 2) := by
    calc
      _ ≤ ∑ _u : Fin m, (n - 2) := Finset.sum_le_sum (fun u _ => hdeg u)
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
  have hmul : m * (m - 1) ≤ m * (2 * (n - 2)) := by
    have hprod := Nat.mul_le_mul_left 2 hbnd
    exact htotals.trans (by simpa only [Nat.mul_left_comm 2 m] using hprod)
  have hm : 0 < m := by dsimp only [m]; omega
  have hcontr := Nat.le_of_mul_le_mul_left hmul hm
  dsimp only [m] at hcontr
  omega

theorem star_pigeonhole_sumner_ok : SumnerTournamentTreesDag.Specs.PureOutAndInStarPigeonholeSumnerEliminatorSpec := by
  intro n hn tour htot parent b hpar
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  classical
  let m := 2 * k.succ - 2
  let R (x y : Fin m) : Prop := x ≠ y ∧ (if b then tour x y else tour y x)
  have hloop (x : Fin m) : ¬ R x x := fun h => h.1 rfl
  have hor (x y : Fin m) (hxy : x ≠ y) : R x y ∨ R y x := by
    rcases htot x y hxy with h | h <;> cases b
    · exact Or.inr ⟨hxy.symm, h.1⟩
    · exact Or.inl ⟨hxy, h.1⟩
    · exact Or.inl ⟨hxy, h.1⟩
    · exact Or.inr ⟨hxy.symm, h.1⟩
  obtain ⟨u, hu⟩ := outdegree_ge_half k.succ hn R hor
  let S := @Finset.filter (Fin m) (R u) (fun y => Classical.propDecidable (R u y)) Finset.univ
  have hS : Fintype.card (Fin k) ≤ Fintype.card S := by
    simpa only [S, Fintype.card_coe, Fintype.card_fin, Nat.succ_sub_one] using hu
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hS
  let g : Fin k ↪ Fin m := f.trans (Function.Embedding.subtype _)
  have hR (i : Fin k) : R u (g i) := by
    have hi := (f i).property
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  have hgu : u ∉ Set.range g := by
    rintro ⟨i, hi⟩
    exact hloop u (hi ▸ hR i)
  let emb := Fin.Embedding.cons g hgu
  refine ⟨emb, ?_⟩
  intro i hi
  have hp : parent i = 0 := Fin.ext (hpar i hi)
  rw [hp]
  refine Fin.cases (motive := fun j => 0 < j.val →
    if b then tour (emb 0) (emb j) else tour (emb j) (emb 0)) ?_ ?_ i hi
  · intro h
    exact (Nat.lt_irrefl 0 h).elim
  · intro j _
    simpa [emb] using (hR j).2

end SumnerTournamentTreesDag.PureOutAndInStarPigeonholeSumnerEliminator
