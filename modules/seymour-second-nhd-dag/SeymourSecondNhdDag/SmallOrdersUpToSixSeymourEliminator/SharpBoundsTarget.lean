import SeymourSecondNhdDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace SeymourSecondNhdDag.SmallOrdersUpToSixSeymourEliminator

open SeymourSecondNhdDag.Specs

private theorem degreeOne : MinOutDegreeZeroOrOneSeymourEliminatorSpec := by
  classical
  intro n _ A _ asym ⟨v, hv⟩
  by_cases hzero : ∃ w, (Specs.firstOut A w).card = 0
  · obtain ⟨w, hw⟩ := hzero
    exact ⟨w, by rw [hw]; exact Nat.zero_le _⟩
  have hp (w : Fin n) : (Specs.firstOut A w).Nonempty := by
    have hne : (Specs.firstOut A w).card ≠ 0 := fun hw => hzero ⟨w, hw⟩
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  have hv1 : (Specs.firstOut A v).card = 1 := by have := (hp v).card_pos; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hv1
  obtain ⟨w, hw⟩ := hp u
  have hvu : A v u = true := (Finset.mem_filter.mp (show u ∈ Specs.firstOut A v by simp [hu])).2
  have huw : A u w = true := (Finset.mem_filter.mp hw).2
  have hwv : w ≠ v := by
    intro he
    subst w
    rw [asym v u hvu] at huw
    contradiction
  have hnot : A v w = false := by
    apply Bool.eq_false_iff.mpr
    intro hvw
    have hz : w ∈ Specs.firstOut A v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
    have hwu : w = u := by simpa [hu] using hz
    subst w
    rw [asym u u huw] at huw
    contradiction
  have hsecond : w ∈ Specs.secondOut A v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hnot, u, hvu, huw⟩
  exact ⟨v, by rw [hv1]; exact Finset.card_pos.mpr ⟨w, hsecond⟩⟩


private def arcCost {n : ℕ} (A : Fin n → Fin n → Bool) (u v : Fin n) : ℕ :=
  if A u v = true then 1 else 0

private theorem some_degree_le_two {n : ℕ} (hn : 1 ≤ n) (hsmall : n ≤ 6)
    (A : Fin n → Fin n → Bool) (diag : ∀ u, A u u = false)
    (asym : ∀ u v, A u v = true → A v u = false) :
    ∃ u, (firstOut A u).card ≤ 2 := by
  classical
  let D := ∑ u : Fin n, (firstOut A u).card
  have degree (u : Fin n) : (firstOut A u).card = ∑ v : Fin n, arcCost A u v := by
    simp [firstOut, arcCost]
  have swapped : (∑ u : Fin n, ∑ v : Fin n, arcCost A v u) = D := by
    unfold D
    simp_rw [degree]
    exact Finset.sum_comm
  have arcPair (u v : Fin n) : arcCost A u v + arcCost A v u ≤ if u = v then 0 else 1 := by
    by_cases h : u = v
    · subst v
      simp [arcCost, diag]
    · cases he : A u v
      · cases hf : A v u <;> simp [arcCost, h, he, hf]
      · simp [arcCost, h, he, asym u v he]
  have domain (u : Fin n) :
      (∑ v : Fin n, if u = v then 0 else (1 : ℕ)) = n - 1 := by
    calc
      _ = (∑ v : Fin n, if v ≠ u then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : u = v
        · simp [h]
        · simp [h, Ne.symm h]
      _ = _ := by
        rw [Finset.sum_boole, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
  have upper : D + D ≤ n * (n - 1) := calc
    D + D = ∑ u : Fin n, ∑ v : Fin n, (arcCost A u v + arcCost A v u) := by
      simp_rw [Finset.sum_add_distrib]
      rw [swapped]
      exact congrArg (· + D) (Finset.sum_congr rfl fun u _ => degree u)
    _ ≤ ∑ u : Fin n, ∑ v : Fin n, if u = v then 0 else 1 := by
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => arcPair u v
    _ = _ := by simp [domain]
  by_contra! h
  have lower : n * 3 ≤ D := by
    have hsum : (∑ _u : Fin n, (3 : ℕ)) ≤ D :=
      Finset.sum_le_sum fun u _ => by have := h u; omega
    simpa using hsum
  have strict := Nat.mul_lt_mul_of_pos_left (show n - 1 < 6 by omega) (show 0 < n by omega)
  omega

private theorem degreeTwo {n : ℕ} (A : Fin n → Fin n → Bool) (diag : ∀ u, A u u = false)
    (asym : ∀ u v, A u v = true → A v u = false)
    (lower : ∀ u, 2 ≤ (firstOut A u).card) (w : Fin n) (hw : (firstOut A w).card = 2) :
    (firstOut A w).card ≤ (secondOut A w).card := by
  obtain ⟨p, q, hpq, hp⟩ := Finset.card_eq_two.mp hw
  have choice : ∃ u v : Fin n, u ≠ v ∧ firstOut A w = {u, v} ∧ A u v = false := by
    cases h : A p q
    · exact ⟨p, q, hpq, hp, h⟩
    · exact ⟨q, p, Ne.symm hpq, by rwa [Finset.pair_comm], asym p q h⟩
  obtain ⟨u, v, _, hs, huv⟩ := choice
  have hwu : A w u = true := (Finset.mem_filter.mp (show u ∈ firstOut A w by simp [hs])).2
  have sub : firstOut A u ⊆ secondOut A w := by
    intro t ht
    have hut := (Finset.mem_filter.mp ht).2
    have htw : t ≠ w := by
      intro h
      subst t
      rw [asym w u hwu] at hut
      contradiction
    have hwt : A w t = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have membership : t ∈ firstOut A w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hs, Finset.mem_insert, Finset.mem_singleton] at membership
      rcases membership with rfl | rfl
      · rw [diag] at hut
        contradiction
      · rw [huv] at hut
        contradiction
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw, hwt, u, hwu, hut⟩
  exact hw ▸ (lower u).trans (Finset.card_le_card sub)
theorem n_le6_seymour_ok : SeymourSecondNhdDag.Specs.SmallOrdersUpToSixSeymourEliminatorSpec := by
  intro n hn hsmall A diag asym
  obtain ⟨w, hw⟩ := some_degree_le_two hn hsmall A diag asym
  by_cases h : ∃ v, (firstOut A v).card ≤ 1
  · exact degreeOne n hn A diag asym h
  have lower (v : Fin n) : 2 ≤ (firstOut A v).card := by
    by_contra! hbad
    exact h ⟨v, by omega⟩
  have hw' : (firstOut A w).card = 2 := by have := lower w; omega
  exact ⟨w, degreeTwo A diag asym lower w hw'⟩

end SeymourSecondNhdDag.SmallOrdersUpToSixSeymourEliminator
