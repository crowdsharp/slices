import ChvatalToughnessDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace ChvatalToughnessDag.DiracHighToughnessSmallNChvatalEliminator

open Specs

private theorem next_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  haveI : NeZero n := ⟨by omega⟩
  rw [finRotate_apply i]
  simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < n by omega)]

private theorem next_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro he
  have h := congrArg (fun x : Fin n => x.val) he
  rw [next_val hn] at h
  have hi := i.isLt
  rcases lt_or_ge (i.val + 1) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at h
    omega

private theorem cyclic_order_of_matching_complement {n : ℕ} (hn : 6 ≤ n)
    (adj : Fin n → Fin n → Bool) (hsym : ∀ u v, adj u v = adj v u)
    (huniq : ∀ u v w, v ≠ u → w ≠ u → adj u v = false → adj u w = false → v = w) :
    HasHamiltonianCycleBool n adj := by
  classical
  let step := finRotate n
  let bad (cyc : Equiv.Perm (Fin n)) := Finset.univ.filter fun i => adj (cyc i) (cyc (step i)) = false
  have hM : ∃ k : ℕ, ∃ cyc : Equiv.Perm (Fin n), (bad cyc).card = k :=
    ⟨_, Equiv.refl _, rfl⟩
  obtain ⟨cyc, hcyc⟩ := Nat.find_spec hM
  have hmin (other : Equiv.Perm (Fin n)) : (bad cyc).card ≤ (bad other).card := by
    rw [hcyc]
    exact Nat.find_min' hM ⟨other, rfl⟩
  have hok (i : Fin n) : adj (cyc i) (cyc (step i)) = true := by
    by_contra! hbad
    have hbad : adj (cyc i) (cyc (step i)) = false := Bool.eq_false_of_not_eq_true hbad
    let j := step i
    let x := step j
    have hji : j ≠ i := next_ne (by omega) i
    have hxj : x ≠ j := next_ne (by omega) j
    let forbidden : Finset (Fin n) := {i, j, x, step.symm i}
    have hforbid : forbidden.card ≤ 4 := by
      dsimp [forbidden]
      calc
        _ ≤ ({j,x,step.symm i} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({x,step.symm i} : Finset (Fin n)).card + 1) + 1 := by
          gcongr
          exact Finset.card_insert_le _ _
        _ ≤ 4 := by
          have hi' := Finset.card_insert_le x ({step.symm i} : Finset (Fin n))
          simp at hi'
          omega
    let free : Finset (Fin n) := Finset.univ \ forbidden
    have hfree : 1 < free.card := by
      have hc : free.card = n - forbidden.card := by
        dsimp only [free]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have valid_free {w : Fin n} (hw : w ∈ free) : w ≠ i ∧ w ≠ j ∧ w ≠ x ∧ w ≠ step.symm i := by
      simpa [free, forbidden] using hw
    obtain ⟨w₁, hw₁, w₂, hw₂, hww⟩ := Finset.one_lt_card.mp hfree
    have hwgood : ∃ w ∈ free, adj (cyc w) (cyc x) = true := by
      by_cases h₁ : adj (cyc w₁) (cyc x) = true
      · exact ⟨w₁, hw₁, h₁⟩
      · refine ⟨w₂, hw₂, ?_⟩
        by_contra h₂
        have hb₁ := Bool.eq_false_of_not_eq_true h₁
        have hb₂ := Bool.eq_false_of_not_eq_true h₂
        rw [hsym] at hb₁ hb₂
        apply hww
        apply cyc.injective
        exact huniq _ _ _ (fun h => (valid_free hw₁).2.2.1 (cyc.injective h))
          (fun h => (valid_free hw₂).2.2.1 (cyc.injective h)) hb₁ hb₂
    obtain ⟨w, hw, hwgood⟩ := hwgood
    obtain ⟨hwi, hwj, hwx, hwp⟩ := valid_free hw
    have hnextwi : step w ≠ i := fun h => hwp (step.eq_symm_apply.mpr h)
    have hnextwj : step w ≠ j := fun h => hwi (step.injective h)
    have hgood_i (t : Fin n) (hti : t ≠ i) (htj : t ≠ j) : adj (cyc i) (cyc t) = true := by
      by_contra ht
      exact htj (cyc.injective (huniq _ _ _ (fun h => hti (cyc.injective h))
        (fun h => hji (cyc.injective h)) (Bool.eq_false_of_not_eq_true ht) hbad))
    have hgood_j (t : Fin n) (hti : t ≠ i) (htj : t ≠ j) : adj (cyc j) (cyc t) = true := by
      by_contra ht
      apply hti
      apply cyc.injective
      exact huniq _ _ _ (fun h => htj (cyc.injective h)) (fun h => hji (cyc.injective h).symm)
        (Bool.eq_false_of_not_eq_true ht) (by rw [hsym]; exact hbad)
    let cyc' := (Equiv.swap j w).trans cyc
    have hcj : cyc' j = cyc w := by simp [cyc']
    have hcw : cyc' w = cyc j := by simp [cyc']
    have hcfix (u : Fin n) (huj : u ≠ j) (huw : u ≠ w) : cyc' u = cyc u := by
      simp [cyc', Equiv.swap_apply_of_ne_of_ne huj huw]
    have hi' : adj (cyc' i) (cyc' (step i)) = true := by
      change adj (cyc' i) (cyc' j) = true
      rw [hcfix i hji.symm hwi.symm, hcj]
      exact hgood_i w hwi hwj
    have all_changed_good (u : Fin n) (hu : u = j ∨ u = w ∨ step u = j ∨ step u = w) :
        adj (cyc' u) (cyc' (step u)) = true := by
      rcases hu with hu | hu | hu | hu
      · subst u
        rw [hcj, hcfix x hxj hwx.symm]
        exact hwgood
      · subst u
        rw [hcw, hcfix (step w) hnextwj (next_ne (by omega) w)]
        exact hgood_j _ hnextwi hnextwj
      · have he : u = i := step.injective hu
        simpa [he] using hi'
      · have hui : u ≠ i := fun he => hwj (hu.symm.trans (congrArg step he))
        have huj : u ≠ j := fun he => hwx (hu.symm.trans (congrArg step he))
        have huw : u ≠ w := fun he => next_ne (by omega) w ((congrArg step he).symm.trans hu)
        rw [hu, hcfix u huj huw, hcw, hsym]
        exact hgood_j u hui huj
    have hsubset : bad cyc' ⊆ (bad cyc).erase i := by
      intro u hu
      have hufalse := (Finset.mem_filter.mp hu).2
      have hu_ne_i : u ≠ i := by
        intro he
        subst u
        rw [hi'] at hufalse
        cases hufalse
      have hno : ¬(u = j ∨ u = w ∨ step u = j ∨ step u = w) := by
        intro h
        rw [all_changed_good u h] at hufalse
        cases hufalse
      push_neg at hno
      apply Finset.mem_erase.mpr
      refine ⟨hu_ne_i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rwa [hcfix u hno.1 hno.2.1, hcfix (step u) hno.2.2.1 hno.2.2.2] at hufalse
    have hi_mem : i ∈ bad cyc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
    have hstrict := (Finset.card_le_card hsubset).trans_lt (Finset.card_erase_lt_of_mem hi_mem)
    exact (not_lt_of_ge (hmin cyc')) hstrict
  refine ⟨cyc, cyc.bijective, ?_⟩
  intro i j hj
  have he : j = step i := Fin.ext (hj.trans (next_val (by omega) i).symm)
  exact he.symm ▸ hok i

theorem dirac_high_tough_chvatal_ok : DiracHighToughnessSmallNChvatalEliminatorSpec := by
  classical
  intro t n adj ht hn hsize _ hsym htough
  have cut (A : Finset (Fin n)) (u v : Fin n) (hu : u ∈ A) (hv : v ∈ A) (hne : v ≠ u)
      (hoff : ∀ x ∈ A, x ≠ u → adj u x = false) :
      2 * t ≤ ((n - A.card : ℕ) : ℝ) := by
    let S : Finset (Fin n) := Finset.univ \ A
    let label (x : Fin n) : Fin 2 := if x = u then 0 else 1
    have mem_compl (x : Fin n) : x ∉ S ↔ x ∈ A := by simp [S]
    have hc (c : Fin 2) : ∃ x, x ∉ S ∧ label x = c := by
      have hc : c = 0 ∨ c = 1 := by
        have hh := c.isLt
        rcases (show c.val = 0 ∨ c.val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hc with rfl | rfl
      · exact ⟨u, (mem_compl u).mpr hu, by simp [label]⟩
      · exact ⟨v, (mem_compl v).mpr hv, by simp [label, hne]⟩
    have hconst (x y : Fin n) (hx : x ∉ S) (hy : y ∉ S) (hxy : adj x y = true) : label x = label y := by
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · simp [label, hxu, hyu]
      · subst x
        rw [hoff y ((mem_compl y).mp hy) hyu] at hxy
        cases hxy
      · subst y
        rw [hsym, hoff x ((mem_compl x).mp hx) hxu] at hxy
        cases hxy
      · simp [label, hxu, hyu]
    have hc := htough 2 S label (by decide) hc hconst
    have hcardS : S.card = n - A.card := by
      rw [show S = Finset.univ \ A from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin]
    simpa [mul_comm, hcardS] using hc
  have huniq (u v w : Fin n) (hvu : v ≠ u) (hwu : w ≠ u)
      (hv : adj u v = false) (hw : adj u w = false) : v = w := by
    by_contra hvw
    have hcard : ({u,v,w} : Finset (Fin n)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hvw, hvu.symm, hwu.symm]
    have hcut := cut {u,v,w} u v (by simp) (by simp) hvu (by
      intro x hx hxu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hxu rfl).elim
      · exact hv
      · exact hw)
    rw [hcard, Nat.cast_sub hn] at hcut
    norm_num at hcut
    linarith
  by_cases hall : ∀ u v, u ≠ v → adj u v = true
  · refine ⟨id, Function.bijective_id, ?_⟩
    intro i j hj
    have he : j = finRotate n i := Fin.ext (hj.trans (next_val hn i).symm)
    exact hall i j (he ▸ (next_ne hn i).symm)
  · push_neg at hall
    obtain ⟨u, v, huv, huv'⟩ := hall
    have hcard : ({u,v} : Finset (Fin n)).card = 2 := by simp [Finset.card_insert_of_notMem, huv]
    have hc := cut {u,v} u v (by simp) (by simp) huv.symm (by
      intro x hx hxu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun he => (hxu he).elim) (fun he => he ▸ Bool.eq_false_of_not_eq_true huv'))
    rw [hcard, Nat.cast_sub (by omega : 2 ≤ n)] at hc
    norm_num at hc
    have hn6 : (6 : ℝ) ≤ n := by linarith
    exact cyclic_order_of_matching_complement (by exact_mod_cast hn6) adj hsym huniq

#print axioms dirac_high_tough_chvatal_ok

end ChvatalToughnessDag.DiracHighToughnessSmallNChvatalEliminator
