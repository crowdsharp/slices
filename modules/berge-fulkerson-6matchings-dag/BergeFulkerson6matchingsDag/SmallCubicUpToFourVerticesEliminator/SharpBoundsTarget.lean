import BergeFulkerson6matchingsDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Sum

open scoped Classical BigOperators

namespace BergeFulkerson6matchingsDag.SmallCubicUpToFourVerticesEliminator

noncomputable def inside {n m : ℕ} (u v : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => u e ∈ S ∧ v e ∈ S)

noncomputable def across {n m : ℕ} (u v : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S))

theorem degree_sum {n m : ℕ} (u v : Fin m → Fin n) (S : Finset (Fin n))
    (hne : ∀ e, u e ≠ v e)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => u e = x ∨ v e = x)).card = 3) :
    3 * S.card = 2 * (inside u v S).card + (across u v S).card := by
  let inc (x : Fin n) (e : Fin m) : ℕ := if u e = x ∨ v e = x then 1 else 0
  have hrow (x : Fin n) : (∑ e, inc x e) = 3 := by
    rw [← hdeg x]
    simp only [inc]
    rw [← Finset.sum_filter]
    simp
  have hsplit (e : Fin m) (x : Fin n) :
      inc x e = (if u e = x then 1 else 0) + (if v e = x then 1 else 0) := by
    by_cases hu : u e = x <;> by_cases hv : v e = x
    · exact (hne e (hu.trans hv.symm)).elim
    all_goals simp [inc, hu, hv]
  have hcol (e : Fin m) : (∑ x ∈ S, inc x e) =
      2 * (if u e ∈ S ∧ v e ∈ S then 1 else 0) +
        (if (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S) then 1 else 0) := by
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases hu : u e ∈ S <;> by_cases hv : v e ∈ S <;> simp [hu, hv]
  calc
    3 * S.card = ∑ _x ∈ S, 3 := by simp [Nat.mul_comm]
    _ = ∑ x ∈ S, ∑ e, inc x e := Finset.sum_congr rfl (fun x _ => (hrow x).symm)
    _ = ∑ e, ∑ x ∈ S, inc x e := Finset.sum_comm
    _ = _ := by
      simp_rw [hcol]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [inside, across]

theorem opposite_internal_counts {m : ℕ} (u v : Fin m → Fin 4) (S : Finset (Fin 4))
    (hcard : S.card = 2) (hne : ∀ e, u e ≠ v e)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => u e = x ∨ v e = x)).card = 3) :
    (inside u v S).card = (inside u v (Finset.univ \ S)).card := by
  let T := Finset.univ \ S
  have hT : T.card = 2 := by
    simp [T, Finset.card_sdiff_of_subset (Finset.subset_univ S), hcard]
  have hAcross : across u v T = across u v S := by
    ext e
    simp only [across, T, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, not_not]
    tauto
  have hS := degree_sum u v S hne hdeg
  have hOpp := degree_sum u v T hne hdeg
  rw [hcard] at hS
  rw [hT, hAcross] at hOpp
  change (inside u v S).card = (inside u v T).card
  omega

private def duplicateIndex (r : Fin 6) : Fin 3 := ⟨r.val / 2, by omega⟩

private theorem duplicateIndex_card (j : Fin 3) :
    ((Finset.univ : Finset (Fin 6)).filter (fun r => duplicateIndex r = j)).card = 2 := by
  fin_cases j <;> decide

theorem cover_of_opposite_pairing {n m : ℕ} (u v : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = 3)
    (pair : S ≃ (Finset.univ \ S : Finset (Fin m)))
    (hop : ∀ e : S, ∀ x : Fin n,
      (u (pair e) = x ∨ v (pair e) = x) ↔ ¬ (u e = x ∨ v e = x)) :
    Specs.HasSixMatchingDoubleCover n m u v := by
  let en := S.equivFinOfCardEq hS
  let idx := duplicateIndex
  let M (r : Fin 6) (e : Fin m) : Bool :=
    decide (e = (en.symm (idx r)).val ∨ e = (pair (en.symm (idx r))).val)
  refine ⟨M, ?_, ?_⟩
  · intro r x
    let a := en.symm (idx r)
    let b := pair a
    have hob : (u b = x ∨ v b = x) ↔ ¬ (u a = x ∨ v a = x) := hop a x
    by_cases hx : u a = x ∨ v a = x
    · have he : (Finset.univ.filter (fun e => M r e = true ∧ (u e = x ∨ v e = x))) =
          {a.val} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change ((decide (e = a.val ∨ e = b.val) = true) ∧ _) ↔ _
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · exact ((hob.mp h) hx).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hx⟩
      simp [he]
    · have he : (Finset.univ.filter (fun e => M r e = true ∧ (u e = x ∨ v e = x))) =
          {b.val} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change ((decide (e = a.val ∨ e = b.val) = true) ∧ _) ↔ _
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · exact (hx h).elim
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hob.mpr hx⟩
      simp [he]
  · intro e
    have ht (j : Fin 3) : ((Finset.univ : Finset (Fin 6)).filter (fun r => idx r = j)).card = 2 := duplicateIndex_card j
    by_cases he : e ∈ S
    · let a : S := ⟨e, he⟩
      have hFilter : (Finset.univ.filter (fun r => M r e = true)) =
          (Finset.univ.filter (fun r => idx r = en a)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, decide_eq_true_eq]
        constructor
        · rintro (h | h)
          · rw [← en.apply_symm_apply (idx r)]
            congr 1
            exact Subtype.ext h.symm
          · have hbad := (Finset.mem_sdiff.mp (pair (en.symm (idx r))).property).2
            exact (hbad (h ▸ he)).elim
        · intro h
          exact Or.inl (by simp [h, a])
      rw [hFilter, ht]
    · let b : (Finset.univ \ S : Finset (Fin m)) := ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩⟩
      have hFilter : (Finset.univ.filter (fun r => M r e = true)) =
          (Finset.univ.filter (fun r => idx r = en (pair.symm b))) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, decide_eq_true_eq]
        constructor
        · rintro (h | h)
          · exact (he (h.symm ▸ (en.symm (idx r)).property)).elim
          · rw [← en.apply_symm_apply (idx r)]
            congr 1
            rw [← pair.symm_apply_apply (en.symm (idx r))]
            congr 1
            exact Subtype.ext h.symm
        · intro h
          exact Or.inr (by simp [h, b])
      rw [hFilter, ht]

private def vertexPair (i : Fin 3) : Finset (Fin 4) := {0, i.succ}

private def tag (a b : Fin 4) : Fin 3 :=
  if (a ∈ vertexPair 0 ↔ b ∈ vertexPair 0) then 0
  else if (a ∈ vertexPair 1 ↔ b ∈ vertexPair 1) then 1 else 2

private theorem tag_inside : ∀ a b : Fin 4, ∀ i : Fin 3, a ≠ b →
    (((a = 0 ∨ b = 0) ∧ tag a b = i) ↔ (a ∈ vertexPair i ∧ b ∈ vertexPair i)) := by
  decide

private theorem tag_outside : ∀ a b : Fin 4, ∀ i : Fin 3, a ≠ b →
    (((a ≠ 0 ∧ b ≠ 0) ∧ tag a b = i) ↔ (a ∉ vertexPair i ∧ b ∉ vertexPair i)) := by
  decide

private theorem tag_opposite : ∀ a b c d : Fin 4, a ≠ b → c ≠ d →
    (a = 0 ∨ b = 0) → c ≠ 0 → d ≠ 0 → tag a b = tag c d →
    ∀ x : Fin 4, (c = x ∨ d = x) ↔ ¬ (a = x ∨ b = x) := by
  decide

private def fiberEquiv {α β : Type*} {S T : Finset α} {f : α → β} {i : β}
    (h : ∀ e, e ∈ T ↔ e ∈ S ∧ f e = i) : {e : S // f e = i} ≃ T where
  toFun e := ⟨e.val.val, (h _).2 ⟨e.val.property, e.property⟩⟩
  invFun e := ⟨⟨e.val, ((h _).1 e.property).1⟩, ((h _).1 e.property).2⟩
  left_inv e := rfl
  right_inv e := rfl

private theorem four_vertices {m : ℕ} (u v : Fin m → Fin 4)
    (hne : ∀ e, u e ≠ v e)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => u e = x ∨ v e = x)).card = 3) :
    Specs.HasSixMatchingDoubleCover 4 m u v := by
  let S := Finset.univ.filter (fun e => u e = 0 ∨ v e = 0)
  let R := Finset.univ \ S
  let label (e : Fin m) := tag (u e) (v e)
  let leftEquiv (i : Fin 3) : {e : S // label e = i} ≃ inside u v (vertexPair i) := by
    apply fiberEquiv
    intro e
    simp only [inside, S, label, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (tag_inside (u e) (v e) i (hne e)).symm
  let rightEquiv (i : Fin 3) : {e : R // label e = i} ≃ inside u v (Finset.univ \ vertexPair i) := by
    apply fiberEquiv
    intro e
    simp only [inside, R, S, label, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, not_or]
    exact (tag_outside (u e) (v e) i (hne e)).symm
  let fib (i : Fin 3) : {e : S // label e = i} ≃ {e : R // label e = i} := by
    apply (leftEquiv i).trans
    refine (Finset.equivOfCardEq ?_).trans (rightEquiv i).symm
    have hzero : (0 : Fin 4) ≠ i.succ := by
      intro h
      have he : (0 : ℕ) = i.val + 1 := congrArg Fin.val h
      omega
    exact opposite_internal_counts u v (vertexPair i) (Finset.card_pair hzero) hne hdeg
  let pairing : S ≃ R := (Equiv.sigmaFiberEquiv (fun e : S => label e)).symm.trans
    ((Equiv.sigmaCongrRight fib).trans (Equiv.sigmaFiberEquiv (fun e : R => label e)))
  refine cover_of_opposite_pairing u v S (hdeg 0) pairing ?_
  intro e x
  have he : u e = 0 ∨ v e = 0 := (Finset.mem_filter.mp e.property).2
  have hnot : u (pairing e) ≠ 0 ∧ v (pairing e) ≠ 0 := by
    have h := (Finset.mem_sdiff.mp (pairing e).property).2
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] using h
  have hlabel : label (pairing e) = label e := (fib (label e) ⟨e, rfl⟩).property
  exact tag_opposite _ _ _ _ (hne e) (hne (pairing e)) he hnot.1 hnot.2 hlabel.symm x

theorem small_cubic_four_vertices_bf_ok : Specs.SmallCubicUpToFourVerticesEliminatorSpec := by
  intro n m u v hn hne hdeg _
  have hshake : 2 * m = 3 * n := by
    have hs := degree_sum u v Finset.univ hne hdeg
    unfold inside across at hs
    simp at hs
    exact hs.symm
  have hc : n = 0 ∨ n = 2 ∨ n = 4 := by omega
  rcases hc with rfl | rfl | rfl
  · have hm : m = 0 := by omega
    subst m
    exact ⟨fun _ => Fin.elim0, fun _ x => x.elim0, fun e => e.elim0⟩
  · have hm : m = 3 := by omega
    subst m
    let M (r : Fin 6) (e : Fin 3) : Bool := decide (e = duplicateIndex r)
    refine ⟨M, ?_, ?_⟩
    · intro r x
      have hAll (e : Fin 3) : u e = x ∨ v e = x := by
        have h : ∀ a b x : Fin 2, a ≠ b → a = x ∨ b = x := by decide
        exact h _ _ _ (hne e)
      have hfilter : (Finset.univ.filter (fun e => M r e = true ∧ (u e = x ∨ v e = x))) =
          {duplicateIndex r} := by
        ext e
        simp [M, hAll]
      simp [hfilter]
    · intro e
      have heq : (Finset.univ.filter (fun r => M r e = true)) =
          (Finset.univ.filter (fun r => duplicateIndex r = e)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, decide_eq_true_eq]
        exact eq_comm
      rw [heq]
      exact duplicateIndex_card e
  · exact four_vertices u v hne hdeg

end BergeFulkerson6matchingsDag.SmallCubicUpToFourVerticesEliminator
