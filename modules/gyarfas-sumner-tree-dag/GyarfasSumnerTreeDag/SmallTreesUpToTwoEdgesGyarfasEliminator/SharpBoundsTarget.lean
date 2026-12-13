import GyarfasSumnerTreeDag.Specs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation

open scoped Classical

namespace GyarfasSumnerTreeDag.SmallTreesUpToTwoEdgesGyarfasEliminator

private def rankIn {n : ℕ} (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (· < v)).card

private theorem rank_lt_of_mem {n : ℕ} (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) :
    rankIn S v < S.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have hp : v ∈ S.filter (· < v) := h.symm ▸ hv
  exact (lt_irrefl v) (Finset.mem_filter.mp hp).2

private theorem rank_strict {n : ℕ} (S : Finset (Fin n)) (u v : Fin n) (hu : u ∈ S) (h : u < v) :
    rankIn S u < rankIn S v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hS, hxu⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hS, hxu.trans h⟩
  · intro he
    have hm : u ∈ S.filter (· < v) := Finset.mem_filter.mpr ⟨hu, h⟩
    exact (lt_irrefl u) ((Finset.mem_filter.mp (he.symm ▸ hm : u ∈ S.filter (· < u))).2)

private theorem color_clusters {n ω : ℕ} (G : Fin n → Fin n → Bool)
    (hd : ∀ u, G u u = false) (hs : ∀ u v, G u v = G v u)
    (hcl : ¬ ∃ S : Finset (Fin n), S.card = ω + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G u v = true)
    (htrans : ∀ u v w, G u v = true → G v w = true → u ≠ w → G u w = true) :
    ∃ col : Fin n → Fin ω, ∀ u v, G u v = true → col u ≠ col v := by
  let R := fun u v : Fin n => u = v ∨ G u v = true
  have rs (u v : Fin n) (h : R u v) : R v u := by
    rcases h with e | e
    · exact Or.inl e.symm
    · exact Or.inr ((hs v u).trans e)
  have rt (u v w : Fin n) (h₁ : R u v) (h₂ : R v w) : R u w := by
    rcases h₁ with rfl | h₁
    · exact h₂
    rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    by_cases h : u = w
    · exact Or.inl h
    · exact Or.inr (htrans u v w h₁ h₂ h)
  let S (u : Fin n) : Finset (Fin n) := Finset.univ.filter (R u)
  have hmem (u x : Fin n) : x ∈ S u ↔ R u x := by simp [S]
  have hsame (u v : Fin n) (h : R u v) : S u = S v := by
    ext x
    simp only [hmem]
    exact ⟨rt _ _ _ (rs _ _ h), rt _ _ _ h⟩
  have hbound (u : Fin n) : (S u).card ≤ ω := by
    by_contra hb
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (show ω + 1 ≤ (S u).card by omega)
    refine hcl ⟨A,hcard, ?_⟩
    intro a ha b hb h
    have ha' := (hmem u a).mp (hA ha)
    have hb' := (hmem u b).mp (hA hb)
    exact (rt a u b (rs u a ha') hb').resolve_left h
  have hself (u : Fin n) : u ∈ S u := (hmem u u).mpr (Or.inl rfl)
  let col (u : Fin n) : Fin ω := ⟨rankIn (S u) u, (rank_lt_of_mem _ _ (hself u)).trans_le (hbound u)⟩
  refine ⟨col, ?_⟩
  intro u v huv he
  have hne : u ≠ v := by rintro rfl; simp [hd] at huv
  have heq := congrArg Fin.val he
  change rankIn (S u) u = rankIn (S v) v at heq
  have hS := hsame u v (Or.inr huv)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← hS] at heq
    exact (rank_strict (S u) u v (hself u) h).ne heq
  · rw [hS] at heq
    exact (rank_strict (S v) v u (hself v) h).ne heq.symm

private def path3 (i j : Fin 3) : Bool :=
  decide (i ≠ j ∧ (i = 1 ∨ j = 1))

private def triangle (a b c : Bool) (i j : Fin 3) : Bool :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then b
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then c else false

private theorem two_edges_shape (a b c : Bool)
    (hh : (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun e => e.1 < e.2 ∧ triangle a b c e.1 e.2 = true)).card = 2)) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i j, triangle a b c i j = path3 (e i) (e j) := by
  cases a <;> cases b <;> cases c
  · exfalso; revert hh; decide
  · exfalso; revert hh; decide
  · exfalso; revert hh; decide
  · exact ⟨Equiv.swap 2 1, by decide⟩
  · exfalso; revert hh; decide
  · exact ⟨Equiv.refl _, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide⟩
  · exfalso; revert hh; decide

private theorem tree_two_edges_shape (T : Fin 3 → Fin 3 → Bool)
    (hd : ∀ i, T i i = false) (hs : ∀ i j, T i j = T j i)
    (hh : (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun e => e.1 < e.2 ∧ T e.1 e.2 = true)).card = 2)) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i j, T i j = path3 (e i) (e j) := by
  have h : T = triangle (T 0 1) (T 0 2) (T 1 2) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [triangle, hd, hs 1 0, hs 2 0, hs 2 1]
  rw [h] at hh ⊢
  exact two_edges_shape _ _ _ hh

private theorem induced_three_of_open_wedge {n : ℕ} (G : Fin n → Fin n → Bool)
    (hd : ∀ i, G i i = false) (hs : ∀ i j, G i j = G j i)
    {u v w : Fin n} (huv : G u v = true) (hvw : G v w = true)
    (huw : G u w ≠ true) (hne : u ≠ w) :
    ∃ f : Fin 3 → Fin n, Function.Injective f ∧ ∀ i j, G (f i) (f j) = path3 i j := by
  let f : Fin 3 → Fin n := ![u,v,w]
  have hn₁ : u ≠ v := by rintro rfl; simp [hd] at huv
  have hn₂ : v ≠ w := by rintro rfl; simp [hd] at hvw
  have hvu : G v u = true := (hs v u).trans huv
  have hwv : G w v = true := (hs w v).trans hvw
  have huwf : G u w = false := Bool.eq_false_of_not_eq_true huw
  have hwuf : G w u = false := (hs w u).trans huwf
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [f, Ne.symm hn₁, Ne.symm hn₂, Ne.symm hne]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [f, path3, hd, huv, hvw, hvu, hwv, huwf, hwuf]

private theorem transitive_edges_of_no_induced_two_edge_tree {n : ℕ}
    (G : Fin n → Fin n → Bool) (T : Fin 3 → Fin 3 → Bool)
    (hdG : ∀ i, G i i = false) (hsG : ∀ i j, G i j = G j i)
    (hdT : ∀ i, T i i = false) (hsT : ∀ i j, T i j = T j i)
    (hh : (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun e => e.1 < e.2 ∧ T e.1 e.2 = true)).card = 2))
    (hforbid : ¬ ∃ f : Fin 3 → Fin n, Function.Injective f ∧ ∀ i j, G (f i) (f j) = T i j) :
    ∀ u v w, G u v = true → G v w = true → u ≠ w → G u w = true := by
  intro u v w huv hvw huw
  by_contra h
  obtain ⟨f, hf, hadj⟩ := induced_three_of_open_wedge G hdG hsG huv hvw h huw
  obtain ⟨e, he⟩ := tree_two_edges_shape T hdT hsT hh
  exact hforbid ⟨f ∘ e, hf.comp e.injective, fun i j => (hadj (e i) (e j)).trans (he i j).symm⟩
theorem m_le2_trees_gs_ok : GyarfasSumnerTreeDag.Specs.SmallTreesUpToTwoEdgesGyarfasEliminatorSpec := by
  intro m ω T hm hω hdT hsT hcard hwalk n G hdG hsG hcl hforbid
  interval_cases m
  · refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro u v _
    exfalso
    apply hforbid
    refine ⟨fun _ => u, fun i j _ => Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega), ?_⟩
    intro i j
    have he : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    subst j
    exact (hdG u).trans (hdT i).symm
  · obtain ⟨L,w,hL,h0,h1,hw⟩ := hwalk 0 1
    have hn : L ≠ 0 := by
      intro h
      subst L
      exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
    have hL' : L = 1 := by omega
    subst L
    have ht : T 0 1 = true := by simpa only [Nat.zero_add,h0,h1] using hw 0 (by decide)
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro u v h
    have hne : u ≠ v := by rintro rfl; simp [hdG] at h
    let f : Fin 2 → Fin n := ![u,v]
    exfalso
    apply hforbid
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm hne]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [f, hdG, hdT, h, ht, hsG v u, hsT 1 0]
  · exact color_clusters G hdG hsG hcl (transitive_edges_of_no_induced_two_edge_tree G T hdG hsG hdT hsT hcard hforbid)

end GyarfasSumnerTreeDag.SmallTreesUpToTwoEdgesGyarfasEliminator
