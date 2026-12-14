import CerecedaRecoloringDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Count

namespace CerecedaRecoloringDag.DegeneracyOneForestQuadraticEliminator

variable {V C : Type} [DecidableEq V]

def ProperOn (adj : V → V → Bool) (S : Finset V) (a : V → C) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, adj u v = true → a u ≠ a v

inductive Trail (adj : V → V → Bool) (S : Finset V) :
    (V → C) → (V → C) → List V → Prop where
  | nil {a} : ProperOn adj S a → Trail adj S a a []
  | cons {a b c u l} : u ∈ S → ProperOn adj S a →
      (∀ v, v ≠ u → a v = b v) → Trail adj S b c l → Trail adj S a c (u :: l)

omit [DecidableEq V] in
private theorem Trail.start {adj : V → V → Bool} {S : Finset V} {a b : V → C}
    {l : List V} (p : Trail adj S a b l) : ProperOn adj S a := by
  cases p with
  | nil hp => exact hp
  | cons _ hp _ _ => exact hp

private def put (x : V) (r : C) (a : V → C) (v : V) : C :=
  if v = x then r else a v

private theorem proper_put {adj : V → V → Bool} {S : Finset V}
    (loopless : ∀ u, adj u u = false) (sym : ∀ u v, adj u v = adj v u)
    {x : V} {r : C} {a : V → C}
    (ha : ProperOn adj (S.erase x) a)
    (hr : ∀ v ∈ S, adj x v = true → r ≠ a v) : ProperOn adj S (put x r a) := by
  intro u hu v hv e
  by_cases hx : u = x
  · subst u
    have hn : v ≠ x := by
      rintro rfl
      simp [loopless] at e
    simpa [put, hn] using hr v hv e
  by_cases hx' : v = x
  · subst v
    have e' : adj x u = true := (sym x u).trans e
    simpa [put, hx] using (hr u hu e').symm
  simpa [put, hx, hx'] using ha u (Finset.mem_erase.mpr ⟨hx, hu⟩) v
    (Finset.mem_erase.mpr ⟨hx', hv⟩) e

/-- Lift a trail through a vertex with at most one neighbor. The lift adds a
    move of that vertex only when the neighbor moves. -/
theorem counted_leaf_lift (adj : V → V → Bool) (S : Finset V) {x y : V}
    (hx : x ∈ S) (loopless : ∀ u, adj u u = false)
    (sym : ∀ u v, adj u v = adj v u)
    (unique : ∀ v ∈ S, adj x v = true → v = y)
    (fresh : ∀ a b : C, ∃ r, r ≠ a ∧ r ≠ b)
    {a b : V → C} {l : List V} (p : Trail adj (S.erase x) a b l)
    (r : C) (hr : ProperOn adj S (put x r a)) :
    ∃ (r' : C) (l' : List V), Trail adj S (put x r a) (put x r' b) l' ∧
      (∀ v, v ≠ x → l'.count v = l.count v) ∧ l'.count x ≤ l.count y := by
  induction p generalizing r with
  | nil _ =>
    exact ⟨r, [], .nil hr, fun _ _ => rfl, le_rfl⟩
  | @cons a c b u l hu ha hstep tail ih =>
    obtain ⟨hux, huS⟩ := Finset.mem_erase.mp hu
    by_cases huy : u = y
    · subst u
      obtain ⟨s, hs₁, hs₂⟩ := fresh (a y) (c y)
      have hp₁ : ProperOn adj S (put x s a) :=
        proper_put loopless sym ha (fun v hv e => (unique v hv e) ▸ hs₁)
      have hp₂ : ProperOn adj S (put x s c) :=
        proper_put loopless sym tail.start (fun v hv e => (unique v hv e) ▸ hs₂)
      obtain ⟨r', l', trail, hcount, hleaf⟩ := ih s hp₂
      refine ⟨r', x :: y :: l', .cons hx hr ?_ (.cons huS hp₁ ?_ trail), ?_, ?_⟩
      · intro v hv
        simp [put, hv]
      · intro v hv
        by_cases he : v = x
        · simp [put, he]
        · simpa [put, he] using hstep v hv
      · intro v hv
        rw [List.count_cons, List.count_cons, List.count_cons, hcount v hv]
        simp [(Ne.symm hv)]
      · simp [hux]
        omega
    · have hp₂ : ProperOn adj S (put x r c) := by
        apply proper_put loopless sym tail.start
        intro v hv e
        have hvx : v ≠ x := by
          rintro rfl
          simp [loopless] at e
        have hvu : v ≠ u := (unique v hv e) ▸ Ne.symm huy
        simpa [put, hvx, hstep v hvu] using hr x hx v hv e
      obtain ⟨r', l', trail, hcount, hleaf⟩ := ih r hp₂
      refine ⟨r', u :: l', .cons huS hr ?_ trail, ?_, ?_⟩
      · intro v hv
        by_cases he : v = x
        · simp [put, he]
        · simpa [put, he] using hstep v hv
      · intro v hv
        simp only [List.count_cons, hcount v hv]
      · simpa [List.count_cons, hux, huy] using hleaf

omit [DecidableEq V] in
private theorem Trail.finish {adj : V → V → Bool} {S : Finset V} {a b : V → C}
    {l : List V} (p : Trail adj S a b l) : ProperOn adj S b := by
  induction p with
  | nil hp => exact hp
  | cons _ _ _ _ ih => exact ih

omit [DecidableEq V] in
private theorem Trail.append {adj : V → V → Bool} {S : Finset V} {a b c : V → C}
    {l m : List V} (p : Trail adj S a b l) (p' : Trail adj S b c m) :
    Trail adj S a c (l ++ m) := by
  induction p with
  | nil _ => exact p'
  | cons hu ha hstep _ ih => exact .cons hu ha hstep (ih p')

private theorem trail_exists (adj : V → V → Bool)
    (loopless : ∀ u, adj u u = false) (sym : ∀ u v, adj u v = adj v u)
    (deg : ∀ S : Finset V, S.Nonempty →
      ∃ u ∈ S, (S.filter fun v => adj u v = true).card ≤ 1)
    (fresh : ∀ a b : C, ∃ r, r ≠ a ∧ r ≠ b)
    (S : Finset V) (a b : V → C) (ha : ProperOn adj S a) (hb : ProperOn adj S b)
    (hout : ∀ v, v ∉ S → a v = b v) :
    ∃ l, Trail adj S a b l ∧ ∀ v, l.count v ≤ S.card := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx, hd⟩ := deg S hS
      obtain ⟨y, hy⟩ : ∃ y, ∀ v ∈ S, adj x v = true → v = y := by
        by_cases hN : (S.filter fun v => adj x v = true).Nonempty
        · obtain ⟨y, hy⟩ := hN
          exact ⟨y, fun v hv hadj => Finset.card_le_one.mp hd _ (Finset.mem_filter.mpr
            ⟨hv, hadj⟩) _ hy⟩
        · exact ⟨x, fun v hv hadj => (hN ⟨v, Finset.mem_filter.mpr ⟨hv, hadj⟩⟩).elim⟩
      let lowerB := put x (a x) b
      have ha' : ProperOn adj (S.erase x) a :=
        fun u hu v hv => ha u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
      have hb' : ProperOn adj (S.erase x) lowerB := by
        intro u hu v hv e
        obtain ⟨hun, huS⟩ := Finset.mem_erase.mp hu
        obtain ⟨hvn, hvS⟩ := Finset.mem_erase.mp hv
        simpa [lowerB, put, hun, hvn] using hb u huS v hvS e
      have hout' (v) (hv : v ∉ S.erase x) : a v = lowerB v := by
        by_cases hvx : v = x
        · simp [lowerB, put, hvx]
        · have hvS : v ∉ S := fun hm => hv (Finset.mem_erase.mpr ⟨hvx, hm⟩)
          simpa [lowerB, put, hvx] using hout v hvS
      obtain ⟨l, trail, hn⟩ := ih (S.erase x) (Finset.erase_ssubset hx) a lowerB ha' hb' hout'
      have haa : put x (a x) a = a := by
        funext v
        by_cases hv : v = x <;> simp [put, hv]
      obtain ⟨r, l', trail', hc, hleaf⟩ := counted_leaf_lift adj S hx loopless sym hy fresh
        trail (a x) (haa.symm ▸ ha)
      rw [haa] at trail'
      have hcard := Finset.card_erase_add_one hx
      refine ⟨l' ++ [x], trail'.append (.cons hx trail'.finish ?_ (.nil hb)), ?_⟩
      · intro v hv
        simp [put, lowerB, hv]
      · intro v
        by_cases hv : v = x
        · subst v
          simpa [List.count_append] using
            (show l'.count x + 1 ≤ S.card by have := hn y; omega)
        · simpa [List.count_append, hc v hv, Ne.symm hv] using
            (show l.count v ≤ S.card by have := hn v; omega)
    · have hab : a = b := funext fun v => hout v (fun hm => hS ⟨v, hm⟩)
      subst b
      exact ⟨[], .nil ha, fun _ => Nat.zero_le _⟩

open scoped BigOperators

private theorem length_eq_sum_count [Fintype V] (l : List V) :
    l.length = ∑ v, l.count v := by
  classical
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.length_cons, List.count_cons, Finset.sum_add_distrib, ih]
    have hone : (∑ v : V, if u == v then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv
        simp [Ne.symm hv]
      · simp
    omega

omit [DecidableEq V] in
private theorem Trail.to_sequence [Fintype V] {adj : V → V → Bool} {S : Finset V}
    {a b : V → C} {l : List V} (p : Trail adj S a b l) :
    ∃ seq : ℕ → V → C, seq 0 = a ∧ seq l.length = b ∧
      (∀ t ≤ l.length, ProperOn adj S (seq t)) ∧
      (∀ t < l.length, ∃ u : V, ∀ v, v ≠ u → seq t v = seq (t + 1) v) := by
  induction p with
  | @nil a ha =>
    exact ⟨fun _ => a, rfl, rfl, fun _ _ => ha, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | @cons a c b u l _ ha hstep _ ih =>
    obtain ⟨prev, hstart, hend, hvalid, hmove⟩ := ih
    let seq : ℕ → V → C | 0 => a | t + 1 => prev t
    refine ⟨seq, rfl, hend, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => exact ha
      | succ t => exact hvalid t (by simpa using ht)
    · intro t ht
      cases t with
      | zero =>
        exact ⟨u, fun v hv => (hstep v hv).trans (congrFun hstart v).symm⟩
      | succ t => exact hmove t (by simpa using ht)

theorem deg1_forest_cereceda_ok :
    CerecedaRecoloringDag.Specs.DegeneracyOneForestQuadraticEliminatorSpec := by
  classical
  refine ⟨1, ?_⟩
  intro n k adj hk loopless sym deg a b ha hb
  have fresh (a b : Fin k) : ∃ r : Fin k, r ≠ a ∧ r ≠ b := by
    let S : Finset (Fin k) := {a, b}
    have hc : S.card ≤ 2 := by
      have := Finset.card_insert_le a ({b} : Finset (Fin k))
      simpa [S] using this
    have ht : S.card < (Finset.univ : Finset (Fin k)).card := by
      simpa using (show S.card < k by omega)
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
    exact ⟨r, by simpa [S] using hr⟩
  obtain ⟨l, p, hcount⟩ := trail_exists adj loopless sym deg fresh Finset.univ a b
    (fun u _ v _ => ha u v) (fun u _ v _ => hb u v) (by simp)
  obtain ⟨seq, hs, he, hvalid, hmove⟩ := p.to_sequence
  refine ⟨l.length, seq, ?_, hs, he, ?_, ?_⟩
  · rw [one_mul, length_eq_sum_count, pow_two]
    calc
      _ ≤ ∑ _v : Fin n, n := Finset.sum_le_sum (by simpa using hcount)
      _ = n * n := by simp
  · exact fun t ht u v => hvalid t ht u (Finset.mem_univ _) v (Finset.mem_univ _)
  · intro t ht
    obtain ⟨u, hu⟩ := hmove t ht
    apply Finset.card_le_one.mpr
    intro v hv w hw
    have hvu : v = u := by
      by_contra h
      exact (Finset.mem_filter.mp hv).2 (hu v h)
    have hwu : w = u := by
      by_contra h
      exact (Finset.mem_filter.mp hw).2 (hu w h)
    exact hvu.trans hwu.symm

end CerecedaRecoloringDag.DegeneracyOneForestQuadraticEliminator

#print axioms CerecedaRecoloringDag.DegeneracyOneForestQuadraticEliminator.counted_leaf_lift
#print axioms CerecedaRecoloringDag.DegeneracyOneForestQuadraticEliminator.deg1_forest_cereceda_ok
