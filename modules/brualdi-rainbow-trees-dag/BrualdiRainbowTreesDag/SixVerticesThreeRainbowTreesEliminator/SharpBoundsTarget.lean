import BrualdiRainbowTreesDag.Specs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

namespace BrualdiRainbowTreesDag.SixVerticesThreeRainbowTreesEliminator

private def mate (k : Fin 3) (x : Fin 6) : Fin 6 :=
  match x.val, k.val with
  | 0, _ => 1
  | 1, _ => 0
  | 2, 0 => 3
  | 2, 1 => 4
  | 2, _ => 5
  | 3, 0 => 2
  | 3, 1 => 5
  | 3, _ => 4
  | 4, 0 => 5
  | 4, 1 => 2
  | 4, _ => 3
  | _, 0 => 4
  | _, 1 => 3
  | _, _ => 2

private theorem matching_shape (p : Fin 6 → Fin 6 → Prop)
    (hne : ∀ a b, p a b → a ≠ b) (hs : ∀ a b, p a b → p b a)
    (hm : ∀ a, ∃! b, p a b) (h01 : p 0 1) :
    ∃ k : Fin 3, ∀ a b, p a b ↔ mate k a = b := by
  classical
  let f (a : Fin 6) := (hm a).exists.choose
  have hf (a : Fin 6) : p a (f a) := (hm a).exists.choose_spec
  have hchar (a b : Fin 6) : p a b ↔ f a = b := by
    refine ⟨fun hab => ?_, fun h => h ▸ hf a⟩
    exact (ExistsUnique.unique (hm a) (hf a) hab)
  have hinv (a : Fin 6) : f (f a) = a := (hchar (f a) a).mp (hs a (f a) (hf a))
  have hi : Function.Injective f := fun a b h => (hinv a).symm.trans ((congrArg f h).trans (hinv b))
  have h10 := (hchar 1 0).mp (hs 0 1 h01)
  have h01 := (hchar 0 1).mp h01
  have never (a : Fin 6) : f a ≠ a := fun h => hne a a ((hchar a a).mpr h) rfl
  have apart {a b c : Fin 6} (hab : a ≠ b) (hbc : f b = c) : f a ≠ c :=
    fun h => hab (hi (h.trans hbc.symm))
  have hc : f 2 = 3 ∨ f 2 = 4 ∨ f 2 = 5 := by
    have h0 := apart (a := 2) (by decide) h10
    have h1 := apart (a := 2) (by decide) h01
    have h2 := never 2
    omega
  suffices ∃ k : Fin 3, ∀ a, f a = mate k a by
    obtain ⟨k, hk⟩ := this
    exact ⟨k, fun a b => (hchar a b).trans (by rw [hk a])⟩
  rcases hc with h23 | h24 | h25
  · have h32 : f 3 = 2 := by simpa only [h23] using hinv 2
    have h45 : f 4 = 5 := by
      have h0 := apart (a := 4) (by decide) h10
      have h1 := apart (a := 4) (by decide) h01
      have h2 := apart (a := 4) (by decide) h32
      have h3 := apart (a := 4) (by decide) h23
      have h4 := never 4
      omega
    have h54 : f 5 = 4 := by simpa only [h45] using hinv 4
    refine ⟨0, ?_⟩
    intro a
    fin_cases a <;> first | exact h01 | exact h10 | exact h23 | exact h32 | exact h45 | exact h54
  · have h42 : f 4 = 2 := by simpa only [h24] using hinv 2
    have h35 : f 3 = 5 := by
      have h0 := apart (a := 3) (by decide) h10
      have h1 := apart (a := 3) (by decide) h01
      have h2 := apart (a := 3) (by decide) h42
      have h3 := never 3
      have h4 := apart (a := 3) (by decide) h24
      omega
    have h53 : f 5 = 3 := by simpa only [h35] using hinv 3
    refine ⟨1, ?_⟩
    intro a
    fin_cases a <;> first | exact h01 | exact h10 | exact h24 | exact h35 | exact h42 | exact h53
  · have h52 : f 5 = 2 := by simpa only [h25] using hinv 2
    have h34 : f 3 = 4 := by
      have h0 := apart (a := 3) (by decide) h10
      have h1 := apart (a := 3) (by decide) h01
      have h2 := apart (a := 3) (by decide) h52
      have h3 := never 3
      have h5 := apart (a := 3) (by decide) h25
      omega
    have h43 : f 4 = 3 := by simpa only [h34] using hinv 3
    refine ⟨2, ?_⟩
    intro a
    fin_cases a <;> first | exact h01 | exact h10 | exact h25 | exact h34 | exact h43 | exact h52

private def reorder (c : Fin 5) : Equiv.Perm (Fin 6) := Equiv.swap 1 c.succ

private def edgeOf (k : Fin 3) (c : Fin 5) (u v : Fin 6) : Bool :=
  decide (mate k ((reorder c).symm u) = (reorder c).symm v)

private theorem normalized_matching (col : Fin 6 → Fin 6 → Fin 5)
    (hs : ∀ u v, col u v = col v u)
    (hu : ∀ u c, ∃! v, v ≠ u ∧ col u v = c)
    (c : Fin 5) :
    ∃ k, ∀ u v, (u ≠ v ∧ col u v = col 0 c.succ) ↔ edgeOf k c u v = true := by
  let s := reorder c
  let p (u v : Fin 6) := s v ≠ s u ∧ col (s u) (s v) = col 0 c.succ
  have hz : s 0 = 0 := by
    have h : (0 : Fin 6) ≠ c.succ := Ne.symm (Fin.succ_ne_zero _)
    exact Equiv.swap_apply_of_ne_of_ne (by decide) h
  have ho : s 1 = c.succ := Equiv.swap_apply_left 1 _
  have hp : ∀ a, ∃! b, p a b := by
    intro a
    obtain ⟨b, hb, huniq⟩ := hu (s a) (col 0 c.succ)
    refine ⟨s.symm b, ?_, ?_⟩
    · simpa only [p, Equiv.apply_symm_apply] using hb
    · intro y hy
      exact s.injective ((huniq (s y) hy).trans (s.apply_symm_apply b).symm)
  have hn (a b : Fin 6) (h : p a b) : a ≠ b := fun e => h.1 (congrArg s e.symm)
  have hsym (a b : Fin 6) (h : p a b) : p b a := ⟨h.1.symm, (hs _ _).trans h.2⟩
  have h01 : p 0 1 := by
    simp only [p, hz, ho, and_true]
    exact Fin.succ_ne_zero c
  obtain ⟨k, hk⟩ := matching_shape p hn hsym hp h01
  refine ⟨k, fun u v => ?_⟩
  simpa only [p, Equiv.apply_symm_apply, edgeOf, decide_eq_true_eq, ne_comm] using
    hk (s.symm u) (s.symm v)


private structure Code where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  d : Fin 3
  e : Fin 3

private def Code.atColor (C : Code) (i : Fin 5) : Fin 3 :=
  match i.val with
  | 0 => C.a
  | 1 => C.b
  | 2 => C.c
  | 3 => C.d
  | _ => C.e

private theorem Code.atColor_tabulate (f : Fin 5 → Fin 3) (i : Fin 5) :
    (Code.mk (f 0) (f 1) (f 2) (f 3) (f 4)).atColor i = f i := by
  fin_cases i <;> rfl

private def codes : List Code := do
  let a ← List.finRange 3
  let b ← List.finRange 3
  let c ← List.finRange 3
  let d ← List.finRange 3
  let e ← List.finRange 3
  pure ⟨a, b, c, d, e⟩

private theorem mem_codes (C : Code) : C ∈ codes := by
  rcases C with ⟨a, b, c, d, e⟩
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨b, List.mem_finRange _, List.mem_flatMap.mpr ⟨c, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨d, List.mem_finRange _, List.mem_map.mpr
        ⟨e, List.mem_finRange _, rfl⟩⟩⟩⟩⟩

private abbrev Pair := Fin 6 × Fin 6

private def edges : List Pair := (List.finRange 6).flatMap fun u =>
  ((List.finRange 6).filter fun v => decide (u < v)).map fun v => (u, v)

private theorem mem_edges (p : Pair) : p ∈ edges ↔ p.1 < p.2 := by
  rcases p with ⟨u, v⟩
  simp [edges, List.mem_flatMap, List.mem_finRange]

private def single {α : Type} : List α → Bool
  | [_] => true
  | _ => false

private theorem eq_singleton {α : Type} {xs : List α} (h : single xs = true) :
    ∃ x, xs = [x] := by
  cases xs with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil => exact ⟨a, rfl⟩
    | cons b t => contradiction

private def valid (C : Code) : Bool := edges.all fun p =>
  single ((List.finRange 5).filter fun c => edgeOf (C.atColor c) c p.1 p.2)

-- Check only the perfect-matching choices, using lists of small concrete values.
set_option maxRecDepth 2000 in
private theorem valid_codes :
    codes.filter valid = [⟨0, 1, 1, 2, 2⟩, ⟨0, 2, 2, 1, 1⟩, ⟨1, 0, 2, 0, 2⟩, ⟨1, 2, 0, 2, 0⟩, ⟨2, 0, 1, 1, 0⟩, ⟨2, 1, 0, 0, 1⟩] := rfl

private def ownerFrom (zero one : List Pair) (u v : Fin 6) : Fin 3 :=
  let p := (min u v, max u v)
  if zero.contains p then 0 else if one.contains p then 1 else 2

private theorem ownerFrom_symm (zero one : List Pair) (u v : Fin 6) :
    ownerFrom zero one u v = ownerFrom zero one v u := by
  simp only [ownerFrom, min_comm u v, max_comm u v]

private def rainbow (C : Code) (owner : Fin 6 → Fin 6 → Fin 3) : Bool :=
  (List.finRange 3).all fun r => (List.finRange 5).all fun c => single (edges.filter
    fun p => decide (owner p.1 p.2 = r) && edgeOf (C.atColor c) c p.1 p.2)

private abbrev Step (owner : Fin 6 → Fin 6 → Fin 3) (r : Fin 3) (u v : Fin 6) : Prop :=
  u ≠ v ∧ owner u v = r

private theorem reach_all (owner : Fin 6 → Fin 6 → Fin 3)
    (hs : ∀ u v, owner u v = owner v u)
    (h : ∀ r v, Relation.ReflTransGen (Step owner r) 0 v)
    (r : Fin 3) (u v : Fin 6) : Relation.ReflTransGen (Step owner r) u v := by
  have reverse {w : Fin 6} (p : Relation.ReflTransGen (Step owner r) 0 w) :
      Relation.ReflTransGen (Step owner r) w 0 := by
    induction p with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.head ⟨hab.1.symm, (hs b a).trans hab.2⟩
  exact (reverse (h r u)).trans (h r v)

private theorem rainbow_unique (C : Code) (owner : Fin 6 → Fin 6 → Fin 3)
    (h : rainbow C owner = true) (r : Fin 3) (c : Fin 5) :
    ∃! p : {q : Pair // q.1 < q.2},
      owner p.val.1 p.val.2 = r ∧ edgeOf (C.atColor c) c p.val.1 p.val.2 = true := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp h r (List.mem_finRange r))
    c (List.mem_finRange c)
  obtain ⟨p, hp⟩ := eq_singleton H
  have member (e : Pair) : e ∈ edges.filter
      (fun q => decide (owner q.1 q.2 = r) && edgeOf (C.atColor c) c q.1 q.2) ↔
      e.1 < e.2 ∧ owner e.1 e.2 = r ∧ edgeOf (C.atColor c) c e.1 e.2 = true := by
    simp only [List.mem_filter, mem_edges, Bool.and_eq_true, decide_eq_true_eq]
  have he := (member p).mp (hp ▸ List.mem_singleton_self p)
  refine ⟨⟨p, he.1⟩, he.2, ?_⟩
  intro q hq
  apply Subtype.ext
  have hqmem := (member q.val).mpr ⟨q.prop, hq⟩
  simpa only [hp, List.mem_singleton] using hqmem

private theorem checked_partition (C : Code) (hv : valid C = true) :
    ∃ owner : Fin 6 → Fin 6 → Fin 3,
      (∀ u v, owner u v = owner v u) ∧
      rainbow C owner = true ∧ ∀ r v, Relation.ReflTransGen (Step owner r) 0 v := by
  have h := List.mem_filter.mpr ⟨mem_codes C, hv⟩
  rw [valid_codes] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst C
    let owner := ownerFrom [(0, 1), (0, 2), (0, 3), (2, 5), (3, 4)] [(2, 3), (1, 4), (1, 5), (0, 4), (1, 2)]
    refine ⟨owner, ownerFrom_symm _ _, rfl, ?_⟩
    intro r v
    fin_cases r <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)) (by decide : Step owner 0 3 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)) (by decide : Step owner 0 2 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)) (by decide : Step owner 1 1 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)) (by decide : Step owner 1 1 2)) (by decide : Step owner 1 2 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)) (by decide : Step owner 1 1 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)) (by decide : Step owner 2 3 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 4)) (by decide : Step owner 2 4 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)
  · subst C
    let owner := ownerFrom [(0, 1), (0, 2), (0, 3), (3, 5), (2, 4)] [(2, 3), (1, 5), (1, 4), (0, 4), (1, 3)]
    refine ⟨owner, ownerFrom_symm _ _, rfl, ?_⟩
    intro r v
    fin_cases r <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)) (by decide : Step owner 0 2 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)) (by decide : Step owner 0 3 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)) (by decide : Step owner 1 1 3)) (by decide : Step owner 1 3 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)) (by decide : Step owner 1 1 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)) (by decide : Step owner 1 1 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 2)) (by decide : Step owner 2 2 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 4)) (by decide : Step owner 2 4 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)
  · subst C
    let owner := ownerFrom [(0, 1), (0, 2), (0, 3), (1, 5), (3, 4)] [(2, 4), (1, 3), (2, 5), (0, 4), (1, 2)]
    refine ⟨owner, ownerFrom_symm _ _, rfl, ?_⟩
    intro r v
    fin_cases r <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)) (by decide : Step owner 0 3 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)) (by decide : Step owner 0 1 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)) (by decide : Step owner 1 2 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)) (by decide : Step owner 1 2 1)) (by decide : Step owner 1 1 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)) (by decide : Step owner 1 2 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 4)) (by decide : Step owner 2 4 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)) (by decide : Step owner 2 3 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)
  · subst C
    let owner := ownerFrom [(0, 1), (0, 2), (0, 3), (2, 5), (1, 4)] [(2, 4), (1, 5), (4, 5), (0, 4), (2, 3)]
    refine ⟨owner, ownerFrom_symm _ _, rfl, ?_⟩
    intro r v
    fin_cases r <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)) (by decide : Step owner 0 1 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)) (by decide : Step owner 0 2 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 5)) (by decide : Step owner 1 5 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)) (by decide : Step owner 1 2 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)) (by decide : Step owner 2 3 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)) (by decide : Step owner 2 3 1)) (by decide : Step owner 2 1 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)) (by decide : Step owner 2 3 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)
  · subst C
    let owner := ownerFrom [(0, 1), (0, 2), (0, 3), (3, 5), (1, 4)] [(2, 5), (1, 3), (2, 4), (0, 4), (2, 3)]
    refine ⟨owner, ownerFrom_symm _ _, rfl, ?_⟩
    intro r v
    fin_cases r <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)) (by decide : Step owner 0 1 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)) (by decide : Step owner 0 3 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)) (by decide : Step owner 1 2 3)) (by decide : Step owner 1 3 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)) (by decide : Step owner 1 2 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 2)) (by decide : Step owner 1 2 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 1)) (by decide : Step owner 2 1 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 4)) (by decide : Step owner 2 4 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)
  · subst C
    let owner := ownerFrom [(0, 1), (0, 2), (0, 3), (1, 5), (2, 4)] [(2, 5), (1, 4), (4, 5), (0, 4), (1, 3)]
    refine ⟨owner, ownerFrom_symm _ _, rfl, ?_⟩
    intro r v
    fin_cases r <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 2)) (by decide : Step owner 0 2 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 0 0 1)) (by decide : Step owner 0 1 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 5)) (by decide : Step owner 1 5 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 1)) (by decide : Step owner 1 1 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 1 0 4)) (by decide : Step owner 1 4 5)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)) (by decide : Step owner 2 3 2)) (by decide : Step owner 2 2 1)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)) (by decide : Step owner 2 3 2)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)) (by decide : Step owner 2 5 3)) (by decide : Step owner 2 3 4)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) (by decide : Step owner 2 0 5)

theorem m3_k6_brualdi_rainbow_ok : Specs.SixVerticesThreeRainbowTreesEliminatorSpec := by
  classical
  intro col hs hu
  let star (c : Fin 5) := col 0 c.succ
  have hstar : Function.Injective star := by
    intro a b hab
    apply Fin.succ_injective _
    exact ExistsUnique.unique (hu 0 (star b)) ⟨Fin.succ_ne_zero _, hab⟩
      ⟨Fin.succ_ne_zero _, rfl⟩
  choose f hf using normalized_matching col hs hu
  let C := Code.mk (f 0) (f 1) (f 2) (f 3) (f 4)
  have characterize (c : Fin 5) (u v : Fin 6) :
      (u ≠ v ∧ col u v = star c) ↔ edgeOf (C.atColor c) c u v = true := by
    simpa only [C, Code.atColor_tabulate] using hf c u v
  have hv : valid C = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective hstar (col p.1 p.2)
    have hneq := ne_of_lt (mem_edges p |>.mp hp)
    have hfilter : (List.finRange 5).filter (fun i => edgeOf (C.atColor i) i p.1 p.2) =
        (List.finRange 5).filter (fun i => decide (i = c)) := by
      refine List.filter_congr fun i _ => ?_
      apply Bool.eq_iff_iff.mpr
      rw [← characterize, decide_eq_true_eq]
      exact ⟨fun eq => hstar (eq.2.symm.trans hc.symm), fun eq => ⟨hneq, eq ▸ hc.symm⟩⟩
    rw [hfilter]
    fin_cases c <;> rfl
  obtain ⟨owner, ho, hR, hr⟩ := checked_partition C hv
  refine ⟨owner, ho, ?_, reach_all owner ho hr⟩
  intro r c
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hstar c
  rw [← hi]
  obtain ⟨p, hp, huniq⟩ := rainbow_unique C owner hR r i
  refine ⟨p, ⟨hp.1, ((characterize i p.val.1 p.val.2).mpr hp.2).2⟩, ?_⟩
  intro q hq
  exact huniq q ⟨hq.1, (characterize i q.val.1 q.val.2).mp ⟨ne_of_lt q.prop, hq.2⟩⟩

#print axioms m3_k6_brualdi_rainbow_ok
end BrualdiRainbowTreesDag.SixVerticesThreeRainbowTreesEliminator
