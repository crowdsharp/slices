import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/- This target transports the verified Robbins-cut construction from
   CrowdSharp module record #6507, credited to albenweeks.
   https://crowdsharp.org/api/modules/mod-woodall-dicut-dijoin-dag-tau-two-two-dijoins-woodall-eliminator
   The adaptation adds the exact scalar specification at C = 2. -/

open scoped Classical

namespace WoodallDicutDijoinDag.Specs

/-- Single-Dijoin (`τ = 1`) Trivial Full-Set Eliminator: for `τ = 1`, coloring EVERY arc `color e = some 0`
    intersects every nonempty directed cut `U` immediately! -/
def TauOneSingleDijoinEliminatorSpec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n),
    (∀ U : Finset (Fin n),
      (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
      (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
      1 ≤ (Finset.univ.filter (fun e : Fin m => u e ∈ U ∧ v e ∉ U)).card) →
    ∃ color : Fin m → Option (Fin 1),
      ∀ (r : Fin 1) (U : Finset (Fin n)),
        (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
        (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
        ∃ e : Fin m, u e ∈ U ∧ v e ∉ U ∧ color e = some r

/-- Two-Dijoin (`τ = 2`) Unconditional Bipartite/Submodular Eliminator (Schrijver 1982): every digraph whose
    minimum directed cut has size `≥ 2` admits `2` disjoint dijoins! -/
def TauTwoTwoDijoinsWoodallEliminatorSpec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n),
    (∀ U : Finset (Fin n),
      (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
      (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
      2 ≤ (Finset.univ.filter (fun e : Fin m => u e ∈ U ∧ v e ∉ U)).card) →
    ∃ color : Fin m → Option (Fin 2),
      ∀ (r : Fin 2) (U : Finset (Fin n)),
        (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
        (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
        ∃ e : Fin m, u e ∈ U ∧ v e ∉ U ∧ color e = some r

/-- Strongly-Connected Zero-Dicut Eliminator: if the digraph has NO nonempty proper directed cuts at all
    (i.e. strongly connected), `color _ = none` vacuously satisfies the dijoin condition for every `τ ≥ 1`! -/
def StronglyConnectedNoDicutEliminatorSpec : Prop :=
  ∀ (n m τ : ℕ) (u v : Fin m → Fin n),
    1 ≤ τ →
    (¬ ∃ U : Finset (Fin n), (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) ∧ (∃ e : Fin m, u e ∈ U ∧ v e ∉ U)) →
    ∃ color : Fin m → Option (Fin τ),
      ∀ (r : Fin τ) (U : Finset (Fin n)),
        (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
        (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
        ∃ e : Fin m, u e ∈ U ∧ v e ∉ U ∧ color e = some r

/-- Exact locked Grand Problem target (`summit-woodall-dicut-dijoin-packing`). -/
def ApexTargetSpec : Prop :=
  ∀ (n m τ : ℕ) (u v : Fin m → Fin n),
    1 ≤ τ →
    (∀ U : Finset (Fin n),
      (∀ e : Fin m, u e ∉ U ∨ v e ∈ U → True) →
      (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
      (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
      τ ≤ (Finset.univ.filter (fun e : Fin m => u e ∈ U ∧ v e ∉ U)).card) →
    ∃ color : Fin m → Option (Fin τ),
      ∀ (r : Fin τ) (U : Finset (Fin n)),
        (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
        (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
        ∃ e : Fin m, u e ∈ U ∧ v e ∉ U ∧ color e = some r

/-- Minimum Dicut `3 ≤ τ` Woodall Dijoin Packing Gate: closes `ApexTargetSpec`. -/
def ThreePlusDicutWoodallPackingGateSpec : Prop :=
  TauOneSingleDijoinEliminatorSpec →
  TauTwoTwoDijoinsWoodallEliminatorSpec →
  StronglyConnectedNoDicutEliminatorSpec →
  (∀ (n m τ : ℕ) (u v : Fin m → Fin n),
    3 ≤ τ →
    (∃ U₀ : Finset (Fin n), (∀ e : Fin m, ¬ (u e ∉ U₀ ∧ v e ∈ U₀)) ∧ (∃ e : Fin m, u e ∈ U₀ ∧ v e ∉ U₀)) →
    (∀ U : Finset (Fin n),
      (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
      (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
      τ ≤ (Finset.univ.filter (fun e : Fin m => u e ∈ U ∧ v e ∉ U)).card) →
    ∃ color : Fin m → Option (Fin τ),
      ∀ (r : Fin τ) (U : Finset (Fin n)),
        (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
        (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
        ∃ e : Fin m, u e ∈ U ∧ v e ∉ U ∧ color e = some r) →
  ApexTargetSpec

end WoodallDicutDijoinDag.Specs

open scoped Classical

namespace WoodallDicutDijoinDag.TauTwoTwoDijoinsWoodallEliminator

abbrev Out {n m : ℕ} (u v : Fin m → Fin n) (U : Finset (Fin n)) (e : Fin m) : Prop :=
  u e ∈ U ∧ v e ∉ U

noncomputable def Cut {n m : ℕ} (u v : Fin m → Fin n) (U : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => Out u v U e ∨ Out v u U e)

def RobbinsCutSpec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n),
    (∀ U : Finset (Fin n), (Cut u v U).Nonempty → 2 ≤ (Cut u v U).card) →
    ∃ agrees : Fin m → Bool, ∀ U : Finset (Fin n), (Cut u v U).Nonempty →
      (∃ e, (agrees e = true ∧ Out u v U e) ∨ (agrees e = false ∧ Out v u U e)) ∧
      (∃ e, (agrees e = true ∧ Out v u U e) ∨ (agrees e = false ∧ Out u v U e))

private theorem left_or_right_cut {n m : ℕ} {u v : Fin m → Fin n} {U : Finset (Fin n)}
    (h : (Cut u v U).Nonempty) : (∃ e, Out u v U e) ∨ (∃ e, Out v u U e) := by
  obtain ⟨e, he⟩ := h
  rcases (Finset.mem_filter.mp he).2 with he | he
  · exact Or.inl ⟨e, he⟩
  · exact Or.inr ⟨e, he⟩

theorem any_nondegenerate_cut_has_two_edges {n m : ℕ} {u v : Fin m → Fin n}
    (hmin : ∀ U : Finset (Fin n), (∀ e, ¬ Out v u U e) →
      (∃ e, Out u v U e) → 2 ≤ (Finset.univ.filter (Out u v U)).card) :
    ∀ U : Finset (Fin n), (Cut u v U).Nonempty → 2 ≤ (Cut u v U).card := by
  intro U hcut
  by_cases hin : ∃ e, Out v u U e
  · by_cases hout : ∃ e, Out u v U e
    · obtain ⟨e, he⟩ := hout
      obtain ⟨f, hf⟩ := hin
      exact Finset.one_lt_card.mpr ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl he⟩, f, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr hf⟩, fun h => hf.2 (h ▸ he.1)⟩
    · have hnoIn : ∀ e, ¬ Out v u (Finset.univ \ U) e := by
        intro e he
        have he' : Out u v U e := by simpa [Out] using And.symm he
        exact hout ⟨e, he'⟩
      have hOut : ∃ e, Out u v (Finset.univ \ U) e := by
        obtain ⟨e, he⟩ := hin
        exact ⟨e, by simpa [Out] using And.symm he⟩
      refine (hmin (Finset.univ \ U) hnoIn hOut).trans (Finset.card_le_card ?_)
      intro e he
      have he' : Out v u U e := by simpa [Out] using And.symm (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he'⟩
  · have hout := (left_or_right_cut hcut).resolve_right hin
    refine (hmin U (fun e he => hin ⟨e, he⟩) hout).trans (Finset.card_le_card ?_)
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp he).2⟩

theorem locked_of_robbins (hRobbins : RobbinsCutSpec) :
    Specs.TauTwoTwoDijoinsWoodallEliminatorSpec := by
  intro n m u v hmin
  have hcuts := any_nondegenerate_cut_has_two_edges (u := u) (v := v)
    (fun U hin hout => hmin U (fun e he => hin e he.symm) hout)
  obtain ⟨agrees, horient⟩ := hRobbins n m u v hcuts
  refine ⟨fun e => some (if agrees e then 0 else 1), ?_⟩
  intro r U hnoin hout
  have hcut : (Cut u v U).Nonempty := by
    obtain ⟨e, he⟩ := hout
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl he⟩⟩
  obtain ⟨hout', hin'⟩ := horient U hcut
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · obtain ⟨e, he | he⟩ := hout'
    · exact ⟨e, he.2.1, he.2.2, by simp [he.1]⟩
    · exact (hnoin e he.2.symm).elim
  · obtain ⟨e, he | he⟩ := hin'
    · exact (hnoin e he.2.symm).elim
    · exact ⟨e, he.2.1, he.2.2, by simp [he.1]⟩
private abbrev Arc {n m : ℕ} (u v : Fin m → Fin n) (o : Fin m → Bool) (a b : Fin n) : Prop :=
  ∃ e, (o e = true ∧ u e = a ∧ v e = b) ∨ (o e = false ∧ v e = a ∧ u e = b)

private abbrev Reach {n m : ℕ} (u v : Fin m → Fin n) (o : Fin m → Bool) :=
  Relation.ReflTransGen (Arc u v o)

private def SameComponent {n m : ℕ} (u v : Fin m → Fin n) (o : Fin m → Bool) (a b : Fin n) : Prop :=
  Reach u v o a b ∧ Reach u v o b a

private theorem reach_preserved {n m : ℕ} {u v : Fin m → Fin n} {o p : Fin m → Bool}
    (hkeep : ∀ e, SameComponent u v o (u e) (v e) → p e = o e)
    {a b : Fin n} (hab : Reach u v o a b) (hba : Reach u v o b a) :
    Reach u v p a b := by
  induction hab with
  | refl => exact .refl
  | @tail x y hax hxy ih =>
    have hxa := (Relation.ReflTransGen.single hxy).trans hba
    have hyx := hba.trans hax
    refine (ih hxa).tail ?_
    rcases hxy with ⟨e, ⟨ho, hu, hv⟩ | ⟨ho, hv, hu⟩⟩
    · have hp := hkeep e (by rw [hu, hv]; exact ⟨.single ⟨e, Or.inl ⟨ho, hu, hv⟩⟩, hyx⟩)
      exact ⟨e, Or.inl ⟨hp.trans ho, hu, hv⟩⟩
    · have hp := hkeep e (by rw [hu, hv]; exact ⟨hyx, .single ⟨e, Or.inr ⟨ho, hv, hu⟩⟩⟩)
      exact ⟨e, Or.inr ⟨hp.trans ho, hv, hu⟩⟩

private def avoidEdge {n m : ℕ} (u v : Fin m → Fin n) (rep : Fin n → Fin n)
    (skip : Fin m) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ e ≠ skip,
    (rep (u e) = a ∧ rep (v e) = b) ∨ (rep (v e) = a ∧ rep (u e) = b)
  symm := ⟨by
    rintro a b ⟨hne, e, hes, h | h⟩
    · exact ⟨hne.symm, e, hes, Or.inr h.symm⟩
    · exact ⟨hne.symm, e, hes, Or.inl h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem cut_avoiding_reachable {n m : ℕ} {u v : Fin m → Fin n}
    (hcuts : ∀ U : Finset (Fin n), (Cut u v U).Nonempty → 2 ≤ (Cut u v U).card)
    (rep : Fin n → Fin n) (e : Fin m) :
    (avoidEdge u v rep e).Reachable (rep (v e)) (rep (u e)) := by
  by_contra h
  let G := avoidEdge u v rep e
  let U := Finset.univ.filter (fun x => G.Reachable (rep (v e)) (rep x))
  have hmem (x : Fin n) : x ∈ U ↔ G.Reachable (rep (v e)) (rep x) := by simp [U]
  have he : e ∈ Cut u v U := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inr ⟨(hmem _).2 (.refl _), fun he => h ((hmem _).1 he)⟩⟩
  have hTwo := Finset.one_lt_card.mp (show 1 < (Cut u v U).card from hcuts U ⟨e, he⟩)
  have honly (f : Fin m) (hf : f ∈ Cut u v U) : f = e := by
    by_contra hfe
    rcases (Finset.mem_filter.mp hf).2 with hf | hf
    · have hreach := (hmem _).1 hf.1
      have hne : rep (u f) ≠ rep (v f) := fun heq => hf.2 ((hmem _).2 (heq ▸ hreach))
      have hadj : G.Adj (rep (u f)) (rep (v f)) := ⟨hne, f, hfe, Or.inl ⟨rfl, rfl⟩⟩
      exact hf.2 ((hmem _).2 (hreach.trans hadj.reachable))
    · have hreach := (hmem _).1 hf.1
      have hne : rep (v f) ≠ rep (u f) := fun heq => hf.2 ((hmem _).2 (heq ▸ hreach))
      have hadj : G.Adj (rep (v f)) (rep (u f)) := ⟨hne, f, hfe, Or.inr ⟨rfl, rfl⟩⟩
      exact hf.2 ((hmem _).2 (hreach.trans hadj.reachable))
  obtain ⟨a, ha, b, hb, hne⟩ := hTwo
  exact hne ((honly a ha).trans (honly b hb).symm)

private theorem opposite_dart_not_mem {α : Type*} {G : SimpleGraph α} {a b : α}
    {w : G.Walk a b} (hw : w.IsPath) {d : G.Dart} (hd : d ∈ w.darts) :
    d.symm ∉ w.darts := by
  induction w with
  | nil => simp at hd
  | @cons x y z hxy w ih =>
    obtain ⟨hp, hstart⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hw
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd ⊢
    rintro (hrev | hrev)
    · rcases hd with heq | hin
      · have h₁ : d.fst = x := congrArg (fun d : G.Dart => d.fst) heq
        have h₂ : d.fst = y := congrArg (fun d : G.Dart => d.snd) hrev
        exact hxy.ne (h₁.symm.trans h₂)
      · have hv : d.snd = x := congrArg (fun d : G.Dart => d.fst) hrev
        exact hstart (hv ▸ w.dart_snd_mem_support_of_mem_darts hin)
    · rcases hd with heq | hin
      · have hv : d.symm.snd = x := congrArg (fun d : G.Dart => d.fst) heq
        exact hstart (hv ▸ w.dart_snd_mem_support_of_mem_darts hrev)
      · exact ih hp hin hrev

private theorem reach_of_walk {α : Type*} {G : SimpleGraph α} {r : α → α → Prop}
    {a b : α} (w : G.Walk a b)
    (hstep : ∀ d : G.Dart, d ∈ w.darts → Relation.ReflTransGen r d.fst d.snd) :
    Relation.ReflTransGen r a b := by
  induction w with
  | nil => exact .refl
  | @cons x y z hadj w ih =>
    have h₁ := hstep ⟨(x, y), hadj⟩ (by simp)
    exact h₁.trans (ih fun d hd => hstep d (by simp [hd]))

private theorem improve_orientation {n m : ℕ} {u v : Fin m → Fin n}
    (hcuts : ∀ U : Finset (Fin n), (Cut u v U).Nonempty → 2 ≤ (Cut u v U).card)
    (o : Fin m → Bool) (e : Fin m) (hbad : ¬ SameComponent u v o (u e) (v e)) :
    ∃ p : Fin m → Bool,
      (∀ a b, SameComponent u v o a b → SameComponent u v p a b) ∧
      SameComponent u v p (u e) (v e) := by
  let s : Setoid (Fin n) :=
    ⟨SameComponent u v o, fun _ => ⟨.refl, .refl⟩,
      fun h => h.symm, fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩
  let rep (a : Fin n) : Fin n := (Quotient.mk s a).out
  have hrep (a : Fin n) : SameComponent u v o a (rep a) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s a)).symm
  have hrEq {a b : Fin n} (h : SameComponent u v o a b) : rep a = rep b :=
    congrArg Quotient.out (Quotient.sound (s := s) h)
  let G := avoidEdge u v rep e
  let w := (cut_avoiding_reachable hcuts rep e).some.bypass
  have hw : w.IsPath := SimpleGraph.Walk.bypass_isPath _
  let forward (a b : Fin n) : Prop :=
    ∃ d : G.Dart, d ∈ w.darts ∧ d.fst = a ∧ d.snd = b
  have forward_ne {a b} (h : forward a b) : a ≠ b := by
    obtain ⟨d, _, rfl, rfl⟩ := h
    exact d.adj.ne
  have no_backward {a b} (h : forward a b) : ¬ forward b a := by
    rintro ⟨d', hd', hf', hs'⟩
    obtain ⟨d, hd, hf, hs⟩ := h
    have he : d' = d.symm := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext (hf'.trans hs.symm) (hs'.trans hf.symm)
    exact opposite_dart_not_mem hw hd (he ▸ hd')
  let p (f : Fin m) : Bool :=
    if f = e then true
    else if forward (rep (u f)) (rep (v f)) then true
    else if forward (rep (v f)) (rep (u f)) then false
    else o f
  have hpOld (f : Fin m) (h : SameComponent u v o (u f) (v f)) : p f = o f := by
    have hne : f ≠ e := fun he => hbad (he ▸ h)
    have he := hrEq h
    simp [p, hne, show ¬ forward (rep (u f)) (rep (v f)) from fun hf => forward_ne hf he,
      show ¬ forward (rep (v f)) (rep (u f)) from fun hf => forward_ne hf he.symm]
  have hpPres (a b : Fin n) (h : SameComponent u v o a b) : SameComponent u v p a b :=
    ⟨reach_preserved hpOld h.1 h.2, reach_preserved hpOld h.2 h.1⟩
  have hpath : Reach u v p (rep (v e)) (rep (u e)) := by
    apply reach_of_walk w
    intro d hd
    have hfwd : forward d.fst d.snd := ⟨d, hd, rfl, rfl⟩
    have hadj := d.adj
    change d.fst ≠ d.snd ∧ ∃ f ≠ e,
      (rep (u f) = d.fst ∧ rep (v f) = d.snd) ∨
      (rep (v f) = d.fst ∧ rep (u f) = d.snd) at hadj
    obtain ⟨_, f, hfe, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hadj
    · have hp : p f = true := by simp [p, hfe, h₁, h₂, hfwd]
      have hr₁ := (hpPres _ _ (hrep (u f))).2
      have hr₂ := (hpPres _ _ (hrep (v f))).1
      rw [h₁] at hr₁
      rw [h₂] at hr₂
      exact hr₁.trans ((Relation.ReflTransGen.single ⟨f, Or.inl ⟨hp, rfl, rfl⟩⟩).trans hr₂)
    · have hp : p f = false := by simp [p, hfe, h₁, h₂, hfwd, no_backward hfwd]
      have hr₁ := (hpPres _ _ (hrep (v f))).2
      have hr₂ := (hpPres _ _ (hrep (u f))).1
      rw [h₁] at hr₁
      rw [h₂] at hr₂
      exact hr₁.trans ((Relation.ReflTransGen.single ⟨f, Or.inr ⟨hp, rfl, rfl⟩⟩).trans hr₂)
  refine ⟨p, hpPres, .single ⟨e, Or.inl ⟨by simp [p], rfl, rfl⟩⟩, ?_⟩
  exact (hpPres _ _ (hrep (v e))).1.trans (hpath.trans (hpPres _ _ (hrep (u e))).2)

private theorem path_leaves_cut {n m : ℕ} {u v : Fin m → Fin n} {o : Fin m → Bool}
    {a b : Fin n} (h : Reach u v o a b) (U : Finset (Fin n)) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ e, (o e = true ∧ Out u v U e) ∨ (o e = false ∧ Out v u U e) := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail x y hax hxy ih =>
    by_cases hx : x ∈ U
    · rcases hxy with ⟨e, ⟨ho, rfl, rfl⟩ | ⟨ho, rfl, rfl⟩⟩
      · exact ⟨e, Or.inl ⟨ho, hx, hb⟩⟩
      · exact ⟨e, Or.inr ⟨ho, hx, hb⟩⟩
    · exact ih hx

private theorem robbins_cut_ok : RobbinsCutSpec := by
  intro n m u v hcuts
  let score (o : Fin m → Bool) := (Finset.univ.filter fun q : Fin n × Fin n =>
    SameComponent u v o q.1 q.2).card
  obtain ⟨o, _, hmax⟩ := Finset.exists_max_image Finset.univ score
    ⟨fun _ => true, Finset.mem_univ _⟩
  have hall (e : Fin m) : SameComponent u v o (u e) (v e) := by
    by_contra hbad
    obtain ⟨p, hpPres, hp⟩ := improve_orientation hcuts o e hbad
    refine (not_lt_of_ge (hmax p (Finset.mem_univ _))) (Finset.card_lt_card ?_)
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpPres _ _ (Finset.mem_filter.mp hq).2⟩
    · intro heq
      apply hbad
      have hq : (u e, v e) ∈ Finset.univ.filter (fun q : Fin n × Fin n =>
          SameComponent u v p q.1 q.2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      have hq' : (u e, v e) ∈ Finset.univ.filter (fun q : Fin n × Fin n =>
          SameComponent u v o q.1 q.2) := heq.symm ▸ hq
      exact (Finset.mem_filter.mp hq').2
  refine ⟨o, ?_⟩
  intro U hcut
  have hcases := left_or_right_cut hcut
  obtain ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩ := hcases
  · refine ⟨path_leaves_cut (hall e).1 U h₁ h₂, ?_⟩
    obtain ⟨f, hf | hf⟩ := path_leaves_cut (hall e).2 (Finset.univ \ U) (by simpa) (by simpa)
    · exact ⟨f, Or.inl ⟨hf.1, by simpa [Out] using hf.2.symm⟩⟩
    · exact ⟨f, Or.inr ⟨hf.1, by simpa [Out] using hf.2.symm⟩⟩
  · refine ⟨path_leaves_cut (hall e).2 U h₁ h₂, ?_⟩
    obtain ⟨f, hf | hf⟩ := path_leaves_cut (hall e).1 (Finset.univ \ U) (by simpa) (by simpa)
    · exact ⟨f, Or.inl ⟨hf.1, by simpa [Out] using hf.2.symm⟩⟩
    · exact ⟨f, Or.inr ⟨hf.1, by simpa [Out] using hf.2.symm⟩⟩


theorem tau2_schrijver_woodall_ok : Specs.TauTwoTwoDijoinsWoodallEliminatorSpec := locked_of_robbins robbins_cut_ok

end WoodallDicutDijoinDag.TauTwoTwoDijoinsWoodallEliminator

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.WoodallTau2DisjointDijoinsGuaranteedBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : WoodallTau2DisjointDijoinsGuaranteedBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wo/woodall-tau2-disjoint-dijoins-guaranteed/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Guaranteed Disjoint Dijoins When Minimum Dicut ≥ 2 (ν_dijoin ≥ C) (`woodall-tau2-disjoint-dijoins-guaranteed`):
    Maximum integer count C of disjoint dijoins guaranteed in every digraph with minimum dicut size >= 2. -/
def WoodallTau2DisjointDijoinsGuaranteedBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∃ k : ℕ, C ≤ (k : ℝ) ∧
    ∀ (n m : ℕ) (u v : Fin m → Fin n),
      (∀ U : Finset (Fin n),
        (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
        (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
        2 ≤ (Finset.univ.filter (fun e : Fin m => u e ∈ U ∧ v e ∉ U)).card) →
      ∃ color : Fin m → Option (Fin k),
        ∀ (r : Fin k) (U : Finset (Fin n)),
          (∀ e : Fin m, ¬ (u e ∉ U ∧ v e ∈ U)) →
          (∃ e : Fin m, u e ∈ U ∧ v e ∉ U) →
          ∃ e : Fin m, u e ∈ U ∧ v e ∉ U ∧ color e = some r

end SharpBounds

namespace SharpBounds
theorem target_bound : WoodallTau2DisjointDijoinsGuaranteedBound (2 : ℝ) := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  intro n m u v hmin
  apply WoodallDicutDijoinDag.TauTwoTwoDijoinsWoodallEliminator.tau2_schrijver_woodall_ok n m u v
  exact hmin
end SharpBounds

#print axioms SharpBounds.target_bound
