/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-gallai-milgram-directed-path-cover`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-gallai-milgram-directed-path-cover/ (exclude .lake/) -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Gallai–Milgram Directed Graph Vertex-Disjoint Path-Cover vs. Independence Theorem (`summit-gallai-milgram-directed-path-cover`):
    Every finite directed graph D = (V, A) (even with cycles!) can be partitioned into k ≤ α(D) vertex-disjoint simple directed paths, where α(D) is the maximum size of a subset I ⊆ V with no arc between any two vertices of I!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-gallai-milgram-directed-path-cover/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (arc : Fin n → Fin n → Bool) (alpha : ℕ),
    1 ≤ n →
    (∀ I : Finset (Fin n),
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → arc u v = false ∧ arc v u = false) → I.card ≤ alpha) →
    ∃ (k : ℕ) (len : Fin k → ℕ) (p : (r : Fin k) → Fin (len r + 1) → Fin n),
      k ≤ alpha ∧
      (∀ r : Fin k, Function.Injective (p r)) ∧
      (∀ r : Fin k, ∀ j : Fin (len r), arc (p r j.castSucc) (p r j.succ) = true) ∧
      (∀ v : Fin n, ∃! pair : Σ r : Fin k, Fin (len r + 1), p pair.1 pair.2 = v)

/- The proof of the summit follows the endpoint-minimal path cover induction
   in Reinhard Diestel, Graph Theory, theorem 2.5.1. -/

/- @donor: finite-directed-path-cover-edits | Removing, appending to, and trimming a path preserve a disjoint directed path cover under local conditions. -/
-- Paths are listed from their terminal vertex back to their initial vertex.
private def goodPath {V : Type*} (arc : V → V → Bool) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain (fun v u => arc u v = true)

private structure PathCover {V : Type*} [DecidableEq V]
    (arc : V → V → Bool) (S : Finset V) (P : Finset (List V)) : Prop where
  good : ∀ p ∈ P, goodPath arc p
  covers : ∀ v, v ∈ S ↔ ∃ p ∈ P, v ∈ p
  unique : ∀ {p q : List V} {v : V}, p ∈ P → q ∈ P → v ∈ p → v ∈ q → p = q

private theorem cover_remove {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} {p : List V} (h : PathCover arc S P) (hp : p ∈ P) :
    PathCover arc (S \ p.toFinset) (P.erase p) := by
  refine ⟨fun q hq => h.good q (Finset.mem_erase.mp hq).2, ?_, ?_⟩
  · intro v
    simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_erase, h.covers]
    constructor
    · rintro ⟨⟨q, hq, hvq⟩, hvp⟩
      exact ⟨q, ⟨fun he => hvp (he ▸ hvq), hq⟩, hvq⟩
    · rintro ⟨q, ⟨hne, hq⟩, hvq⟩
      exact ⟨⟨q, hq, hvq⟩, fun hvp => hne (h.unique hq hp hvq hvp)⟩
  · intro q r v hq hr hqv hrv
    exact h.unique (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hr).2 hqv hrv

private theorem cover_insert {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} {p : List V} (h : PathCover arc S P)
    (hp : goodPath arc p) (hdisj : ∀ v ∈ p, v ∉ S) :
    PathCover arc (S ∪ p.toFinset) (insert p P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact h.good q hq
  · intro v
    simp only [Finset.mem_union, List.mem_toFinset, h.covers]
    constructor
    · rintro (⟨q, hq, hvq⟩ | hvp)
      · exact ⟨q, Finset.mem_insert_of_mem hq, hvq⟩
      · exact ⟨p, Finset.mem_insert_self .., hvp⟩
    · rintro ⟨q, hq, hvq⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Or.inr hvq
      · exact Or.inl ⟨q, hq, hvq⟩

  · intro q r v hq hr hqv hrv
    rcases Finset.mem_insert.mp hq with hqp | hqP
    · subst q
      rcases Finset.mem_insert.mp hr with hrp | hrP
      · exact hrp.symm
      · exact (hdisj v hqv ((h.covers v).2 ⟨r, hrP, hrv⟩)).elim
    · rcases Finset.mem_insert.mp hr with hrp | hrP
      · subst r
        exact (hdisj v hrv ((h.covers v).2 ⟨q, hqP, hqv⟩)).elim
      · exact h.unique hqP hrP hqv hrv

private theorem goodPath_cons {V : Type*} {arc : V → V → Bool}
    {v w : V} {l : List V} (h : goodPath arc (w::l)) (hf : v ∉ w::l)
    (he : arc w v = true) : goodPath arc (v::w::l) := by
  exact ⟨by simp, List.nodup_cons.mpr ⟨hf,h.2.1⟩, List.isChain_cons_cons.mpr ⟨he,h.2.2⟩⟩

private def terminalSet {V : Type*} [DecidableEq V] (P : Finset (List V)) : Finset (Option V) :=
  P.image List.head?

private theorem terminal_injOn {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P) :
    Set.InjOn List.head? (↑P : Set (List V)) := by
  intro p hp q hq he
  cases p with
  | nil => exact ((h.good [] hp).1 rfl).elim
  | cons a p =>
    cases q with
    | nil => exact ((h.good [] hq).1 rfl).elim
    | cons b q =>
      have hab : a = b := Option.some.inj he
      exact h.unique (v := a) hp hq (by simp) (by simp [hab])

private theorem terminal_replace {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P)
    {p q : List V} (hp : p ∈ P) :
    terminalSet (insert q (P.erase p)) = insert q.head? ((terminalSet P).erase p.head?) := by
  rw [terminalSet, Finset.image_insert]
  congr 1
  ext v
  simp only [terminalSet, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨r, ⟨hrp, hr⟩, rfl⟩
    exact ⟨fun he => hrp (terminal_injOn h hr hp he), r, hr, rfl⟩
  · rintro ⟨hne, r, hr, rfl⟩
    exact ⟨r, ⟨fun he => hne (congrArg List.head? he), hr⟩, rfl⟩

private theorem cover_singleton {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P) {v : V} (hv : v ∉ S) :
    PathCover arc (insert v S) (insert [v] P) := by
  have he : S ∪ [v].toFinset = insert v S := by ext a; simp
  rw [← he]
  exact cover_insert h (by simp [goodPath]) (by simpa)

private theorem cover_extend {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P)
    {v w : V} {l : List V} (hp : w::l ∈ P) (hv : v ∉ S) (he : arc w v = true) :
    PathCover arc (insert v S) (insert (v::w::l) (P.erase (w::l))) := by
  have hs : ∀ a ∈ w::l, a ∈ S := fun a ha => (h.covers a).2 ⟨_, hp, ha⟩
  have heq : (S \ (w::l).toFinset) ∪ (v::w::l).toFinset = insert v S := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_cons,
      Finset.mem_insert] at *
    grind
  rw [← heq]
  apply cover_insert (cover_remove h hp) (goodPath_cons (h.good _ hp) (fun hh => hv (hs v hh)) he)
  intro a ha
  simp only [List.mem_cons] at ha
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons]
  grind

private theorem cover_trim {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P)
    {v w : V} {l : List V} (hp : v::w::l ∈ P) :
    PathCover arc (S.erase v) (insert (w::l) (P.erase (v::w::l))) := by
  have hs : ∀ a ∈ v::w::l, a ∈ S := fun a ha => (h.covers a).2 ⟨_, hp, ha⟩
  have hgood := h.good _ hp
  have hv : v ∉ w::l := (List.nodup_cons.mp hgood.2.1).1
  have heq : (S \ (v::w::l).toFinset) ∪ (w::l).toFinset = S.erase v := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_cons,
      Finset.mem_erase] at *
    grind
  rw [← heq]
  have hg : goodPath arc (w::l) :=
    ⟨by simp, (List.nodup_cons.mp hgood.2.1).2, (List.isChain_cons_cons.mp hgood.2.2).2⟩
  apply cover_insert (cover_remove h hp) hg
  intro a ha
  exact fun hh => (Finset.mem_sdiff.mp hh).2 (List.mem_toFinset.mpr (List.mem_cons_of_mem _ ha))

private theorem cover_drop_singleton {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P)
    {v : V} (hp : [v] ∈ P) : PathCover arc (S.erase v) (P.erase [v]) := by
  have he : S \ [v].toFinset = S.erase v := by ext a; simp [and_comm]
  rw [← he]
  exact cover_remove h hp

example {V : Type*} [DecidableEq V] (arc : V → V → Bool) (v : V) :
    PathCover arc {v} {[v]} := by
  have h : PathCover arc (∅ : Finset V) (∅ : Finset (List V)) := by
    constructor <;> simp
  simpa using cover_singleton (v := v) h (by simp)
/- @end_donor -/

private theorem terminal_erase {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P)
    {p : List V} (hp : p ∈ P) :
    terminalSet (P.erase p) = (terminalSet P).erase p.head? := by
  ext v
  simp only [terminalSet, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨q, ⟨hne, hq⟩, rfl⟩
    exact ⟨fun he => hne (terminal_injOn h hq hp he), q, hq, rfl⟩
  · rintro ⟨hne, q, hq, rfl⟩
    exact ⟨q, ⟨fun he => hne (congrArg List.head? he), hq⟩, rfl⟩

private theorem terminal_some {V : Type*} [DecidableEq V]
    {P : Finset (List V)} {v : V} :
    some v ∈ terminalSet P ↔ ∃ l, v::l ∈ P := by
  simp only [terminalSet, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, he⟩
    cases p with
    | nil => simp at he
    | cons w l =>
      cases Option.some.inj he
      exact ⟨l, hp⟩
  · rintro ⟨l, hl⟩
    exact ⟨v::l, hl, rfl⟩

private def EndMinimal {V : Type*} [DecidableEq V] (arc : V → V → Bool)
    (S : Finset V) (P : Finset (List V)) : Prop :=
  ∀ Q, PathCover arc S Q → ¬terminalSet Q ⊂ terminalSet P

private theorem trim_minimal {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P)
    (hmin : EndMinimal arc S P) {v w u : V} {l : List V}
    (hp : v::u::l ∈ P) (hw : some w ∈ terminalSet P) (hwv : w ≠ v) (he : arc w v = true) :
    EndMinimal arc (S.erase v) (insert (u::l) (P.erase (v::u::l))) := by
  have hvs : v ∈ S := (h.covers v).2 ⟨_,hp,by simp⟩
  have hv : some v ∈ terminalSet P := terminal_some.mpr ⟨_,hp⟩
  have huv : u ≠ v := by
    have hne := (List.nodup_cons.mp (h.good _ hp).2.1).1
    grind
  have hu : some u ∉ terminalSet P := by
    intro hu'
    obtain ⟨j,hj⟩ := terminal_some.mp hu'
    have h' := h.unique (v := u) hp hj (by simp) (by simp)
    exact huv.symm (List.cons.inj h').1
  have hue : arc u v = true := (List.isChain_cons_cons.mp (h.good _ hp).2.2).1
  let T := terminalSet P
  let T' := insert (some u) (T.erase (some v))
  intro R hR hb
  rw [terminal_replace h hp] at hb
  change terminalSet R ⊂ T' at hb
  have hRsub := (Finset.ssubset_iff_subset_ne.mp hb).1
  have hvc : some v ∉ T' := by simp [T', huv.symm]
  have hcard : T'.card = T.card := by
    have hu' : some u ∉ T.erase (some v) := fun h' => hu (Finset.mem_of_mem_erase h')
    dsimp only [T']
    rw [Finset.card_insert_of_notMem hu', Finset.card_erase_add_one hv]
  have hfresh : v ∉ S.erase v := by simp
  have raiseEnd (x : V) (j : List V) (hx : x::j ∈ R) (he' : arc x v = true)
      (hrest : (terminalSet R).erase (some x) ⊆ T) : False := by
    let R' := insert (v::x::j) (R.erase (x::j))
    have hc : PathCover arc S R' := by
      simpa [Finset.insert_erase hvs] using cover_extend hR hx hfresh he'
    have hf : terminalSet R' = insert (some v) ((terminalSet R).erase (some x)) :=
      terminal_replace hR hx
    have hx' : some x ∈ terminalSet R := terminal_some.mpr ⟨j,hx⟩
    have hv' : some v ∉ (terminalSet R).erase (some x) :=
      fun h' => hvc (hRsub (Finset.mem_of_mem_erase h'))
    have hl : (terminalSet R').card < T.card := by
      rw [hf, Finset.card_insert_of_notMem hv', Finset.card_erase_add_one hx', ← hcard]
      exact Finset.card_lt_card hb
    have hsub : terminalSet R' ⊆ T := by
      rw [hf]
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hv
      · exact hrest ha
    exact hmin R' hc (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hh => by rw [hh] at hl; exact (lt_irrefl _) hl⟩)
  by_cases huR : some u ∈ terminalSet R
  · obtain ⟨j,hj⟩ := terminal_some.mp huR
    apply raiseEnd u j hj hue
    intro a ha
    have hsub := hRsub (Finset.mem_of_mem_erase ha)
    have hne := (Finset.mem_erase.mp ha).1
    exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp hsub).resolve_left hne)
  have hRT : terminalSet R ⊆ T := by
    intro a ha
    have hsub := hRsub ha
    have hne : a ≠ some u := by intro heq; exact huR (heq ▸ ha)
    exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp hsub).resolve_left hne)
  by_cases hwR : some w ∈ terminalSet R
  · obtain ⟨j,hj⟩ := terminal_some.mp hwR
    exact raiseEnd w j hj he (fun a ha => hRT (Finset.mem_of_mem_erase ha))
  let R' := insert [v] R
  have hcov : PathCover arc S R' := by
    simpa [Finset.insert_erase hvs] using cover_singleton hR hfresh
  have hends : terminalSet R' = insert (some v) (terminalSet R) := Finset.image_insert ..
  apply hmin R' hcov
  rw [hends]
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hv
    · exact hRT ha
  · intro heq
    exact (Finset.mem_insert.mp (heq ▸ hw : some w ∈ insert (some v) (terminalSet R))).elim
      (fun hvw => hwv (Option.some.inj hvw)) hwR

private theorem singleton_end_no_incoming {V : Type*} [DecidableEq V] {arc : V → V → Bool}
    {S : Finset V} {P : Finset (List V)} (h : PathCover arc S P)
    (hmin : EndMinimal arc S P) {v w : V} {l : List V}
    (hp : [v] ∈ P) (hw : w::l ∈ P) (hne : w ≠ v) (he : arc w v = true) : False := by
  have hvs : v ∈ S := (h.covers v).2 ⟨_,hp,by simp⟩
  have hw' : w::l ∈ P.erase [v] := Finset.mem_erase.mpr ⟨by simp [hne], hw⟩
  have hcut := cover_drop_singleton h hp
  let R := insert (v::w::l) ((P.erase [v]).erase (w::l))
  have hR : PathCover arc S R := by
    simpa [Finset.insert_erase hvs] using cover_extend hcut hw' (by simp) he
  have ht : terminalSet R = (terminalSet P).erase (some w) := by
    rw [show terminalSet R = insert (some v) ((terminalSet (P.erase [v])).erase (some w)) from
      terminal_replace hcut hw', terminal_erase h hp]
    have hv : some v ∈ terminalSet P := terminal_some.mpr ⟨[],hp⟩
    ext a
    simp only [Finset.mem_insert, Finset.mem_erase, List.head?_cons]
    grind
  exact hmin R hR (ht ▸ Finset.erase_ssubset (terminal_some.mpr ⟨l,hw⟩))

private def Independent {V : Type*} (arc : V → V → Bool) (I : Finset V) : Prop :=
  ∀ v ∈ I, ∀ w ∈ I, v ≠ w → arc v w = false ∧ arc w v = false

private theorem independent_of_minimal_cover {V : Type*} [DecidableEq V]
    (arc : V → V → Bool) (defaultVertex : V) (S : Finset V) :
    ∀ P, PathCover arc S P → EndMinimal arc S P →
      ∃ I : Finset V, Independent arc I ∧ P.card ≤ I.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro P h hmin
    have hcard : (terminalSet P).card = P.card :=
      Finset.card_image_of_injOn (terminal_injOn h)
    by_cases hind : ∀ v w, some v ∈ terminalSet P → some w ∈ terminalSet P →
        v ≠ w → arc w v = false
    · let f (a : Option V) := a.getD defaultVertex
      let I := (terminalSet P).image f
      have hnone : none ∉ terminalSet P := by
        intro ht
        obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ht
        cases p with
        | nil => exact (h.good [] hp).1 rfl
        | cons a p => simp at he
      have hget (v : V) (hv : v ∈ I) : some v ∈ terminalSet P := by
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hv
        cases a with
        | none => exact (hnone ha).elim
        | some a => exact (show a = v from he) ▸ ha
      have hinj : Set.InjOn f (↑(terminalSet P) : Set (Option V)) := by
        intro a ha b hb he
        cases a with
        | none => exact (hnone ha).elim
        | some a =>
          cases b with
          | none => exact (hnone hb).elim
          | some b => exact congrArg some (show a = b from he)
      exact ⟨I, (fun v hv w hw hne => ⟨hind w v (hget w hw) (hget v hv) hne.symm,
        hind v w (hget v hv) (hget w hw) hne⟩),
        le_of_eq (hcard.symm.trans (Finset.card_image_of_injOn hinj).symm)⟩
    · push Not at hind
      obtain ⟨v,w,hv,hw,hn,he⟩ := hind
      have htrue : arc w v = true := by simpa using he
      obtain ⟨p,hp⟩ := terminal_some.mp hv
      have hvs : v ∈ S := (h.covers v).2 ⟨_,hp,by simp⟩
      cases p with
      | nil =>
        obtain ⟨l,hl⟩ := terminal_some.mp hw
        exact (singleton_end_no_incoming h hmin hp hl hn.symm htrue).elim
      | cons u l =>
        let Q := insert (u::l) (P.erase (v::u::l))
        have hQ := cover_trim h hp
        have hQmin := trim_minimal h hmin hp hw hn.symm htrue
        have hu : some u ∉ terminalSet P := by
          intro hu'
          obtain ⟨j,hj⟩ := terminal_some.mp hu'
          have heq := h.unique (v := u) hp hj (by simp) (by simp)
          have hne := (List.nodup_cons.mp (h.good _ hp).2.1).1
          exact hne (by simp [(List.cons.inj heq).1])
        have hsize : Q.card = P.card := by
          rw [← Finset.card_image_of_injOn (terminal_injOn hQ), ← hcard]
          change (terminalSet Q).card = (terminalSet P).card
          rw [show terminalSet Q = insert (some u) ((terminalSet P).erase (some v)) from
            terminal_replace h hp, Finset.card_insert_of_notMem (fun h' => hu (Finset.mem_of_mem_erase h')),
            Finset.card_erase_add_one hv]
        obtain ⟨I, hI, hIq⟩ := ih (S.erase v) (Finset.erase_ssubset hvs) Q hQ hQmin
        exact ⟨I,hI,hsize ▸ hIq⟩

theorem target_theorem : target_conjecture := by
  classical
  intro n arc alpha hn ha
  let S : Finset (Fin n) := Finset.univ
  let P₀ := S.image (fun v => [v])
  have h₀ : PathCover arc S P₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
      simp [goodPath]
    · intro v
      simp only [P₀, Finset.mem_image, List.mem_singleton]
      constructor
      · intro hv
        exact ⟨[v], ⟨v,hv,rfl⟩,by simp⟩
      · rintro ⟨p, ⟨w,hw,hwp⟩,hvp⟩
        rw [← hwp] at hvp
        exact (List.mem_singleton.mp hvp).symm ▸ hw
    · intro p q v hp hq hvp hvq
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq
      simp only [List.mem_singleton] at hvp hvq
      exact congrArg (fun t => [t]) (hvp.symm.trans hvq)
  have hsome : ∃ m : ℕ, ∃ P, PathCover arc S P ∧ (terminalSet P).card = m :=
    ⟨_,P₀,h₀,rfl⟩
  obtain ⟨P,hP,hcard⟩ := Nat.find_spec hsome
  have hmin : EndMinimal arc S P := by
    intro Q hQ hsub
    have hle := Nat.find_min' hsome ⟨Q,hQ,rfl⟩
    have hlt := Finset.card_lt_card hsub
    rw [hcard] at hlt
    exact (not_lt_of_ge hle) hlt
  obtain ⟨I,hI,hIP⟩ := independent_of_minimal_cover arc (⟨0,hn⟩ : Fin n) S P hP hmin
  let f := P.equivFin.symm
  let L (r : Fin P.card) := ((f r).val).reverse
  have hgood (r : Fin P.card) := hP.good _ (f r).property
  have hlen (r : Fin P.card) : (L r).length - 1 + 1 = (L r).length := by
    have hn' : (L r).length ≠ 0 := by simpa [L] using (hgood r).1
    omega
  let len (r : Fin P.card) := (L r).length - 1
  let p (r : Fin P.card) (i : Fin (len r + 1)) := (L r).get (Fin.cast (hlen r) i)
  have hpi (r : Fin P.card) : Function.Injective (p r) :=
    (List.nodup_iff_injective_get.mp (by simpa [L] using (hgood r).2.1)).comp (Fin.cast_injective _)
  refine ⟨P.card,len,p,hIP.trans (ha I hI),hpi,?_,?_⟩
  · intro r j
    have hc : (L r).IsChain (fun a b => arc a b = true) :=
      List.isChain_reverse.mpr (hgood r).2.2
    exact List.isChain_iff_getElem.mp hc j.val (by have := j.isLt; dsimp [len] at *; omega)
  · intro v
    obtain ⟨q,hq,hvq⟩ := (hP.covers v).1 (Finset.mem_univ _)
    let r := P.equivFin ⟨q,hq⟩
    have hr : (f r).val = q := by simp [f,r]
    have hm : v ∈ L r := by simpa [L,hr] using hvq
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    let pair : Σ r : Fin P.card, Fin (len r + 1) := ⟨r, Fin.cast (hlen r).symm i⟩
    have hv : p pair.1 pair.2 = v := by simpa [pair,p] using hi
    refine ⟨pair,hv,?_⟩
    rintro ⟨s,j⟩ he
    change p s j = v at he
    have hjq : v ∈ (f s).val := by
      rw [← he]
      simpa [p,L] using (L s).get_mem (Fin.cast (hlen s) j)
    have hrs : s = r := f.injective (Subtype.ext (by rw [hr]; exact hP.unique (f s).property hq hjq hvq))
    subst s
    exact congrArg (Sigma.mk r) (hpi r (he.trans hv.symm))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
