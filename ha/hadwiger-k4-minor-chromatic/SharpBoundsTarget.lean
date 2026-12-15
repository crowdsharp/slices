import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fintype.EquivFin

section

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Dirac–Hadwiger K_4-Minor-Free Chromatic Number Ceiling (t = 4 Case) (`hadwiger-k4-minor-chromatic`):
    Exact chromatic upper bound C = 3 for all finite simple graphs excluding K_4 as a contraction minor. -/
def HadwigerK4MinorChromaticBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (¬ ∃ P : Fin 4 → Finset (Fin n),
      (∀ i : Fin 4, (P i).Nonempty ∧
        ∀ A : Finset (Fin n), A ⊆ P i → A.Nonempty → A ≠ P i →
          ∃ u ∈ A, ∃ v ∈ P i \ A, adj u v = true) ∧
      (∀ i j : Fin 4, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i j : Fin 4, i ≠ j → ∃ u ∈ P i, ∃ v ∈ P j, adj u v = true)) →
    ∃ (K : ℕ) (col : Fin n → Fin K),
      (K : ℝ) ≤ C ∧ ∀ u v : Fin n, adj u v = true → col u ≠ col v

end SharpBounds

namespace SharpBounds
def HadwigerCutConnected {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ A : Finset V, A ⊆ S → A.Nonempty → A ≠ S →
    ∃ u ∈ A, ∃ v ∈ S \ A, adj u v = true

private def arc {V : Type*} [DecidableEq V] (p : ℕ → V) (l r : ℕ) : Finset V :=
  (Finset.Ico l r).image p

private theorem memArc {V : Type*} [DecidableEq V] (p : ℕ → V) {l r i : ℕ}
    (hl : l ≤ i) (hr : i < r) : p i ∈ arc p l r :=
  Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hl, hr⟩, rfl⟩

private theorem arcConnected {V : Type*} [DecidableEq V]
    {adj : V → V → Bool} (sym : ∀ u v, adj u v = adj v u)
    (p : ℕ → V) {l r : ℕ} (hlr : l < r)
    (step : ∀ i, l ≤ i → i + 1 < r → adj (p i) (p (i + 1)) = true) :
    HadwigerCutConnected adj (arc p l r) := by
  refine ⟨⟨p l, memArc p le_rfl hlr⟩, ?_⟩
  intro A hA hnon hneq
  by_contra noEdge
  have same (i : ℕ) (hlo : l ≤ i) (hhi : i + 1 < r) :
      p i ∈ A ↔ p (i + 1) ∈ A := by
    constructor
    · intro hi
      by_contra hj
      exact noEdge ⟨p i, hi, p (i + 1),
        Finset.mem_sdiff.mpr ⟨memArc p (by omega) hhi, hj⟩, step i hlo hhi⟩
    · intro hj
      by_contra hi
      exact noEdge ⟨p (i + 1), hj, p i,
        Finset.mem_sdiff.mpr ⟨memArc p hlo (by omega), hi⟩,
        (sym _ _).trans (step i hlo hhi)⟩
  have climb : ∀ d, l + d < r → (p (l + d) ∈ A ↔ p l ∈ A) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      exact (same (l + d) (by omega) (by omega)).symm.trans (ih (by omega))
  have all (i : ℕ) (hlo : l ≤ i) (hhi : i < r) : p i ∈ A ↔ p l ∈ A := by
    have heq : l + (i - l) = i := by omega
    simpa only [heq] using climb (i - l) (by omega)
  obtain ⟨u, hu⟩ := hnon
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hA hu)
  have hi' := Finset.mem_Ico.mp hi
  have hfirst := (all i hi'.1 hi'.2).mp hu
  apply hneq
  refine le_antisymm hA ?_
  intro v hv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  exact (all j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).mpr hfirst

private theorem arcDisjoint {V : Type*} [DecidableEq V]
    {p : ℕ → V} {L : ℕ} (inj : Set.InjOn p {i | i < L})
    {a b c d : ℕ} (hbc : b ≤ c) (hd : d ≤ L) :
    Disjoint (arc p a b) (arc p c d) := by
  apply Finset.disjoint_left.mpr
  intro x hleft hright
  obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp hleft
  obtain ⟨j, hj, hjp⟩ := Finset.mem_image.mp hright
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp hj
  have heq := inj (by change i < L; omega) (by change j < L; omega) (hip.trans hjp.symm)
  omega

private def touches {V : Type*} (adj : V → V → Bool) (A B : Finset V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, adj u v = true

private theorem touchesSymm {V : Type*} {adj : V → V → Bool}
    (sym : ∀ u v, adj u v = adj v u) {A B : Finset V} (h : touches adj A B) :
    touches adj B A := by
  obtain ⟨u, hu, v, hv, hadj⟩ := h
  exact ⟨v, hv, u, hu, (sym _ _).trans hadj⟩

/-- A connected set disjoint from a simple cycle and attached at three
ordered cycle positions yields a K₄ branch-set model in the locked sense. -/
theorem k4_branches_of_three_cycle_attachments_on {n : ℕ} {adj : Fin n → Fin n → Bool}
    (sym : ∀ u v, adj u v = adj v u)
    (p : ℕ → Fin n) {j k L : ℕ} (hj : 0 < j) (hjk : j < k) (hkL : k < L)
    (inj : Set.InjOn p {i | i < L})
    (step : ∀ i, i + 1 < L → adj (p i) (p (i + 1)) = true)
    (close : adj (p (L - 1)) (p 0) = true)
    (outside : Finset (Fin n)) (conn : HadwigerCutConnected adj outside)
    {S : Finset (Fin n)} (hOutside : outside ⊆ S) (hCycle : ((Finset.range L).image p) ⊆ S)
    (hdisjoint : Disjoint outside ((Finset.range L).image p))
    (ha : ∃ v ∈ outside, adj v (p 0) = true)
    (hb : ∃ v ∈ outside, adj v (p j) = true)
    (hc : ∃ v ∈ outside, adj v (p k) = true) :
    ∃ P : Fin 4 → Finset (Fin n),
      (∀ i : Fin 4, P i ⊆ S) ∧
      (∀ i : Fin 4, (P i).Nonempty ∧
        ∀ A : Finset (Fin n), A ⊆ P i → A.Nonempty → A ≠ P i →
          ∃ u ∈ A, ∃ v ∈ P i \ A, adj u v = true) ∧
      (∀ i j : Fin 4, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i j : Fin 4, i ≠ j → ∃ u ∈ P i, ∃ v ∈ P j, adj u v = true) := by
  let A₀ := arc p 0 j
  let A₁ := arc p j k
  let A₂ := arc p k L
  let branches : Fin 4 → Finset (Fin n) := ![outside, A₀, A₁, A₂]
  have conn₀ : HadwigerCutConnected adj A₀ :=
    arcConnected sym p hj (fun i _ hi => step i (by omega))
  have conn₁ : HadwigerCutConnected adj A₁ :=
    arcConnected sym p hjk (fun i _ hi => step i (by omega))
  have conn₂ : HadwigerCutConnected adj A₂ :=
    arcConnected sym p hkL (fun i _ hi => step i hi)
  have d0 (a b : ℕ) (hle : b ≤ L) : Disjoint outside (arc p a b) :=
    hdisjoint.mono_right (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hle), rfl⟩)
  have d₀ : Disjoint outside A₀ := d0 0 j (by omega)
  have d₁ : Disjoint outside A₁ := d0 j k (by omega)
  have d₂ : Disjoint outside A₂ := d0 k L le_rfl
  have d01 : Disjoint A₀ A₁ := arcDisjoint inj le_rfl (by omega)
  have d02 : Disjoint A₀ A₂ := arcDisjoint inj (by omega) le_rfl
  have d12 : Disjoint A₁ A₂ := arcDisjoint inj le_rfl le_rfl
  have t₀ : touches adj outside A₀ := by
    obtain ⟨v, hv, h⟩ := ha
    exact ⟨v, hv, p 0, memArc p le_rfl hj, h⟩
  have t₁ : touches adj outside A₁ := by
    obtain ⟨v, hv, h⟩ := hb
    exact ⟨v, hv, p j, memArc p le_rfl hjk, h⟩
  have t₂ : touches adj outside A₂ := by
    obtain ⟨v, hv, h⟩ := hc
    exact ⟨v, hv, p k, memArc p le_rfl hkL, h⟩
  have t01 : touches adj A₀ A₁ := by
    refine ⟨p (j - 1), memArc p (by omega) (by omega), p j, memArc p le_rfl hjk, ?_⟩
    have h := step (j - 1) (by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ j by omega)] at h
  have t02 : touches adj A₀ A₂ :=
    ⟨p 0, memArc p le_rfl hj, p (L - 1), memArc p (by omega) (by omega),
     (sym _ _).trans close⟩
  have t12 : touches adj A₁ A₂ := by
    refine ⟨p (k - 1), memArc p (by omega) (by omega), p k, memArc p le_rfl hkL, ?_⟩
    have h := step (k - 1) (by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
  have arcSubset (a b : ℕ) (hle : b ≤ L) : arc p a b ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hCycle (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hle), rfl⟩)
  refine ⟨branches, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hOutside
    · exact arcSubset 0 j (by omega)
    · exact arcSubset j k (by omega)
    · exact arcSubset k L le_rfl
  · intro i
    fin_cases i <;> first | exact conn | exact conn₀ | exact conn₁ | exact conn₂
  · intro i j hne
    fin_cases i <;> fin_cases j <;> first
      | exact (hne rfl).elim
      | exact d₀
      | exact d₀.symm
      | exact d₁
      | exact d₁.symm
      | exact d₂
      | exact d₂.symm
      | exact d01
      | exact d01.symm
      | exact d02
      | exact d02.symm
      | exact d12
      | exact d12.symm
  · intro i j hne
    fin_cases i <;> fin_cases j <;> first
      | exact (hne rfl).elim
      | exact t₀
      | exact touchesSymm sym t₀
      | exact t₁
      | exact touchesSymm sym t₁
      | exact t₂
      | exact touchesSymm sym t₂
      | exact t01
      | exact touchesSymm sym t01
      | exact t02
      | exact touchesSymm sym t02
      | exact t12
      | exact touchesSymm sym t12

end SharpBounds

#print axioms SharpBounds.k4_branches_of_three_cycle_attachments_on

end

section

namespace ModeFiveHadwiger

open Finset SimpleGraph

variable {n : ℕ}

def boolGraph (adj : Fin n → Fin n → Bool)
    (sym : ∀ u v, adj u v = adj v u) (loopless : ∀ u, adj u u = false) : SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨by intro u v h; exact (sym v u).trans h⟩
  loopless := ⟨fun u => by simp [loopless]⟩

def CutConn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ A : Finset (Fin n), A ⊆ S → A.Nonempty → A ≠ S →
    ∃ u ∈ A, ∃ v ∈ S \ A, G.Adj u v

abbrev InSet (S : Finset (Fin n)) := {v : Fin n // v ∈ S}

abbrev inGraph (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (InSet S) := G.induce (↑S : Set (Fin n))

noncomputable def reachSet (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : InSet S) :
    Finset (Fin n) := by
  classical
  exact S.filter fun v => ∃ hv : v ∈ S, (inGraph G S).Reachable r ⟨v, hv⟩

theorem mem_reachSet_iff (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (r : InSet S) (v : InSet S) :
    v.val ∈ reachSet G S r ↔ (inGraph G S).Reachable r v := by
  classical
  simp only [reachSet, mem_filter, v.property, true_and]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · exact fun h => ⟨trivial, h⟩

theorem reachSet_subset {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (r : InSet S) :
    reachSet G S r ⊆ S := by
  classical
  exact filter_subset _ _

theorem reachSet_closed {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (r : InSet S)
    {u v : Fin n} (hu : u ∈ reachSet G S r) (hv : v ∈ S) (he : G.Adj u v) :
    v ∈ reachSet G S r := by
  have huS := reachSet_subset r hu
  have H : (inGraph G S).Adj ⟨u, huS⟩ ⟨v, hv⟩ := he
  exact (mem_reachSet_iff G S r ⟨v, hv⟩).mpr
    (((mem_reachSet_iff G S r ⟨u, huS⟩).mp hu).trans H.reachable)

theorem reachable_of_cutConn {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : CutConn G S)
    (r v : InSet S) : (inGraph G S).Reachable r v := by
  classical
  by_contra hn
  have hv : v.val ∉ reachSet G S r := fun hm => hn ((mem_reachSet_iff G S r v).mp hm)
  have hneq : reachSet G S r ≠ S := fun he => hv (by rw [he]; exact v.property)
  have hne : (reachSet G S r).Nonempty := ⟨r, (mem_reachSet_iff G S r r).mpr .rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h.2 _ (reachSet_subset r) hne hneq
  obtain ⟨hbS, hbN⟩ := mem_sdiff.mp hb
  exact hbN (reachSet_closed r ha hbS hab)

private theorem walk_crosses {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (A : V → Prop) (hu : A u) (hv : ¬ A v) :
    ∃ x ∈ p.support, ∃ y ∈ p.support, A x ∧ ¬ A y ∧ G.Adj x y := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v h p ih =>
    by_cases hw : A w
    · obtain ⟨x,hx,y,hy,hxa,hya,hxy⟩ := ih hw hv
      exact ⟨x, by simpa only [Walk.support_cons] using List.mem_cons_of_mem _ hx,
        y, by simpa only [Walk.support_cons] using List.mem_cons_of_mem _ hy, hxa,hya,hxy⟩
    · exact ⟨u, by simp, w, by simp, hu, hw, h⟩

theorem reachSet_cutConn {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (r : InSet S) :
    CutConn G (reachSet G S r) := by
  classical
  have hr : r.val ∈ reachSet G S r := (mem_reachSet_iff G S r r).mpr .rfl
  refine ⟨⟨r,hr⟩, ?_⟩
  intro A hA hne hneq
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v,hv,hvA⟩ : ∃ v ∈ reachSet G S r, v ∉ A := by
    by_contra! hn
    exact hneq (Subset.antisymm hA hn)
  let u' : InSet S := ⟨u, reachSet_subset r (hA hu)⟩
  let v' : InSet S := ⟨v, reachSet_subset r hv⟩
  have huR := (mem_reachSet_iff G S r u').mp (hA hu)
  have hvR := (mem_reachSet_iff G S r v').mp hv
  obtain ⟨p⟩ := huR.symm.trans hvR
  obtain ⟨x,hx,y,hy,hxA,hyA,hxy⟩ := walk_crosses p (fun w : InSet S => w.val ∈ A) hu hvA
  have hyR : (inGraph G S).Reachable r y := huR.trans ⟨p.takeUntil y hy⟩
  exact ⟨x,hxA,y,mem_sdiff.mpr ⟨(mem_reachSet_iff G S r y).mpr hyR,hyA⟩,hxy⟩

end ModeFiveHadwiger

#print axioms ModeFiveHadwiger.reachable_of_cutConn
#print axioms ModeFiveHadwiger.reachSet_cutConn

end

section

namespace ModeFiveHadwiger

open Finset SimpleGraph

variable {n : ℕ}

/-- Connectivity on the active vertices after removal of at most two vertices. -/
def Robust (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ X : Finset (Fin n), X ⊆ S → X.card ≤ 2 → CutConn G (S \ X)

noncomputable def attachments (G : SimpleGraph (Fin n)) (C U : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact C.filter (fun v => ∃ u ∈ U, G.Adj u v)

theorem mem_attachments {G : SimpleGraph (Fin n)} {C U : Finset (Fin n)} {v : Fin n} :
    v ∈ attachments G C U ↔ v ∈ C ∧ ∃ u ∈ U, G.Adj u v := by
  classical
  exact mem_filter

theorem connectedSet_with_three_attachments
    {G : SimpleGraph (Fin n)} {S C : Finset (Fin n)}
    (robust : Robust G S) (hCS : C ⊆ S) (hC : 3 ≤ C.card) (hCS' : C ≠ S) :
    ∃ U : Finset (Fin n), U ⊆ S \ C ∧ CutConn G U ∧
      3 ≤ (attachments G C U).card := by
  classical
  obtain ⟨r, hrS, hrC⟩ : ∃ r ∈ S, r ∉ C := by
    by_contra! h
    exact hCS' (Subset.antisymm hCS h)
  let r' : InSet (S \ C) := ⟨r, mem_sdiff.mpr ⟨hrS,hrC⟩⟩
  let U := reachSet G (S \ C) r'
  have hU : U ⊆ S \ C := reachSet_subset r'
  have hcU := reachSet_cutConn (G := G) r'
  refine ⟨U, hU, hcU, ?_⟩
  let A := attachments G C U
  change 3 ≤ A.card
  by_contra! hsmall
  have hAC : A ⊆ C := fun _ h => (mem_attachments.mp h).1
  have hAS := hAC.trans hCS
  have hUA : U ⊆ S \ A := by
    intro x hx
    obtain ⟨hxS,hxC⟩ := mem_sdiff.mp (hU hx)
    exact mem_sdiff.mpr ⟨hxS, fun hxA => hxC (hAC hxA)⟩
  have hUC : U ≠ S \ A := by
    have hne : ¬ C ⊆ A := fun h => by have := card_le_card h; omega
    obtain ⟨c,hc,hcA⟩ := not_subset.mp hne
    intro he
    have hmU : c ∈ U := by rw [he]; exact mem_sdiff.mpr ⟨hCS hc,hcA⟩
    exact (mem_sdiff.mp (hU hmU)).2 hc
  obtain ⟨u,hu,v,hv,huv⟩ :=
    (robust A hAS (by omega)).2 U hUA hcU.1 hUC
  obtain ⟨hvSA,hvU⟩ := mem_sdiff.mp hv
  obtain ⟨hvS,hvA⟩ := mem_sdiff.mp hvSA
  by_cases hvC : v ∈ C
  · exact hvA (mem_attachments.mpr ⟨hvC,u,hu,huv⟩)
  · exact hvU (reachSet_closed r' hu (mem_sdiff.mpr ⟨hvS,hvC⟩) huv)

private theorem min_degree_erase_ge_two
    {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (robust : Robust G S) (hsize : 4 ≤ S.card) {w : Fin n} (hw : w ∈ S)
    [DecidableRel (inGraph G (S.erase w)).Adj] (u : InSet (S.erase w)) :
    2 ≤ (inGraph G (S.erase w)).degree u := by
  classical
  let H := inGraph G (S.erase w)
  let N := (H.neighborFinset u).image Subtype.val
  let X := insert w N
  by_contra! hdeg
  have hNcard : N.card = H.degree u := card_image_of_injective _ Subtype.val_injective
  have hNS : N ⊆ S := by
    intro v hv
    obtain ⟨z, _, rfl⟩ := mem_image.mp hv
    exact (mem_erase.mp z.property).2
  have hXS : X ⊆ S := insert_subset_iff.mpr ⟨hw, hNS⟩
  have hXcard : X.card ≤ 2 := by
    change H.degree u < 2 at hdeg
    change (insert w N).card ≤ 2
    have hle := card_insert_le w N
    omega
  have huX : u.val ∉ X := by
    intro hu
    rcases mem_insert.mp hu with hu | hu
    · exact (mem_erase.mp u.property).1 hu
    · obtain ⟨z,hz,he⟩ := mem_image.mp hu
      have he' : z = u := Subtype.ext he
      subst z
      exact H.loopless.irrefl u ((H.mem_neighborFinset u u).mp hz)
  have huRest : u.val ∈ S \ X := mem_sdiff.mpr ⟨(mem_erase.mp u.property).2, huX⟩
  have hrest : 2 ≤ (S \ X).card := by rw [card_sdiff_of_subset hXS]; omega
  have hneq : ({u.val} : Finset (Fin n)) ≠ S \ X := by
    intro he
    have hc := congrArg Finset.card he
    rw [card_singleton] at hc
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := (robust X hXS hXcard).2 {u.val}
    (singleton_subset_iff.mpr huRest) (singleton_nonempty _) hneq
  have ha' : a = u.val := mem_singleton.mp ha
  subst a
  obtain ⟨hb',_⟩ := mem_sdiff.mp hb
  obtain ⟨hbS,hbN⟩ := mem_sdiff.mp hb'
  have hbW : b ≠ w := fun h => hbN (mem_insert.mpr (Or.inl h))
  let z : InSet (S.erase w) := ⟨b, mem_erase.mpr ⟨hbW,hbS⟩⟩
  have hz : H.Adj u z := hab
  exact hbN (mem_insert.mpr (Or.inr (mem_image.mpr ⟨z, (H.mem_neighborFinset u z).mpr hz,rfl⟩)))

theorem robust_has_nonspanning_cycle {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (robust : Robust G S) (hsize : 4 ≤ S.card) :
    ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.support.toFinset ⊂ S := by
  classical
  obtain ⟨w,hw⟩ : S.Nonempty := card_pos.mp (by omega)
  let T := S.erase w
  let H := inGraph G T
  have hT : 0 < T.card := by dsimp only [T]; rw [card_erase_of_mem hw]; omega
  let _ : Nonempty (InSet T) := by
    obtain ⟨u,hu⟩ := card_pos.mp hT
    exact ⟨⟨u,hu⟩⟩
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hdeg (u : InSet T) : 2 ≤ H.degree u := min_degree_erase_ge_two robust hsize hw u
  have he : Nat.card (InSet T) ≤ H.edgeSet.ncard := by
    have hn : 2 * Fintype.card (InSet T) ≤ 2 * H.edgeFinset.card := by
      calc
        _ = ∑ _u : InSet T, (2 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ u : InSet T, H.degree u := sum_le_sum fun u _ => hdeg u
        _ = _ := H.sum_degrees_eq_twice_card_edges
    rw [H.edgeFinset_card] at hn
    rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard]
    omega
  obtain ⟨v,c,hc⟩ := H.exists_isCycle_of_card_le he
  let f : H →g G := ⟨Subtype.val, fun h => h⟩
  refine ⟨v.val, c.map f, hc.map Subtype.val_injective, ?_⟩
  have hsub : (c.map f).support.toFinset ⊆ T := by
    intro b hb
    simp only [List.mem_toFinset, Walk.support_map, List.mem_map] at hb
    obtain ⟨u,_,rfl⟩ := hb
    exact u.property
  exact lt_of_le_of_lt hsub (erase_ssubset hw)

end ModeFiveHadwiger

#print axioms ModeFiveHadwiger.connectedSet_with_three_attachments
#print axioms ModeFiveHadwiger.robust_has_nonspanning_cycle

end

section

namespace ModeFiveHadwiger

open Finset SimpleGraph

variable {n : ℕ}

/-- A model whose vertices lie in the active vertex set. -/
def K4On (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ P : Fin 4 → Finset (Fin n),
    (∀ i, P i ⊆ S) ∧
    (∀ i, CutConn G (P i)) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ i j, i ≠ j → ∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v)

theorem K4On.mono {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (h : K4On G S) (hst : S ⊆ T) : K4On G T := by
  obtain ⟨P,hP,hC,hd,he⟩ := h
  exact ⟨P,fun i => (hP i).trans hst,hC,hd,he⟩

private theorem cycle_image_eq {G : SimpleGraph (Fin n)} {a : Fin n}
    {c : G.Walk a a} (hc : c.IsCycle) :
    ((range c.length).image c.getVert) = c.support.toFinset := by
  classical
  ext v
  simp only [mem_image, mem_range, List.mem_toFinset, Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,rfl,hi.le⟩
  · rintro ⟨i,hi,hil⟩
    rcases hil.lt_or_eq with hlt | hlast
    · exact ⟨i,hlt,hi⟩
    · subst i
      refine ⟨0,by have := hc.three_le_length; omega, ?_⟩
      simpa using hi

private theorem internal_cycle_position {G : SimpleGraph (Fin n)} {a v : Fin n}
    {c : G.Walk a a} (hv : v ∈ c.support) (hne : a ≠ v) :
    ∃ j, 0 < j ∧ j < c.length ∧ c.getVert j = v := by
  obtain ⟨j, hj, hjL⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  refine ⟨j, ?_, ?_, hj⟩
  · by_contra! hj0
    have he : j = 0 := by omega
    subst j
    exact hne (by simpa using hj)
  · by_contra! hjL'
    have he : j = c.length := by omega
    subst j
    exact hne (by simpa using hj)

theorem k4_of_robust {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hG : Robust G S) (hsize : 4 ≤ S.card) : K4On G S := by
  classical
  obtain ⟨v,c,hc,hcS⟩ := robust_has_nonspanning_cycle hG hsize
  let C := c.support.toFinset
  have hC3 : 3 ≤ C.card := by
    change 3 ≤ c.support.toFinset.card
    rw [← cycle_image_eq hc, card_image_of_injOn _ (s := range c.length), card_range]
    · exact hc.three_le_length
    · intro i hi j hj he
      exact hc.getVert_injOn' (by have := mem_range.mp hi; simp only [Set.mem_ofPred_eq]; omega)
        (by have := mem_range.mp hj; simp only [Set.mem_ofPred_eq]; omega) he
  obtain ⟨U,hU,hUconn,hA⟩ := connectedSet_with_three_attachments hG hcS.le hC3 hcS.ne
  change 3 ≤ (attachments G C U).card at hA
  obtain ⟨a,ha,b,hb,b',hb',hab,hab',hbb'⟩ := two_lt_card.mp (show 2 < (attachments G C U).card by omega)
  obtain ⟨haC,haTouch⟩ := mem_attachments.mp ha
  obtain ⟨hbC,hbTouch⟩ := mem_attachments.mp hb
  obtain ⟨hb'C,hb'Touch⟩ := mem_attachments.mp hb'
  have haS : a ∈ c.support := List.mem_toFinset.mp haC
  let q := c.rotate a haS
  have hq : q.IsCycle := hc.rotate haS
  have hqSupport : q.support.toFinset = C := by
    ext z
    change z ∈ q.support.toFinset ↔ z ∈ c.support.toFinset
    simp [q]
  have hbQ : b ∈ q.support := List.mem_toFinset.mp (by rwa [hqSupport])
  have hb'Q : b' ∈ q.support := List.mem_toFinset.mp (by rwa [hqSupport])
  obtain ⟨j,hj0,hjL,hjb⟩ := internal_cycle_position hbQ hab
  obtain ⟨k,hk0,hkL,hkb'⟩ := internal_cycle_position hb'Q hab'
  have hjk : j ≠ k := by
    intro he
    exact hbb' (hjb.symm.trans (he ▸ hkb'))
  let adj : Fin n → Fin n → Bool := fun a b => decide (G.Adj a b)
  have hsym : ∀ a b, adj a b = adj b a := by
    intro v w
    by_cases h : G.Adj v w
    · have hw : G.Adj w v := h.symm
      simp [adj,h,hw]
    · have hw : ¬ G.Adj w v := fun he => h he.symm
      simp [adj,h,hw]
  have hinj : Set.InjOn q.getVert {i | i < q.length} := by
    intro i hi j hj he
    exact hq.getVert_injOn' (by simp only [Set.mem_ofPred_eq] at *; omega)
      (by simp only [Set.mem_ofPred_eq] at *; omega) he
  have hstep (i : ℕ) (hi : i + 1 < q.length) : adj (q.getVert i) (q.getVert (i + 1)) = true :=
    decide_eq_true_eq.mpr (q.adj_getVert_succ (by omega))
  have hclose : adj (q.getVert (q.length - 1)) (q.getVert 0) = true := by
    have hlen := hq.three_le_length
    have hh := q.adj_getVert_succ (i := q.length - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q.length), Walk.getVert_length] at hh
    exact decide_eq_true_eq.mpr (by simpa using hh)
  have hUdisj : Disjoint U ((range q.length).image q.getVert) := by
    rw [cycle_image_eq hq, hqSupport]
    exact disjoint_left.mpr fun _ hu hc => (mem_sdiff.mp (hU hu)).2 hc
  have hUS : U ⊆ S := hU.trans sdiff_subset
  have hqS : ((range q.length).image q.getVert) ⊆ S := by
    rw [cycle_image_eq hq, hqSupport]
    exact hcS.le
  have hconn : SharpBounds.HadwigerCutConnected adj U := by
    simpa only [SharpBounds.HadwigerCutConnected, CutConn, adj, decide_eq_true_eq] using hUconn
  have h0 : ∃ w ∈ U, adj w (q.getVert 0) = true := by
    simpa only [Walk.getVert_zero, adj, decide_eq_true_eq] using haTouch
  have h1 : ∃ w ∈ U, adj w (q.getVert j) = true := by
    simpa only [hjb, adj, decide_eq_true_eq] using hbTouch
  have h2 : ∃ w ∈ U, adj w (q.getVert k) = true := by
    simpa only [hkb', adj, decide_eq_true_eq] using hb'Touch
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · simpa only [K4On, CutConn, adj, decide_eq_true_eq] using
      SharpBounds.k4_branches_of_three_cycle_attachments_on hsym q.getVert hj0 hlt hkL
        hinj hstep hclose U hconn hUS hqS hUdisj h0 h1 h2
  · simpa only [K4On, CutConn, adj, decide_eq_true_eq] using
      SharpBounds.k4_branches_of_three_cycle_attachments_on hsym q.getVert hk0 hgt hjL
        hinj hstep hclose U hconn hUS hqS hUdisj h0 h2 h1

end ModeFiveHadwiger

#print axioms ModeFiveHadwiger.k4_of_robust

end

section

namespace ModeFiveHadwiger

open Finset SimpleGraph
variable {n : ℕ}

def ThreeColorOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v

def CliqueOn (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v

private theorem exist_perm_align {V W : Type*} [DecidableEq V] [DecidableEq W]
    (T : Finset V) (f g : V → W) (hf : Set.InjOn f ↑T) (hg : Set.InjOn g ↑T) :
    ∃ σ : Equiv.Perm W, ∀ x ∈ T, σ (g x) = f x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | insert x T hx ih =>
    obtain ⟨τ,hτ⟩ := ih ((hf.mono) (by simp))
      ((hg.mono) (by simp))
    refine ⟨τ.trans (Equiv.swap (τ (g x)) (f x)), ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact Equiv.swap_apply_left _ _
    · have hxy : x ≠ y := by rintro rfl; exact hx hy
      have hy' : y ∈ insert x T := mem_insert_of_mem hy
      have hne₁ : τ (g y) ≠ τ (g x) := fun e =>
        hxy ((hg (mem_insert_self _ _) hy' (τ.injective e.symm)))
      have hne₂ : τ (g y) ≠ f x := by
        intro e
        exact hxy (hf (mem_insert_self _ _) hy' ((hτ y hy).symm.trans e).symm)
      change Equiv.swap (τ (g x)) (f x) (τ (g y)) = f y
      rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₂, hτ y hy]

theorem threeColorOn_mono {G H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (h : ThreeColorOn H S) (hGH : G ≤ H) : ThreeColorOn G S := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f, fun u hu v hv he => hf u hu v hv (hGH he)⟩

theorem threeColorOn_glue {G : SimpleGraph (Fin n)} {S L R T : Finset (Fin n)}
    (cover : S = L ∪ R)
    (overlap : L ∩ R = T)
    (noEdge : ∀ u ∈ L \ R, ∀ v ∈ R \ L, ¬ G.Adj u v)
    (leftCol rightCol : Fin n → Fin 3)
    (leftProper : ∀ u ∈ L, ∀ v ∈ L, G.Adj u v → leftCol u ≠ leftCol v)
    (rightProper : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → rightCol u ≠ rightCol v)
    (leftInj : Set.InjOn leftCol ↑T) (rightInj : Set.InjOn rightCol ↑T) :
    ThreeColorOn G S := by
  classical
  obtain ⟨σ,hσ⟩ := exist_perm_align T leftCol rightCol leftInj rightInj
  let f : Fin n → Fin 3 := fun u => if u ∈ L then leftCol u else σ (rightCol u)
  have agreesLeft {u : Fin n} (hu : u ∈ L) : f u = leftCol u := ite_eq_left hu
  have agreesRight {u : Fin n} (hu : u ∈ R) : f u = σ (rightCol u) := by
    by_cases hL : u ∈ L
    · exact (agreesLeft hL).trans (hσ u (overlap ▸ mem_inter.mpr ⟨hL,hu⟩)).symm
    · exact ite_eq_right hL
  refine ⟨f, ?_⟩
  intro u hu v hv he
  rw [cover, mem_union] at hu hv
  by_cases hLu : u ∈ L
  · by_cases hLv : v ∈ L
    · rw [agreesLeft hLu, agreesLeft hLv]
      exact leftProper u hLu v hLv he
    · have hRv := hv.resolve_left hLv
      by_cases hRu : u ∈ R
      · rw [agreesRight hRu, agreesRight hRv]
        exact fun e => rightProper u hRu v hRv he (σ.injective e)
      · exact (noEdge u (mem_sdiff.mpr ⟨hLu,hRu⟩) v (mem_sdiff.mpr ⟨hRv,hLv⟩) he).elim
  · have hRu := hu.resolve_left hLu
    by_cases hRv : v ∈ R
    · rw [agreesRight hRu, agreesRight hRv]
      exact fun e => rightProper u hRu v hRv he (σ.injective e)
    · have hLv := hv.resolve_right hRv
      exact (noEdge v (mem_sdiff.mpr ⟨hLv,hRv⟩) u (mem_sdiff.mpr ⟨hRu,hLu⟩) he.symm).elim

theorem threeColorOn_glue_clique {G : SimpleGraph (Fin n)} {S L R T : Finset (Fin n)}
    (cover : S = L ∪ R)
    (overlap : L ∩ R = T)
    (noEdge : ∀ u ∈ L \ R, ∀ v ∈ R \ L, ¬ G.Adj u v)
    (clique : CliqueOn G T) (hL : ThreeColorOn G L) (hR : ThreeColorOn G R) :
    ThreeColorOn G S := by
  obtain ⟨f,hf⟩ := hL
  obtain ⟨g,hg⟩ := hR
  refine threeColorOn_glue cover overlap noEdge f g hf hg ?_ ?_
  · intro u hu v hv e
    by_contra h
    have hu' := mem_inter.mp (overlap.symm ▸ hu)
    have hv' := mem_inter.mp (overlap.symm ▸ hv)
    exact hf u hu'.1 v hv'.1 (clique u hu v hv h) e
  · intro u hu v hv e
    by_contra h
    have hu' := mem_inter.mp (overlap.symm ▸ hu)
    have hv' := mem_inter.mp (overlap.symm ▸ hv)
    exact hg u hu'.2 v hv'.2 (clique u hu v hv h) e

end ModeFiveHadwiger

#print axioms ModeFiveHadwiger.threeColorOn_glue
#print axioms ModeFiveHadwiger.threeColorOn_glue_clique

end

section

namespace ModeFiveHadwiger

open Finset SimpleGraph
variable {n : ℕ}

private theorem connected_inside_cut {G : SimpleGraph (Fin n)} {B A : Finset (Fin n)}
    (hB : CutConn G B)
    (hn : ∀ x ∈ B, x ∈ A → ∀ y ∈ B, y ∉ A → ¬ G.Adj x y)
    {u : Fin n} (hu : u ∈ B) (huA : u ∈ A) : B ⊆ A := by
  classical
  let I := B ∩ A
  have hI : I ⊆ B := inter_subset_left
  have hN : I.Nonempty := ⟨u, mem_inter.mpr ⟨hu,huA⟩⟩
  by_contra h
  have hnI : I ≠ B := fun e => h (show B ⊆ A by rw [← e]; exact inter_subset_right)
  obtain ⟨x,hx,y,hy,he⟩ := hB.2 I hI hN hnI
  obtain ⟨hxB,hxA⟩ := mem_inter.mp hx
  obtain ⟨hyB,hyI⟩ := mem_sdiff.mp hy
  exact hn x hxB hxA y hyB (fun hyA => hyI (mem_inter.mpr ⟨hyB,hyA⟩)) he

private theorem singleton_cutConn (G : SimpleGraph (Fin n)) (v : Fin n) : CutConn G {v} := by
  classical
  refine ⟨singleton_nonempty _, ?_⟩
  intro A hA hne hn
  obtain ⟨u,hu⟩ := hne
  have heu : u = v := mem_singleton.mp (hA hu)
  exact (hn (Subset.antisymm hA (singleton_subset_iff.mpr (heu ▸ hu)))).elim

private theorem insert_cutConn {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {a u : Fin n}
    (hU : CutConn G U) (hu : u ∈ U) (he : G.Adj a u) : CutConn G (insert a U) := by
  classical
  refine ⟨⟨a,mem_insert_self _ _⟩, ?_⟩
  intro A hA hne hneq
  by_contra hn
  have hno (x : Fin n) (hx : x ∈ A) (y : Fin n) (hy : y ∈ insert a U) (hyA : y ∉ A) :
      ¬ G.Adj x y := fun h => hn ⟨x,hx,y,mem_sdiff.mpr ⟨hy,hyA⟩,h⟩
  have hforce {v : Fin n} (hv : v ∈ U) (hvA : v ∈ A) : U ⊆ A :=
    connected_inside_cut hU (fun x _ hx y hy hya => hno x hx y (mem_insert_of_mem hy) hya) hv hvA
  by_cases ha : a ∈ A
  · have huA : u ∈ A := by
      by_contra h
      exact hno a ha u (mem_insert_of_mem hu) h he
    exact hneq (Subset.antisymm hA (insert_subset_iff.mpr ⟨ha,hforce hu huA⟩))
  · obtain ⟨v,hv⟩ := hne
    have hvU := (mem_insert.mp (hA hv)).resolve_left (fun h => ha (h ▸ hv))
    exact hno u (hforce hvU hv hu) a (mem_insert_self _ _) ha he.symm

private theorem cutConn_biUnion {G H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {B : Fin n → Finset (Fin n)} (hS : CutConn G S)
    (hB : ∀ v ∈ S, CutConn H (B v))
    (hEdge : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → ∃ x ∈ B v, ∃ y ∈ B w, H.Adj x y) :
    CutConn H (S.biUnion B) := by
  classical
  obtain ⟨v,hv⟩ := hS.1
  obtain ⟨x,hx⟩ := (hB v hv).1
  refine ⟨⟨x,mem_biUnion.mpr ⟨v,hv,hx⟩⟩, ?_⟩
  intro A hA hne hneq
  by_contra hn
  have hno (x : Fin n) (hx : x ∈ A) (y : Fin n) (hy : y ∈ S.biUnion B) (hyA : y ∉ A) :
      ¬ H.Adj x y := fun h => hn ⟨x,hx,y,mem_sdiff.mpr ⟨hy,hyA⟩,h⟩
  have hforce (v : Fin n) (hv : v ∈ S) {x : Fin n} (hx : x ∈ B v) (hxA : x ∈ A) :
      B v ⊆ A := connected_inside_cut (hB v hv)
        (fun _ _ hya z hz hza => hno _ hya z (mem_biUnion.mpr ⟨v,hv,hz⟩) hza) hx hxA
  let I := S.filter fun v => B v ⊆ A
  have hIS : I ⊆ S := filter_subset _ _
  have hI : I.Nonempty := by
    obtain ⟨y,hy⟩ := hne
    obtain ⟨w,hw,hyw⟩ := mem_biUnion.mp (hA hy)
    exact ⟨w,mem_filter.mpr ⟨hw,hforce w hw hyw hy⟩⟩
  have hneqI : I ≠ S := by
    intro equal
    apply hneq
    apply Subset.antisymm hA
    intro y hy
    obtain ⟨w,hw,hyw⟩ := mem_biUnion.mp hy
    have hwI : w ∈ I := by rw [equal]; exact hw
    exact (mem_filter.mp hwI).2 hyw
  obtain ⟨v,hv,w,hw,hvw⟩ := hS.2 I hIS hI hneqI
  obtain ⟨hwS,hwI⟩ := mem_sdiff.mp hw
  obtain ⟨x,hx,y,hy,hxy⟩ := hEdge v (hIS hv) w hwS hvw
  have hxA := (mem_filter.mp hv).2 hx
  have hyA : y ∉ A := fun h => hwI (mem_filter.mpr ⟨hwS,hforce w hwS hy h⟩)
  exact hno x hxA y (mem_biUnion.mpr ⟨w,hwS,hy⟩) hyA hxy

/-- Lift a branch model through pairwise disjoint connected vertex bags. -/
theorem lift_K4On {G H : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (model : K4On G S)
    (B : Fin n → Finset (Fin n))
    (hSub : ∀ v ∈ S, B v ⊆ T) (hConn : ∀ v ∈ S, CutConn H (B v))
    (hDisjoint : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (B v) (B w))
    (hEdge : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → ∃ x ∈ B v, ∃ y ∈ B w, H.Adj x y) :
    K4On H T := by
  classical
  obtain ⟨P,hP,hPC,hPD,hPE⟩ := model
  refine ⟨fun i => (P i).biUnion B, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp hx
    exact hSub v (hP i hv) hxv
  · intro i
    exact cutConn_biUnion (hPC i)
      (fun v hv => hConn v (hP i hv))
      (fun v hv w hw h => hEdge v (hP i hv) w (hP i hw) h)
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v,hvi,hxv⟩ := mem_biUnion.mp hx
    obtain ⟨w,hwj,hxw⟩ := mem_biUnion.mp hy
    have hvw : v ≠ w := by
      rintro rfl
      exact Finset.disjoint_left.mp (hPD i j hij) hvi hwj
    exact Finset.disjoint_left.mp (hDisjoint v (hP i hvi) w (hP j hwj) hvw) hxv hxw
  · intro i j hij
    obtain ⟨v,hvi,w,hwj,hvw⟩ := hPE i j hij
    obtain ⟨x,hx,y,hy,hxy⟩ := hEdge v (hP i hvi) w (hP j hwj) hvw
    exact ⟨x,mem_biUnion.mpr ⟨v,hvi,hx⟩,y,mem_biUnion.mpr ⟨w,hwj,hy⟩,hxy⟩

theorem add_edge_K4On_lift {G : SimpleGraph (Fin n)} {L S U : Finset (Fin n)} {a b : Fin n}
    (hLS : L ⊆ S) (hUS : U ⊆ S) (hUL : Disjoint U L)
    (hU : CutConn G U) (haU : ∃ a' ∈ U, G.Adj a a') (hbU : ∃ b' ∈ U, G.Adj b b')
    (model : K4On (G ⊔ edge a b) L) : K4On G S := by
  classical
  let B := fun v => if v = a then insert a U else {v}
  have hmem (v : Fin n) : v ∈ B v := by
    by_cases h : v = a
    · subst v; simp [B]
    · simp [B,h]
  have hBa : B a = insert a U := by simp [B]
  obtain ⟨a',ha',haa'⟩ := haU
  obtain ⟨b',hb',hbb'⟩ := hbU
  have hsub (v : Fin n) (hv : v ∈ L) : B v ⊆ S := by
    by_cases h : v = a
    · subst v; rw [hBa]; exact insert_subset_iff.mpr ⟨hLS hv,hUS⟩
    · simpa only [B,ite_eq_right h,singleton_subset_iff] using hLS hv
  have hconn (v : Fin n) (_ : v ∈ L) : CutConn G (B v) := by
    by_cases h : v = a
    · subst v; rw [hBa]; exact insert_cutConn hU ha' haa'
    · simpa only [B,ite_eq_right h] using singleton_cutConn G v
  have hdis (v : Fin n) (hv : v ∈ L) (w : Fin n) (hw : w ∈ L) (hvw : v ≠ w) :
      Disjoint (B v) (B w) := by
    have hins (x : Fin n) (hx : x ∈ L) (hne : a ≠ x) : Disjoint (insert a U) ({x} : Finset (Fin n)) := by
      classical
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain rfl := mem_singleton.mp hz'
      rcases mem_insert.mp hz with e | e
      · exact hne e.symm
      · exact Finset.disjoint_left.mp hUL e hx
    by_cases h1 : v = a
    · subst v
      simpa only [B,ite_eq_left rfl,ite_eq_right hvw.symm] using hins w hw hvw
    · by_cases h2 : w = a
      · subst w
        simpa only [B,ite_eq_left rfl,ite_eq_right hvw] using (hins v hv hvw.symm).symm
      · simpa only [B,ite_eq_right h1,ite_eq_right h2] using (disjoint_singleton.mpr hvw)
  refine lift_K4On model B hsub hconn hdis ?_
  intro v _ w _ he
  change G.Adj v w ∨ (edge a b).Adj v w at he
  rcases he with hg | hg
  · exact ⟨v,hmem v,w,hmem w,hg⟩
  · rcases ((edge_adj a b v w).mp hg).1 with ⟨hv,hw⟩ | ⟨hv,hw⟩
    all_goals subst v; subst w
    · exact ⟨b',(by rw [hBa]; exact mem_insert_of_mem hb'),b,hmem b,hbb'.symm⟩
    · exact ⟨b,hmem b,b',(by rw [hBa]; exact mem_insert_of_mem hb'),hbb'⟩

end ModeFiveHadwiger

#print axioms ModeFiveHadwiger.lift_K4On
#print axioms ModeFiveHadwiger.add_edge_K4On_lift

end

section

namespace ModeFiveHadwiger

open Finset SimpleGraph
variable {n : ℕ}

structure Separation (G : SimpleGraph (Fin n)) (S X A B : Finset (Fin n)) : Prop where
  cover : S \ X = A ∪ B
  disjoint : Disjoint A B
  noEdge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b
  leftNonempty : A.Nonempty
  rightNonempty : B.Nonempty

theorem Separation.swap {G : SimpleGraph (Fin n)} {S X A B : Finset (Fin n)}
    (sep : Separation G S X A B) : Separation G S X B A :=
  ⟨sep.cover.trans (union_comm _ _), sep.disjoint.symm,
    fun b hb a ha e => sep.noEdge a ha b hb e.symm, sep.rightNonempty, sep.leftNonempty⟩

theorem Separation.left_subset {G : SimpleGraph (Fin n)} {S X A B : Finset (Fin n)}
    (sep : Separation G S X A B) : A ⊆ S \ X := fun _ ha =>
  by rw [sep.cover]; exact mem_union_left _ ha

theorem Separation.right_subset {G : SimpleGraph (Fin n)} {S X A B : Finset (Fin n)}
    (sep : Separation G S X A B) : B ⊆ S \ X := sep.swap.left_subset

theorem exists_separation {G : SimpleGraph (Fin n)} {S X : Finset (Fin n)}
    (hne : (S \ X).Nonempty) (hcut : ¬ CutConn G (S \ X)) :
    ∃ A B, Separation G S X A B := by
  classical
  have hbad : ¬ ∀ A : Finset (Fin n), A ⊆ S \ X → A.Nonempty → A ≠ S \ X →
      ∃ u ∈ A, ∃ v ∈ (S \ X) \ A, G.Adj u v := fun h => hcut ⟨hne,h⟩
  push Not at hbad
  obtain ⟨A,hA,hAn,hAne,hno⟩ := hbad
  have hBn : ((S \ X) \ A).Nonempty := by
    by_contra hn
    apply hAne
    exact Subset.antisymm hA (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn))
  exact ⟨A,(S \ X) \ A, (union_sdiff_of_subset hA).symm, disjoint_sdiff, hno,hAn,hBn⟩

theorem Separation.side_data {G : SimpleGraph (Fin n)} {S X A B : Finset (Fin n)}
    (sep : Separation G S X A B) (hXS : X ⊆ S) :
    let L := A ∪ X
    let R := B ∪ X
    L ⊂ S ∧ R ⊂ S ∧ S = L ∪ R ∧ L ∩ R = X ∧
      ∀ u ∈ L \ R, ∀ v ∈ R \ L, ¬ G.Adj u v := by
  classical
  let L := A ∪ X
  let R := B ∪ X
  have hLS : L ⊆ S := union_subset (sep.left_subset.trans sdiff_subset) hXS
  have hRS : R ⊆ S := union_subset (sep.right_subset.trans sdiff_subset) hXS
  have hcover : S = L ∪ R := by
    apply Subset.antisymm _ (union_subset hLS hRS)
    intro v hv
    by_cases hx : v ∈ X
    · exact mem_union_left _ (mem_union_right _ hx)
    · have h : v ∈ A ∪ B := sep.cover ▸ mem_sdiff.mpr ⟨hv,hx⟩
      rcases mem_union.mp h with hA | hB
      · exact mem_union_left _ (mem_union_left _ hA)
      · exact mem_union_right _ (mem_union_left _ hB)
  have hover : L ∩ R = X := by
    apply Subset.antisymm _ (fun v hv => mem_inter.mpr ⟨mem_union_right _ hv,mem_union_right _ hv⟩)
    intro v hv
    obtain ⟨hL,hR⟩ := mem_inter.mp hv
    by_contra hX
    exact Finset.disjoint_left.mp sep.disjoint ((mem_union.mp hL).resolve_right hX)
      ((mem_union.mp hR).resolve_right hX)
  refine ⟨lt_of_le_of_ne hLS ?_, lt_of_le_of_ne hRS ?_, hcover, hover, ?_⟩
  · intro he
    obtain ⟨b,hb⟩ := sep.rightNonempty
    have hS := (mem_sdiff.mp (sep.right_subset hb)).1
    have hX := (mem_sdiff.mp (sep.right_subset hb)).2
    have hbL : b ∈ L := by change _ ∈ _ ∪ X; rw [he]; exact hS
    exact Finset.disjoint_left.mp sep.disjoint ((mem_union.mp hbL).resolve_right hX) hb
  · intro he
    obtain ⟨a,ha⟩ := sep.leftNonempty
    have hS := (mem_sdiff.mp (sep.left_subset ha)).1
    have hX := (mem_sdiff.mp (sep.left_subset ha)).2
    have haR : a ∈ R := by change _ ∈ _ ∪ X; rw [he]; exact hS
    exact Finset.disjoint_left.mp sep.disjoint ha ((mem_union.mp haR).resolve_right hX)
  · intro u hu v hv
    obtain ⟨huL,huR⟩ := mem_sdiff.mp hu
    obtain ⟨hvR,hvL⟩ := mem_sdiff.mp hv
    exact sep.noEdge u ((mem_union.mp huL).resolve_right (fun h => huR (mem_union_right _ h)))
      v ((mem_union.mp hvR).resolve_right (fun h => hvL (mem_union_right _ h)))

private theorem component_attaches_first
    {G : SimpleGraph (Fin n)} {S A B : Finset (Fin n)} {a b : Fin n}
    (sep : Separation G S {a,b} A B)
    (ha : a ∈ S) (hab : a ≠ b) (hcut : CutConn G (S.erase b)) (r : InSet B) :
    ∃ x ∈ reachSet G B r, G.Adj a x := by
  classical
  let U := reachSet G B r
  have hUB : U ⊆ B := reachSet_subset r
  have hUB' := hUB.trans sep.right_subset
  have hUS : U ⊆ S.erase b := by
    intro x hx
    obtain ⟨hxS,hxPair⟩ := mem_sdiff.mp (hUB' hx)
    exact mem_erase.mpr ⟨fun e => hxPair (mem_insert_of_mem (by simp [e])),hxS⟩
  have hUa : a ∉ U := fun h => (mem_sdiff.mp (hUB' h)).2 (mem_insert_self _ _)
  have hUneq : U ≠ S.erase b := fun he => hUa (by rw [he]; exact mem_erase.mpr ⟨hab,ha⟩)
  obtain ⟨x,hx,y,hy,hxy⟩ :=
    hcut.2 U hUS (reachSet_cutConn (G := G) r).1 hUneq
  obtain ⟨hyE,hyU⟩ := mem_sdiff.mp hy
  obtain ⟨hyb,hyS⟩ := mem_erase.mp hyE
  by_cases hya : y = a
  · subst y
    exact ⟨x,hx,hxy.symm⟩
  · have hyAB : y ∈ A ∪ B := sep.cover ▸ mem_sdiff.mpr ⟨hyS, by simp [hya,hyb]⟩
    rcases mem_union.mp hyAB with hyA | hyB
    · exact (sep.noEdge y hyA x (hUB hx) hxy.symm).elim
    · exact (hyU (reachSet_closed r hx hyB hxy)).elim

theorem fill_separation_preserves_noK4
    {G : SimpleGraph (Fin n)} {S A B : Finset (Fin n)} {a b : Fin n}
    (sep : Separation G S {a,b} A B)
    (hX : ({a,b} : Finset (Fin n)) ⊆ S) (hab : a ≠ b)
    (hCutA : CutConn G (S.erase a)) (hCutB : CutConn G (S.erase b))
    (hNot : ¬ K4On G S) :
    ¬ K4On (G ⊔ edge a b) (A ∪ {a,b}) := by
  classical
  intro hnew
  obtain ⟨r,hr⟩ := sep.rightNonempty
  let r' : InSet B := ⟨r,hr⟩
  let U := reachSet G B r'
  have hUB : U ⊆ B := reachSet_subset r'
  have hUS : U ⊆ S := hUB.trans (sep.right_subset.trans sdiff_subset)
  have hUL : Disjoint U (A ∪ {a,b}) := by
    apply Finset.disjoint_left.mpr
    intro u hu hL
    rcases mem_union.mp hL with hA | hT
    · exact Finset.disjoint_left.mp sep.disjoint hA (hUB hu)
    · exact (mem_sdiff.mp (sep.right_subset (hUB hu))).2 hT
  have ha : a ∈ S := hX (mem_insert_self _ _)
  have hb : b ∈ S := hX (mem_insert_of_mem (mem_singleton_self _))
  have sep' : Separation G S {b,a} A B := by simpa only [pair_comm] using sep
  exact hNot (add_edge_K4On_lift
    (union_subset (sep.left_subset.trans sdiff_subset) hX) hUS hUL
    (reachSet_cutConn r')
    (component_attaches_first sep ha hab hCutB r')
    (component_attaches_first sep' hb hab.symm hCutA r') hnew)

end ModeFiveHadwiger

#print axioms ModeFiveHadwiger.exists_separation
#print axioms ModeFiveHadwiger.fill_separation_preserves_noK4

end

section

namespace ModeFiveHadwiger

open Finset SimpleGraph
variable {n : ℕ}

private theorem threeColorOn_small {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : S.card ≤ 3) : ThreeColorOn G S := by
  classical
  obtain ⟨f⟩ : Nonempty (InSet S ↪ Fin 3) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_coe] using hS)
  let col : Fin n → Fin 3 := fun v => if hv : v ∈ S then f ⟨v,hv⟩ else 0
  refine ⟨col, ?_⟩
  intro u hu v hv he h
  have heq : f ⟨u,hu⟩ = f ⟨v,hv⟩ := by
    simpa only [col, dite_eq_left hu, dite_eq_left hv] using h
  exact he.ne (congrArg Subtype.val (f.injective heq))

private theorem small_separator {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hrob : ¬ Robust G S) :
    ∃ X : Finset (Fin n), X ⊆ S ∧ X.card ≤ 2 ∧ ¬ CutConn G (S \ X) ∧
      (X.card = 2 → ∀ v ∈ X, CutConn G (S.erase v)) := by
  classical
  by_cases h0 : CutConn G S
  · by_cases h1 : ∀ v ∈ S, CutConn G (S.erase v)
    · unfold Robust at hrob
      push Not at hrob
      obtain ⟨X,hX,hc,hbad⟩ := hrob
      exact ⟨X,hX,hc,hbad,fun _ v hv => h1 v (hX hv)⟩
    · push Not at h1
      obtain ⟨v,hv,h⟩ := h1
      exact ⟨{v}, singleton_subset_iff.mpr hv, by simp, by rwa [sdiff_singleton_eq_erase], by simp⟩
  · exact ⟨∅,empty_subset _,by simp,by simpa,by simp⟩

private theorem fill_edge_clique (G : SimpleGraph (Fin n)) (a b : Fin n) :
    CliqueOn (G ⊔ edge a b) {a,b} := by
  classical
  intro u hu v hv hne
  change G.Adj u v ∨ (edge a b).Adj u v
  apply Or.inr
  refine (edge_adj a b u v).mpr ⟨?_,hne⟩
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hua | hub <;> rcases hv with hva | hvb
  · exact (hne (hua.trans hva.symm)).elim
  · exact Or.inl ⟨hua,hvb⟩
  · exact Or.inr ⟨hub,hva⟩
  · exact (hne (hub.trans hvb.symm)).elim

private theorem fill_edge_no_crossing {G : SimpleGraph (Fin n)}
    {L R : Finset (Fin n)} {a b : Fin n} (hX : L ∩ R = {a,b})
    (hNo : ∀ u ∈ L \ R, ∀ v ∈ R \ L, ¬ G.Adj u v) :
    ∀ u ∈ L \ R, ∀ v ∈ R \ L, ¬ (G ⊔ edge a b).Adj u v := by
  classical
  intro u hu v hv e
  change G.Adj u v ∨ (edge a b).Adj u v at e
  rcases e with e | e
  · exact hNo u hu v hv e
  · have hmem : u ∈ ({a,b} : Finset (Fin n)) := by
      rcases ((edge_adj a b u v).mp e).1 with ⟨h,_⟩ | ⟨h,_⟩
      · rw [h]; exact mem_insert_self _ _
      · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
    rw [← hX] at hmem
    exact (mem_sdiff.mp hu).2 (mem_inter.mp hmem).2

theorem threeColorOn_of_noK4 (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hnok : ¬ K4On G S) : ThreeColorOn G S := by
  classical
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    by_cases hsmall : S.card ≤ 3
    · exact threeColorOn_small hsmall
    have hSize : 4 ≤ S.card := by omega
    by_cases hRob : Robust G S
    · exact (hnok (k4_of_robust hRob hSize)).elim
    obtain ⟨X,hXS,hXcard,hBad,hSingle⟩ := small_separator hRob
    have hNon : (S \ X).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset hXS]
      omega
    obtain ⟨A,B,sep⟩ := exists_separation hNon hBad
    let L := A ∪ X
    let R := B ∪ X
    obtain ⟨hL,hR,hC,hO,hNo⟩ := sep.side_data hXS
    change L ⊂ S at hL
    change R ⊂ S at hR
    change S = L ∪ R at hC
    change L ∩ R = X at hO
    change ∀ u ∈ L \ R, ∀ v ∈ R \ L, ¬ G.Adj u v at hNo
    by_cases hTwo : X.card = 2
    · obtain ⟨a,b,hab,hPair⟩ := card_eq_two.mp hTwo
      have haa : a ∈ X := by rw [hPair]; exact mem_insert_self _ _
      have hbb : b ∈ X := by rw [hPair]; exact mem_insert_of_mem (mem_singleton_self _)
      have hCutA := hSingle hTwo a haa
      have hCutB := hSingle hTwo b hbb
      have hsep : Separation G S {a,b} A B := by rw [← hPair]; exact sep
      have hXS' : ({a,b} : Finset (Fin n)) ⊆ S := by rw [← hPair]; exact hXS
      have hNL : ¬ K4On (G ⊔ edge a b) L := by
        have hEq : L = A ∪ {a,b} := by change A ∪ X = _; rw [hPair]
        rw [hEq]
        exact fill_separation_preserves_noK4 hsep hXS' hab hCutA hCutB hnok
      have hNR : ¬ K4On (G ⊔ edge a b) R := by
        have hEq : R = B ∪ {a,b} := by change B ∪ X = _; rw [hPair]
        rw [hEq]
        exact fill_separation_preserves_noK4 hsep.swap hXS' hab hCutA hCutB hnok
      have hO' : L ∩ R = ({a,b} : Finset (Fin n)) := hO.trans hPair
      have hClique : CliqueOn (G ⊔ edge a b) X := by rw [hPair]; exact fill_edge_clique G a b
      exact threeColorOn_mono
        (threeColorOn_glue_clique hC hO (fill_edge_no_crossing hO' hNo) hClique
          (ih L hL _ hNL) (ih R hR _ hNR)) le_sup_left
    · have hCli : CliqueOn G X := by
        intro u hu v hv hne
        have hc := one_lt_card.mpr ⟨u,hu,v,hv,hne⟩
        omega
      exact threeColorOn_glue_clique hC hO hNo hCli
        (ih L hL G (fun m => hnok (m.mono hL.le)))
        (ih R hR G (fun m => hnok (m.mono hR.le)))

end ModeFiveHadwiger

namespace SharpBounds

open ModeFiveHadwiger

theorem target_bound : HadwigerK4MinorChromaticBound 3 := by
  intro n adj hl hs hn
  let G := boolGraph adj hs hl
  have hnok : ¬ K4On G (Finset.univ : Finset (Fin n)) := by
    rintro ⟨P,_,hC,hD,hE⟩
    exact hn ⟨P,hC,hD,hE⟩
  obtain ⟨f,hf⟩ := threeColorOn_of_noK4 G Finset.univ hnok
  exact ⟨3,f,le_rfl,fun u v he => hf u (Finset.mem_univ _) v (Finset.mem_univ _) he⟩

end SharpBounds

#print axioms ModeFiveHadwiger.threeColorOn_of_noK4
#print axioms SharpBounds.target_bound

end


namespace SharpBounds

/-- The triangle forces at least three colors under the locked branch-set exclusion. -/
theorem hadwiger_k4_color_floor {C : ℝ} (h : HadwigerK4MinorChromaticBound C) : 3 ≤ C := by
  classical
  let adj : Fin 3 → Fin 3 → Bool := fun u v => decide (u ≠ v)
  have hl (u : Fin 3) : adj u u = false := by simp [adj]
  have hs (u v : Fin 3) : adj u v = adj v u := by
    by_cases e : u = v
    · subst v
      rfl
    · simp [adj,e,Ne.symm e]
  have noModel :
      ¬ ∃ P : Fin 4 → Finset (Fin 3),
        (∀ i : Fin 4, (P i).Nonempty ∧
          ∀ A : Finset (Fin 3), A ⊆ P i → A.Nonempty → A ≠ P i →
            ∃ u ∈ A, ∃ v ∈ P i \ A, adj u v = true) ∧
        (∀ i j : Fin 4, i ≠ j → Disjoint (P i) (P j)) ∧
        (∀ i j : Fin 4, i ≠ j → ∃ u ∈ P i, ∃ v ∈ P j, adj u v = true) := by
    rintro ⟨P,hP,hD,_⟩
    choose f hf using fun i => (hP i).1
    have hfInj : Function.Injective f := by
      intro i j he
      by_contra hij
      exact Finset.disjoint_left.mp (hD i j hij) (hf i) (he.symm ▸ hf j)
    have hc := Fintype.card_le_of_injective f hfInj
    norm_num at hc
  obtain ⟨K,c,hC,hc⟩ := h 3 adj hl hs noModel
  have hinj : Function.Injective c := by
    intro u v e
    by_contra! huv
    exact hc u v (decide_eq_true_eq.mpr huv) e
  have hK : 3 ≤ K := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hinj
  exact (show (3 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK).trans hC

/-- Three is the exact minimum coefficient. -/
theorem hadwiger_k4_bound_iff (C : ℝ) : HadwigerK4MinorChromaticBound C ↔ 3 ≤ C := by
  refine ⟨hadwiger_k4_color_floor, ?_⟩
  intro hC n adj hl hs noModel
  obtain ⟨K,c,hK,hc⟩ := target_bound n adj hl hs noModel
  exact ⟨K,c,hK.trans hC,hc⟩

end SharpBounds

#print axioms SharpBounds.hadwiger_k4_color_floor
#print axioms SharpBounds.hadwiger_k4_bound_iff
