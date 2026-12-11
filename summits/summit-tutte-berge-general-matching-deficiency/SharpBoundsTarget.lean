/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-tutte-berge-general-matching-deficiency`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-tutte-berge-general-matching-deficiency/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.EquivFin

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Tutte–Berge General Graph Maximum-Matching Odd-Component Deficiency Theorem (`summit-tutte-berge-general-matching-deficiency`):
    In every finite undirected simple graph G = (V, E), twice the maximum matching size 2 ν(G) equals min_{U ⊆ V} (|V| + |U| − odd(G \ U)), generalizing both Hall's marriage theorem and Tutte's 1-factor theorem!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-tutte-berge-general-matching-deficiency/`. -/
def target_conjecture : Prop :=
  -- Formalizes Tutte's 1-Factor Duality Equivalence: a 2m-vertex simple graph has a perfect matching (involution σ with adj v (σ v))
  -- iff for every barrier U ⊆ V and every partition of V \ U into pairwise cross-disconnected non-empty parts C_0..C_{k-1},
  -- the number of odd-cardinality parts does not exceed |U|!
  ∀ (m : ℕ) (adj : Fin (2 * m) → Fin (2 * m) → Bool),
    (∀ u : Fin (2 * m), adj u u = false) →
    (∀ u v : Fin (2 * m), adj u v = adj v u) →
    ((∃ σ : Equiv.Perm (Fin (2 * m)),
      (∀ u : Fin (2 * m), σ (σ u) = u ∧ adj u (σ u) = true)) ↔
     (∀ (U : Finset (Fin (2 * m))) (k : ℕ) (part : Fin k → Finset (Fin (2 * m))),
      (∀ i : Fin k, Disjoint (part i) U) →
      (∀ i j : Fin k, i ≠ j → Disjoint (part i) (part j)) →
      (∀ i : Fin k, ∀ x ∈ part i, ∀ y : Fin (2 * m), y ∉ U → y ∉ part i → adj x y = false) →
      (Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)).card ≤ U.card))

/- @donor: fixed-point-free-involution-even-finset | Pair off any finite set closed under a fixed-point-free involution. -/
private theorem even_card_of_pairing {V : Type*} [DecidableEq V] (f : V → V)
    (hf : Function.Involutive f) (hne : ∀ v, f v ≠ v)
    (s : Finset V) (hs : ∀ v ∈ s, f v ∈ s) : Even s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hempty : s = ∅
    · simp [hempty]
    obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hw : f v ∈ s.erase v := Finset.mem_erase.mpr ⟨hne v,hs v hv⟩
    let t := (s.erase v).erase (f v)
    have ht : t ⊂ s :=
      (Finset.erase_ssubset hw).trans (Finset.erase_ssubset hv)
    have hclosed : ∀ w ∈ t, f w ∈ t := by
      intro w hwt
      obtain ⟨hwf,hwv,hws⟩ := by simpa only [t, Finset.mem_erase] using hwt
      refine Finset.mem_erase.mpr ⟨fun h => hwv (hf.injective h), ?_⟩
      exact Finset.mem_erase.mpr ⟨fun h => hwf (hf.injective (h.trans (hf v).symm)), hs w hws⟩
    obtain ⟨k,hk⟩ := ih t ht hclosed
    have hc : t.card + 2 = s.card := by
      have h1 := Finset.card_erase_add_one hv
      have h2 := Finset.card_erase_add_one hw
      dsimp [t]
      omega
    exact ⟨k + 1, by omega⟩

example : Even (Finset.univ : Finset Bool).card :=
  even_card_of_pairing Bool.not (by intro b; cases b <;> rfl)
    (by intro b; cases b <;> decide) Finset.univ (fun _ _ => Finset.mem_univ _)
/- @end_donor -/

theorem target_theorem : target_conjecture := by
  classical
  intro m adj hirr hsym
  constructor
  · rintro ⟨σ,hσ⟩ U k part _ hdis hno
    let I := Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)
    have hpair : Function.Involutive σ := fun v => (hσ v).1
    have hfix (v : Fin (2*m)) : σ v ≠ v := by
      intro h
      have ha := (hσ v).2
      rw [h, hirr] at ha
      contradiction
    have hex (i : I) : ∃ v ∈ part i, σ v ∈ U := by
      by_contra! hbad
      have hcl (v : Fin (2*m)) (hv : v ∈ part i) : σ v ∈ part i := by
        by_contra hnot
        have ha := hno i v hv (σ v) (hbad v hv) hnot
        rw [(hσ v).2] at ha
        contradiction
      obtain ⟨r,hr⟩ := even_card_of_pairing σ hpair hfix (part i) hcl
      have hi := (Finset.mem_filter.mp i.property).2
      omega
    choose f hfpart hfU using hex
    have hj : Function.Injective (fun i : I => (⟨σ (f i), hfU i⟩ : U)) := by
      intro i j h
      apply Subtype.ext
      by_contra hh
      have hv := σ.injective (congrArg Subtype.val h)
      exact (Finset.disjoint_left.mp (hdis i j hh)) (hfpart i) (hv ▸ hfpart j)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hj
  · intro h
    let G : SimpleGraph (Fin (2*m)) :=
      { Adj := fun a b => adj a b = true
        symm := ⟨by intro a b hab; exact (hsym b a).trans hab⟩
        loopless := ⟨by intro a ha; change adj a a = true at ha; rw [hirr] at ha; contradiction⟩ }
    have ht (u : Set (Fin (2*m))) : ¬ G.IsTutteViolator u := by
      let W := (⊤ : G.Subgraph).deleteVerts u
      let H := W.coe
      let U := u.toFinset
      letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
      let e := Fintype.equivFin H.ConnectedComponent
      let part (i : Fin (Fintype.card H.ConnectedComponent)) :=
        (Subtype.val '' (e.symm i).supp).toFinset
      have hnot (a : W.verts) : a.val ∉ u := by
        have ha := a.property
        change a.val ∈ Set.univ \ u at ha
        exact ha.2
      have hm (i : Fin (Fintype.card H.ConnectedComponent)) (v : Fin (2*m)) :
          v ∈ part i ↔ ∃ a : W.verts, a ∈ (e.symm i).supp ∧ a.val = v := by
        simp [part]
      have hd (i : Fin (Fintype.card H.ConnectedComponent)) : Disjoint (part i) U := by
        apply Finset.disjoint_left.mpr
        intro v hv hvU
        obtain ⟨a,_,rfl⟩ := (hm i v).mp hv
        exact hnot a (by simpa [U] using hvU)
      have hp (i j : Fin (Fintype.card H.ConnectedComponent)) (hij : i ≠ j) :
          Disjoint (part i) (part j) := by
        apply Finset.disjoint_left.mpr
        intro v hi hj
        obtain ⟨a,ha,rfl⟩ := (hm i v).mp hi
        obtain ⟨b,hb,he⟩ := (hm j a.val).mp hj
        have hab : b = a := Subtype.ext he
        subst b
        exact hij (e.symm.injective (SimpleGraph.ConnectedComponent.eq_of_common_vertex ha hb))
      have hn (i : Fin (Fintype.card H.ConnectedComponent)) (x : Fin (2*m)) (hx : x ∈ part i)
          (y : Fin (2*m)) (hy : y ∉ U) (hy' : y ∉ part i) : adj x y = false := by
        obtain ⟨a, ha, rfl⟩ := (hm i x).mp hx
        have hyu : y ∉ u := by simpa [U] using hy
        let b : W.verts := ⟨y, by exact ⟨Set.mem_univ _,hyu⟩⟩
        by_contra hneg
        have hxy : adj a.val y = true := by simpa using hneg
        have hadj : H.Adj a b := by
          change W.Adj a.val y
          exact SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _,hnot a,Set.mem_univ _,hyu,hxy⟩
        have hb := ((e.symm i).mem_supp_congr_adj hadj).mp ha
        exact hy' ((hm i y).mpr ⟨b,hb,rfl⟩)
      let J := Finset.univ.filter (fun i => (part i).card % 2 = 1)
      have hJ : J.card ≤ U.card := h U _ part hd hp hn
      have hcard (i : Fin (Fintype.card H.ConnectedComponent)) :
          (part i).card = (e.symm i).supp.ncard := by
        dsimp [part]
        rw [← Set.ncard_eq_toFinset_card']
        exact Set.ncard_image_of_injective _ Subtype.val_injective
      have hJ' : J.image e.symm = H.oddComponents.toFinset := by
        ext c
        simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_toFinset, SimpleGraph.oddComponents, Set.mem_setOf_eq, Nat.odd_iff, hcard]
        constructor
        · rintro ⟨i,hi,rfl⟩
          exact hi
        · intro hc
          exact ⟨e c, by simpa using hc, e.symm_apply_apply c⟩
      rw [← Finset.card_image_of_injective J e.symm.injective, hJ', ← Set.ncard_eq_toFinset_card'] at hJ
      change H.oddComponents.ncard ≤ u.toFinset.card at hJ
      rw [← Set.ncard_eq_toFinset_card'] at hJ
      exact not_lt_of_ge hJ
    obtain ⟨M,hM⟩ := G.tutte.mpr ht
    have hex := M.isPerfectMatching_iff.mp hM
    let f (v : Fin (2*m)) := (hex v).choose
    have ha (v : Fin (2*m)) : M.Adj v (f v) := (hex v).choose_spec.1
    have hi : Function.Involutive f := fun v => ((hex (f v)).choose_spec.2 v (ha v).symm).symm
    exact ⟨hi.toPerm f, fun v => ⟨hi v, M.adj_sub (ha v)⟩⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
