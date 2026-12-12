import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 400000

namespace PropertyB344

def Good {α : Type} (H : Finset (Finset α)) (col : α → Bool) : Prop :=
  ∀ e ∈ H, (∃ x ∈ e, col x = true) ∧ (∃ y ∈ e, col y = false)

theorem pullback {α β : Type} [DecidableEq β] (f : α → β)
    {H : Finset (Finset α)} {col : β → Bool}
    (h : Good (H.image (Finset.image f)) col) : Good H (fun x => col (f x)) := by
  intro e he
  obtain ⟨⟨x, hx, hr⟩, ⟨y, hy, hb⟩⟩ := h (e.image f) (Finset.mem_image_of_mem _ he)
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  exact ⟨⟨x', hx', hr⟩, ⟨y', hy', hb⟩⟩

theorem colorSix (H : Finset (Finset (Fin 6))) (hs : H.card ≤ 6)
    (hc : ∀ e ∈ H, e.card = 3) : ∃ col, Good H col := by
  classical
  let colors := (Finset.univ : Finset (Fin 6)).powersetCard 3
  let bad := H ∪ H.image (fun e => eᶜ)
  have hb : bad.card ≤ 12 := by
    have hi : (H.image (fun e => eᶜ)).card ≤ H.card := Finset.card_image_le
    exact (Finset.card_union_le _ _).trans (by omega)
  have hg : colors.card = 20 := by
    norm_num [colors, Finset.card_powersetCard, Nat.choose]
  obtain ⟨red, hred, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad)
    (t := colors) (by omega)
  have hr := (Finset.mem_powersetCard.mp hred).2
  have hbcard : redᶜ.card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, hr]
  refine ⟨fun x => decide (x ∈ red), ?_⟩
  intro e he
  have hredexists : (redᶜ : Finset (Fin 6)).card = e.card := hbcard.trans (hc e he).symm
  have hnblue : ¬ e ⊆ red := by
    intro he'
    have eq := Finset.eq_of_subset_of_card_le he' (by rw [hc e he, hr])
    exact hn (Finset.mem_union_left _ (eq ▸ he))
  have hnred : ¬ e ⊆ redᶜ := by
    intro he'
    have eq := Finset.eq_of_subset_of_card_le he' hredexists.le
    have h : red ∈ H.image (fun a => aᶜ) :=
      Finset.mem_image.mpr ⟨e, he, by rw [eq, compl_compl]⟩
    exact hn (Finset.mem_union_right _ h)
  obtain ⟨x, hx, hxr⟩ := Finset.not_subset.mp hnred
  obtain ⟨y, hy, hyr⟩ := Finset.not_subset.mp hnblue
  exact ⟨⟨x, hx, by simpa using hxr⟩, ⟨y, hy, by simpa using hyr⟩⟩

theorem colorAll {α : Type} [DecidableEq α] (s : Finset α)
    (H : Finset (Finset α)) (hh : H.card ≤ 6)
    (he : ∀ e ∈ H, e ⊆ s ∧ e.card = 3) : ∃ col, Good H col := by
  classical
  induction s using Finset.strongInductionOn generalizing H with
  | _ s ih =>
    by_cases hs : s.card ≤ 6
    · have hc : Fintype.card (↥s) ≤ Fintype.card (Fin 6) := by simpa using hs
      obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
      let f (x : α) : Fin 6 := if hx : x ∈ s then emb ⟨x, hx⟩ else 0
      have hf : Set.InjOn f (↑s : Set α) := by
        intro x hx y hy hxy
        change x ∈ s at hx
        change y ∈ s at hy
        simpa only [f, dite_eq_left hx, dite_eq_left hy, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] using hxy
      obtain ⟨col, hp⟩ := colorSix (H.image (Finset.image f))
        (Finset.card_image_le.trans hh) (by
          intro e' he'
          obtain ⟨e, hem, rfl⟩ := Finset.mem_image.mp he'
          rw [Finset.card_image_of_injOn (hf.mono (he e hem).1), (he e hem).2])
      exact ⟨_, pullback f hp⟩
    · let covered := H.biUnion (fun e => e.powersetCard 2)
      have hcov : covered.card ≤ 18 := by
        calc
          _ ≤ H.card * 3 := Finset.card_biUnion_le_card_mul _ _ _ (by
            intro e hem
            rw [Finset.card_powersetCard, (he e hem).2]
            decide)
          _ ≤ 18 := by omega
      have hfull : 21 ≤ (s.powersetCard 2).card := by
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose 2 (show 7 ≤ s.card by omega)
      obtain ⟨pair, hpair, hnot⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (s := covered)
          (t := s.powersetCard 2) (by omega)
      obtain ⟨hsub, hp⟩ := Finset.mem_powersetCard.mp hpair
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp
      have hxs : x ∈ s := hsub (by simp)
      have hys : y ∈ s := hsub (by simp)
      have hsep (e) (hem : e ∈ H) : ¬ (x ∈ e ∧ y ∈ e) := by
        rintro ⟨hx, hy⟩
        apply hnot
        exact Finset.mem_biUnion.mpr ⟨e, hem, Finset.mem_powersetCard.mpr ⟨by intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha; exact hx; exact Finset.mem_singleton.mp ha ▸ hy,
          Finset.card_eq_two.mpr ⟨x, y, hxy, rfl⟩⟩⟩
      let f (z : α) := if z = y then x else z
      have hinj (e) (hem : e ∈ H) : Set.InjOn f (↑e : Set α) := by
        intro a ha b hb hab
        change a ∈ e at ha
        change b ∈ e at hb
        by_cases hay : a = y <;> by_cases hby : b = y
        · exact hay.trans hby.symm
        · have hxb : x = b := by simpa only [f, ite_eq_left hay, ite_eq_right hby] using hab
          exact (hsep e hem ⟨hxb.symm ▸ hb, hay ▸ ha⟩).elim
        · have hax : a = x := by simpa only [f, ite_eq_right hay, ite_eq_left hby] using hab
          exact (hsep e hem ⟨hax ▸ ha, hby ▸ hb⟩).elim
        · simpa only [f, ite_eq_right hay, ite_eq_right hby] using hab
      obtain ⟨col, hc⟩ := ih (s.erase y) (Finset.erase_ssubset hys)
        (H.image (Finset.image f)) (Finset.card_image_le.trans hh) (by
          intro e' he'
          obtain ⟨e, hem, rfl⟩ := Finset.mem_image.mp he'
          refine ⟨?_, by rw [Finset.card_image_of_injOn (hinj e hem), (he e hem).2]⟩
          intro z hz
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
          by_cases hay : a = y
          · simpa only [f, ite_eq_left hay] using Finset.mem_erase.mpr ⟨hxy, hxs⟩
          · simpa only [f, ite_eq_right hay] using Finset.mem_erase.mpr ⟨hay, (he e hem).1 ha⟩)
      exact ⟨_, pullback f hc⟩

end PropertyB344

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b54-property-b-m3-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Property B Lower Bound `m(3) ≥ C` (exact `7`):
    every 3-uniform hypergraph with strictly fewer than `C` edges is 2-colorable. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (v : ℕ) (H : Finset (Finset (Fin v))),
    (H.card : ℝ) < C → (∀ e ∈ H, e.card = 3) →
    ∃ col : Fin v → Bool, ∀ e ∈ H, (∃ x ∈ e, col x = true) ∧ (∃ y ∈ e, col y = false)

theorem target_bound : target_pred (7) := by
  intro v H hH he
  have hn : H.card < 7 := by exact_mod_cast hH
  exact PropertyB344.colorAll Finset.univ H (by omega)
    (fun e hem => ⟨Finset.subset_univ e, he e hem⟩)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
