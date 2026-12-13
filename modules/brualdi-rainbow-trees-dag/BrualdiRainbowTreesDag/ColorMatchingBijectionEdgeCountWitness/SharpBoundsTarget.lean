import BrualdiRainbowTreesDag.Specs
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace BrualdiRainbowTreesDag.ColorMatchingBijectionEdgeCountWitness


theorem color_matching_size_m_ok : BrualdiRainbowTreesDag.Specs.ColorMatchingBijectionEdgeCountWitnessSpec := by
  classical
  intro m col _ hsym hmatch c
  let S := Finset.univ.filter (fun p : {q : Fin (2 * m) × Fin (2 * m) // q.1 < q.2} =>
    col p.val.1 p.val.2 = c)
  let E := {p // p ∈ S}
  let mate (u : Fin (2 * m)) := Classical.choose (hmatch u c).exists
  have hmate (u : Fin (2 * m)) : mate u ≠ u ∧ col u (mate u) = c :=
    Classical.choose_spec (hmatch u c).exists
  have unique (u v : Fin (2 * m)) (hv : v ≠ u) (hc : col u v = c) : mate u = v := by
    obtain ⟨w, hw, h⟩ := hmatch u c
    exact (h (mate u) (hmate u)).trans (h v ⟨hv, hc⟩).symm
  let L (p : E) := p.val.val.1
  let R (p : E) := p.val.val.2
  have hlt (p : E) : L p < R p := p.val.property
  have hc (p : E) : col (L p) (R p) = c := (Finset.mem_filter.mp p.property).2
  have left (p : E) : mate (L p) = R p := unique _ _ (hlt p).ne.symm (hc p)
  have right (p : E) : mate (R p) = L p := unique _ _ (hlt p).ne ((hsym _ _).trans (hc p))
  have byEndpoints (p q : E) (hL : L p = L q) (hR : R p = R q) : p = q :=
    Subtype.ext (Subtype.ext (Prod.ext hL hR))
  let f (p : E × Bool) : Fin (2 * m) := if p.2 then L p.1 else R p.1
  have hinj : Function.Injective f := by
    rintro ⟨p, ip⟩ ⟨q, iq⟩ h
    cases ip <;> cases iq <;> simp only [f, Bool.false_eq_true, ite_false, ite_true] at h
    · have hh := congrArg mate h
      rw [right, right] at hh
      exact Prod.ext (byEndpoints p q hh h) rfl
    · have hh := congrArg mate h
      rw [right, left] at hh
      exact False.elim ((hlt p).not_ge (hh.symm ▸ h ▸ (hlt q).le))
    · have hh := congrArg mate h
      rw [left, right] at hh
      exact False.elim ((hlt q).not_ge (hh ▸ h ▸ (hlt p).le))
    · have hh := congrArg mate h
      rw [left, left] at hh
      exact Prod.ext (byEndpoints p q h hh) rfl
  have hsurj : Function.Surjective f := by
    intro u
    rcases lt_or_gt_of_ne (hmate u).1.symm with h | h
    · let p : E := ⟨⟨(u, mate u), h⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hmate u).2⟩⟩
      exact ⟨(p, true), rfl⟩
    · let p : E := ⟨⟨(mate u, u), h⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hsym _ _).trans (hmate u).2⟩⟩
      exact ⟨(p, false), rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  change S.card = m
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  change Fintype.card (↥S) * 2 = 2 * m at hcard
  rw [Fintype.card_coe] at hcard
  omega

end BrualdiRainbowTreesDag.ColorMatchingBijectionEdgeCountWitness
