import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Minimum Nontrivial Unit Support Floor in 𝔽₂[G] via Augmentation Parity (|supp(α)| > 1 ⟹ |supp(α)| ≥ C) (`f2-group-ring-unit-min-nontrivial-support`):
    Largest universal constant C ≤ 3 such that every unit S ∈ 𝔽₂[G]× with |S| ≥ 2 satisfies |S| ≥ C. -/
def F2GroupRingUnitMinNontrivialSupport (C : ℝ) : Prop :=
  0 < C ∧
  ∀ {G : Type} [DecidableEq G] [Group G] (S T : Finset G),
    2 ≤ S.card →
    (∀ h : G, (((S.product T).filter (fun p : G × G => p.1 * p.2 = h)).card % 2 =
      if h = 1 then 1 else 0)) →
    C ≤ (S.card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem odd_support : ∀ {G : Type} [DecidableEq G] [Group G] (S T : Finset G),
    (∀ h : G, (((S.product T).filter (fun p : G × G => p.1*p.2=h)).card%2 = if h=1 then 1 else 0)) →
    S.card%2=1 ∧ T.card%2=1 := by
  intro G _ _ S T hc
  let u := S.product T
  let f : G × G → G := fun v => v.1*v.2
  let I := insert (1:G) (u.image f)
  let F := fun h => (u.filter (fun v => f v=h)).card
  have e : u.card = ∑ h ∈ I, F h := Finset.card_eq_sum_card_fiberwise
    (fun v hv => Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hv))
  have hm : (∑ h ∈ I, F h) ≡ F 1 [MOD 2] := Nat.sum_modEq_single
    (fun hn => False.elim (hn (Finset.mem_insert_self _ _)))
    (fun h _ hn => by simpa [F,u,f,Nat.ModEq,hn] using hc h)
  have hh : F 1 % 2 = 1 := by simpa [F,u,f] using hc 1
  change (∑ h ∈ I, F h) % 2 = F 1 % 2 at hm
  rw [← e, hh] at hm
  change (S.product T).card % 2 = 1 at hm
  have ep : (S.product T).card = S.card*T.card := Finset.card_product S T
  rw [ep, Nat.mul_mod] at hm
  have hS := Nat.mod_lt S.card (by decide : 0<2)
  have hT := Nat.mod_lt T.card (by decide : 0<2)
  constructor <;> by_contra hn
  · have h : S.card%2=0 := by omega
    simp [h] at hm
  · have h : T.card%2=0 := by omega
    simp [h] at hm
theorem target_bound : F2GroupRingUnitMinNontrivialSupport (3) := by
  refine ⟨by norm_num, ?_⟩
  intro G _ _ S T hcard hc
  have h := (odd_support S T hc).1
  exact_mod_cast (show 3 ≤ S.card by omega)
end SharpBounds

#print axioms SharpBounds.target_bound
