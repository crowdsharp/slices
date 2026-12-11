import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 𝔽₂[G] Augmentation Homomorphism Parity Lemma (α · β = 1 ⟹ |supp(α)| ≡ |supp(β)| ≡ 1 mod 2) (`lemma-f2-group-ring-augmentation-odd-support`): Proves via the augmentation map ε : 𝔽₂[G] → 𝔽₂ that any unit α ∈ 𝔽₂[G]× with α · β = 1 must have odd support cardinality |supp(α)| ≡ 1 (mod 2), immediately ruling out size-2 units. -/
def lemma_f2_group_ring_augmentation_odd_support_spec : Prop :=
  ∀ {G : Type} [DecidableEq G] [Group G] (S T : Finset G),
    (∀ h : G, (((S.product T).filter (fun p : G × G => p.1 * p.2 = h)).card % 2 =
      if h = 1 then 1 else 0)) →
    S.card % 2 = 1 ∧ T.card % 2 = 1

theorem target_lemma : lemma_f2_group_ring_augmentation_odd_support_spec := by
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

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
