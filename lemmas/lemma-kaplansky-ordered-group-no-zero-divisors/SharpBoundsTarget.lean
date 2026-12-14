/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kaplansky_ordered_group_no_zero_divisors/ -/

import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
open scoped Classical

noncomputable section

namespace CrowdSharp.Lemmas

/-- Higman–Mal'cev Bi-Ordered Group-Ring Domain Theorem (ℚ[G] Has No Zero Divisors When G Is Bi-Orderable) (`lemma-kaplansky-ordered-group-no-zero-divisors`): In any group G equipped with a strict total order invariant under left and right multiplication, the unique minimum product g_min(α) · g_min(β) cannot collide with any other pair x · y, forcing (α · β)(g_min(α) g_min(β)) = α(g_min(α)) β(g_min(β)) ≠ 0. -/
def qGroupMulOrd {G : Type} [Group G] (α β : G →₀ ℚ) (g : G) : ℚ :=
  ∑ x ∈ α.support, ∑ y ∈ β.support, if x * y = g then α x * β y else 0

def lemma_kaplansky_ordered_group_no_zero_divisors_spec : Prop :=
  ∀ (G : Type) [Group G] (lt : G → G → Prop),
    (∀ a b : G, a ≠ b → lt a b ∨ lt b a) ∧
    (∀ a b c : G, lt a b → lt b c → lt a c) ∧
    (∀ a : G, ¬ lt a a) ∧
    (∀ a b c : G, lt a b → lt (c * a) (c * b) ∧ lt (a * c) (b * c)) →
    ∀ α β : G →₀ ℚ, α ≠ 0 → β ≠ 0 →
      ∃ g : G, qGroupMulOrd α β g ≠ 0


private theorem min_of_strict_total {G : Type} (lt : G → G → Prop) {s : Finset G}
    (h : s.Nonempty) (htot : ∀ a b, a ≠ b → lt a b ∨ lt b a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∃ a ∈ s, ∀ x ∈ s, x = a ∨ lt a x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty h)
  | insert i s hi ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hmin⟩ := ih hs
      have hia : i ≠ a := fun e => hi (e ▸ ha)
      rcases htot i a hia with hlt | hgt
      · refine ⟨i, Finset.mem_insert_self i s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact Or.inl rfl
        · rcases hmin x hm with rfl | hax
          · exact Or.inr hlt
          · exact Or.inr (htrans i a x hlt hax)
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact Or.inr hgt
        · exact hmin x hm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨i, Finset.mem_singleton_self i, fun x hx =>
        Or.inl (Finset.mem_singleton.mp hx)⟩

theorem target_lemma : lemma_kaplansky_ordered_group_no_zero_divisors_spec := by
  intro G hG lt h α β hα hβ
  classical
  obtain ⟨htot, htrans, hirr, hmul⟩ := h
  obtain ⟨a, ha, hminA⟩ := min_of_strict_total lt (Finsupp.support_nonempty_iff.mpr hα) htot htrans
  obtain ⟨b, hb, hminB⟩ := min_of_strict_total lt (Finsupp.support_nonempty_iff.mpr hβ) htot htrans
  have unique (x : G) (hx : x ∈ α.support) (y : G) (hy : y ∈ β.support)
      (he : x*y = a*b) : x=a ∧ y=b := by
    rcases hminA x hx with hxa | hax <;> rcases hminB y hy with hyb | hby
    · exact ⟨hxa,hyb⟩
    · subst x
      exact False.elim (hirr _ (he ▸ (hmul b y a hby).1))
    · subst y
      exact False.elim (hirr _ (he ▸ (hmul a x b hax).2))
    · have hp := htrans _ _ _ (hmul a x b hax).2 (hmul b y x hby).1
      exact False.elim (hirr _ (he ▸ hp))
  refine ⟨a*b, ?_⟩
  unfold qGroupMulOrd
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b, if_pos rfl]
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    · intro y hy hne
      exact if_neg fun he => hne (unique a ha y hy he).2
    · exact fun hn => (hn hb).elim
  · intro x hx hne
    exact Finset.sum_eq_zero fun y hy => if_neg fun he => hne (unique x hx y hy he).1
  · exact fun hn => (hn ha).elim

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
