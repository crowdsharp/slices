import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

def B23SunflowerAbbottHansonLowerBound (c : ℝ) : Prop :=
  ∀ w : ℕ, 1 ≤ w →
    ∃ F : Finset (Finset ℕ),
      (∀ A ∈ F, A.card = w) ∧
      c ^ w ≤ (F.card : ℝ) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F,
        A ≠ B → B ≠ D → A ≠ D → ¬ (A ∩ B = B ∩ D ∧ B ∩ D = A ∩ D)

private def tag {w : ℕ} (i : Fin w) (b : Bool) : ℕ :=
  2 * i.val + if b then 1 else 0

private lemma tag_eq {w : ℕ} {i j : Fin w} {b c : Bool}
    (h : tag i b = tag j c) : i = j ∧ b = c := by
  cases b <;> cases c <;> simp [tag, Fin.ext_iff] at h ⊢ <;> omega

private def member {w : ℕ} (f : Fin w → Bool) : Finset ℕ :=
  Finset.univ.image (fun i => tag i (f i))

private lemma mem_member {w : ℕ} (f : Fin w → Bool) (i : Fin w) (b : Bool) :
    tag i b ∈ member f ↔ f i = b := by
  constructor
  · intro h
    obtain ⟨j, -, e⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, he⟩ := tag_eq e
    exact he
  · intro h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg (tag i) h⟩

private lemma member_injective {w : ℕ} : Function.Injective (@member w) := by
  intro f g h
  funext i
  have hi : tag i (f i) ∈ member f := (mem_member f i (f i)).mpr rfl
  rw [h] at hi
  exact ((mem_member g i (f i)).mp hi).symm

theorem target_bound : B23SunflowerAbbottHansonLowerBound 2 := by
  intro w _
  classical
  let F := (Finset.univ : Finset (Fin w → Bool)).image member
  refine ⟨F, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hA
    unfold member
    rw [Finset.card_image_of_injOn (fun i _ j _ e => (tag_eq e).1)]
    simp
  · have hc : F.card = 2 ^ w := by
      unfold F
      rw [Finset.card_image_of_injOn member_injective.injOn]
      rw [Finset.card_univ, Fintype.card_pi_const]
      simp
    exact_mod_cast hc.ge
  · intro A hA B hB D hD hab _ _ ⟨hABBD, hBDAD⟩
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hD
    have hne : f ≠ g := fun e => hab (congrArg member e)
    have hd : ∃ i, f i ≠ g i := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hd
    have hfit : h i = f i ∨ h i = g i := by
      cases hf : f i <;> cases hg : g i <;> cases hh : h i <;> simp_all
    rcases hfit with hf | hg
    · have hm : tag i (f i) ∈ member f ∩ member h :=
        Finset.mem_inter.mpr ⟨(mem_member _ _ _).mpr rfl, (mem_member _ _ _).mpr hf⟩
      rw [← hBDAD] at hm
      exact hi ((mem_member _ _ _).mp (Finset.mem_inter.mp hm).1).symm
    · have hm : tag i (g i) ∈ member g ∩ member h :=
        Finset.mem_inter.mpr ⟨(mem_member _ _ _).mpr rfl, (mem_member _ _ _).mpr hg⟩
      rw [← hABBD] at hm
      exact hi ((mem_member _ _ _).mp (Finset.mem_inter.mp hm).1)

#print axioms target_bound
end SharpBounds
