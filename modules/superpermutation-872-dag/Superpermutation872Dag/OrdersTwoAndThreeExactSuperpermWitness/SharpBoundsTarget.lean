import Superpermutation872Dag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace Superpermutation872Dag.OrdersTwoAndThreeExactSuperpermWitness

open Superpermutation872Dag.Specs

private theorem startEmbedding (n L : ℕ) (w : Fin L → Fin n) (hw : IsSuperpermutation n L w) :
    ∃ f : Equiv.Perm (Fin n) ↪ Fin (L + 1 - n), ∀ (π : Equiv.Perm (Fin n))
      (j : Fin n) (idx : Fin L), idx.val = (f π).val + j.val → w idx = π j := by
  classical
  choose pos hpos hword using hw
  let f (π : Equiv.Perm (Fin n)) : Fin (L + 1 - n) := ⟨pos π, by have := hpos π; omega⟩
  have hinj : Function.Injective f := by
    intro π σ he
    have heq : pos π = pos σ := congrArg Fin.val he
    apply Equiv.ext
    intro j
    have hij : pos π + j.val < L := by have := hpos π; have := j.isLt; omega
    let idx : Fin L := ⟨pos π + j.val, hij⟩
    exact (hword π j idx rfl).symm.trans (hword σ j idx (by simp [idx, heq]))
  exact ⟨⟨f, hinj⟩, hword⟩

private def w2 : Fin 3 → Fin 2 := ![0,1,0]

private theorem exists2 : IsSuperpermutation 2 3 w2 := by
  intro π
  have h01 : π 0 ≠ π 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (π.injective h)
  have h : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
    generalize π 0 = a at *
    generalize π 1 = b at *
    fin_cases a <;> fin_cases b <;> simp_all
  rcases h with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · refine ⟨0, by decide, ?_⟩
    intro j idx hi
    have he : idx = ⟨j.val, by have := j.isLt; omega⟩ := Fin.ext (by simpa using hi)
    rw [he]
    fin_cases j <;> simp [w2, h0, h1]
  · refine ⟨1, by decide, ?_⟩
    intro j idx hi
    have he : idx = ⟨1 + j.val, by have := j.isLt; omega⟩ := Fin.ext hi
    rw [he]
    fin_cases j <;> simp [w2, h0, h1]

private theorem no2 : ¬ ∃ w : Fin 2 → Fin 2, IsSuperpermutation 2 2 w := by
  rintro ⟨w, hw⟩
  obtain ⟨f, _⟩ := startEmbedding 2 2 w hw
  have h := Fintype.card_le_of_embedding f
  norm_num [Fintype.card_perm, Fintype.card_fin] at h

private def w3 : Fin 9 → Fin 3 := ![0,1,2,0,1,0,2,1,0]

private theorem exists3 : IsSuperpermutation 3 9 w3 := by
  intro π
  have h01 : π 0 ≠ π 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (π.injective h)
  have h02 : π 0 ≠ π 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (π.injective h)
  have h12 : π 1 ≠ π 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (π.injective h)
  have h : (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨ (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
      (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) ∨ (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2) ∨
      (π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1) ∨ (π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0) := by
    generalize π 0 = a at *
    generalize π 1 = b at *
    generalize π 2 = c at *
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have witness (s : ℕ) (hs : s + 3 ≤ 9)
      (hword : ∀ j : Fin 3, w3 ⟨s + j.val, by have := j.isLt; omega⟩ = π j) :
      ∃ p : ℕ, p + 3 ≤ 9 ∧ ∀ (j : Fin 3) (idx : Fin 9), idx.val = p + j.val → w3 idx = π j := by
    refine ⟨s, hs, fun j idx hidx => ?_⟩
    have he : idx = ⟨s + j.val, by have := j.isLt; omega⟩ := Fin.ext hidx
    simpa only [he] using hword j
  rcases h with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · exact witness 0 (by decide) (fun j => by fin_cases j <;> simp [w3, h0, h1, h2])
  · exact witness 1 (by decide) (fun j => by fin_cases j <;> simp [w3, h0, h1, h2])
  · exact witness 2 (by decide) (fun j => by fin_cases j <;> simp [w3, h0, h1, h2])
  · exact witness 4 (by decide) (fun j => by fin_cases j <;> simp [w3, h0, h1, h2])
  · exact witness 5 (by decide) (fun j => by fin_cases j <;> simp [w3, h0, h1, h2])
  · exact witness 6 (by decide) (fun j => by fin_cases j <;> simp [w3, h0, h1, h2])

private def window (w : Fin 8 → Fin 3) (s : Fin 6) (j : Fin 3) : Fin 3 :=
  w ⟨s.val + j.val, by have := s.isLt; have := j.isLt; omega⟩

private theorem sameThird {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : a = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private theorem repeatAfterThree (w : Fin 8 → Fin 3)
    (hwin : ∀ s : Fin 6, Function.Injective (window w s)) (i : ℕ) (hi : i < 5) :
    w ⟨i, by omega⟩ = w ⟨i + 3, by omega⟩ := by
  let s : Fin 6 := ⟨i, by omega⟩
  let t : Fin 6 := ⟨i + 1, by omega⟩
  have h01 : window w s 0 ≠ window w s 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hwin s h)
  have h02 : window w s 0 ≠ window w s 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hwin s h)
  have h12 : window w s 1 ≠ window w s 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hwin s h)
  have h13 : window w t 0 ≠ window w t 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hwin t h)
  have h23 : window w t 1 ≠ window w t 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hwin t h)
  exact sameThird h01 h02 h12 h13 h23

private theorem no3 : ¬ ∃ w : Fin 8 → Fin 3, IsSuperpermutation 3 8 w := by
  rintro ⟨w, hw⟩
  obtain ⟨f, hf⟩ := startEmbedding 3 8 w hw
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card (⇑f)).mpr
      ⟨f.injective, by norm_num [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]⟩).2
  have hperm (π : Equiv.Perm (Fin 3)) : window w (f π) = π := by
    funext j
    exact hf π j _ rfl
  have hwin (i : Fin 6) : Function.Injective (window w i) := by
    obtain ⟨π, rfl⟩ := hsurj i
    rw [hperm]
    exact π.injective
  have he : window w 0 = window w 3 := by
    funext j
    fin_cases j
    · exact repeatAfterThree w hwin 0 (by decide)
    · exact repeatAfterThree w hwin 1 (by decide)
    · exact repeatAfterThree w hwin 2 (by decide)
  obtain ⟨π, hp⟩ := hsurj 0
  obtain ⟨σ, hs⟩ := hsurj 3
  have hπσ : π = σ := by
    apply Equiv.ext
    intro j
    have h := congrFun he j
    rw [← hp, ← hs, hperm, hperm] at h
    exact h
  exact (by decide : (0 : Fin 6) ≠ 3) (hp.symm.trans (hπσ ▸ hs))

theorem n2_n3_exact_superperm_ok : Superpermutation872Dag.Specs.OrdersTwoAndThreeExactSuperpermWitnessSpec := by
  exact ⟨⟨w2, exists2⟩, no2, ⟨w3, exists3⟩, no3⟩

end Superpermutation872Dag.OrdersTwoAndThreeExactSuperpermWitness
