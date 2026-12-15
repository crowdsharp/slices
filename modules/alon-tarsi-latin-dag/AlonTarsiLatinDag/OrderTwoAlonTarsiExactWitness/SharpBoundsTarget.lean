import AlonTarsiLatinDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical

namespace AlonTarsiLatinDag.OrderTwoAlonTarsiExactWitness

private noncomputable def signedTerm {n : ℕ}
    (r : Fin n → Equiv.Perm (Fin n)) : ℤ :=
  if h : ∀ j : Fin n, Function.Bijective (fun i : Fin n => r i j) then
    (∏ i : Fin n, (Equiv.Perm.sign (r i) : ℤ)) *
    (∏ j : Fin n, (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
  else 0

private theorem permTwo (p : Equiv.Perm (Fin 2)) :
    p = 1 ∨ p = Equiv.swap 0 1 := by
  have h01 : p 0 ≠ p 1 := fun h => (by decide : (0:Fin 2) ≠ 1) (p.injective h)
  have hzero (i : Fin 2) : i=0 ∨ i=1 := by fin_cases i <;> decide
  rcases hzero (p 0) with hz | hz <;> rcases hzero (p 1) with ho | ho
  · exact (h01 (hz.trans ho.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact hz
    · exact ho
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using hz
    · simpa using ho
  · exact (h01 (hz.trans ho.symm)).elim

private theorem signedTermTwo
    (r : Fin 2 → Equiv.Perm (Fin 2))
    (h : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r i j)) :
    signedTerm r = 1 := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsign : (Equiv.Perm.sign τ : ℤ) = -1 := by
    unfold τ
    rw [Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]
    rfl
  have hne : r 0 ≠ r 1 := fun he =>
    (by decide : (0:Fin 2) ≠ 1) ((h 0).injective (congrArg (fun p : Equiv.Perm (Fin 2) => p 0) he))
  let col (j : Fin 2) := Equiv.ofBijective (fun i : Fin 2 => r i j) (h j)
  change (if h' : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r i j) then
    (∏ i, (Equiv.Perm.sign (r i) : ℤ)) *
    (∏ j, (Equiv.Perm.sign (Equiv.ofBijective _ (h' j)) : ℤ)) else 0) = 1
  rw [dite_eq_left h, Fin.prod_univ_two, Fin.prod_univ_two]
  change ((Equiv.Perm.sign (r 0) : ℤ)*(Equiv.Perm.sign (r 1) : ℤ)) *
    ((Equiv.Perm.sign (col 0) : ℤ)*(Equiv.Perm.sign (col 1) : ℤ)) = 1
  rcases permTwo (r 0) with h0 | h0 <;> rcases permTwo (r 1) with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · change r 1 = τ at h1
    have e0 : col 0 = 1 := by
      apply Equiv.ext
      intro i
      change r i 0 = i
      fin_cases i <;> simp [h0,h1,τ]
    have e1 : col 1 = τ := by
      apply Equiv.ext
      intro i
      change r i 1 = τ i
      fin_cases i <;> simp [h0,h1,τ]
    simp [h0,h1,e0,e1,hsign]
  · change r 0 = τ at h0
    have e0 : col 0 = τ := by
      apply Equiv.ext
      intro i
      change r i 0 = τ i
      fin_cases i <;> simp [h0,h1,τ]
    have e1 : col 1 = 1 := by
      apply Equiv.ext
      intro i
      change r i 1 = i
      fin_cases i <;> simp [h0,h1,τ]
    simp [h0,h1,e0,e1,hsign]
  · exact (hne (h0.trans h1.symm)).elim
theorem order_two_alon_tarsi_ok : AlonTarsiLatinDag.Specs.OrderTwoAlonTarsiExactWitnessSpec := by
  suffices h : Specs.alonTarsiSum 2 = 2 from ⟨h, by rw [h]; decide⟩
  change (∑ r : Fin 2 → Equiv.Perm (Fin 2), signedTerm r) = 2
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let r₀ : Fin 2 → Equiv.Perm (Fin 2) := ![1, τ]
  let r₁ : Fin 2 → Equiv.Perm (Fin 2) := ![τ, 1]
  have h₀ : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r₀ i j) := by
    intro j
    fin_cases j
    · change Function.Bijective (fun i : Fin 2 => r₀ i 0)
      have he : (fun i : Fin 2 => r₀ i 0) = fun i => i := by
        funext i
        fin_cases i <;> simp [r₀, τ]
      rw [he]
      exact Function.bijective_id
    · change Function.Bijective (fun i : Fin 2 => r₀ i 1)
      have he : (fun i : Fin 2 => r₀ i 1) = τ := by
        funext i
        fin_cases i <;> simp [r₀, τ]
      rw [he]
      exact τ.bijective
  have h₁ (j : Fin 2) : Function.Bijective (fun i : Fin 2 => r₁ i j) := by
    have he : (fun i : Fin 2 => r₁ i j) = (fun i => r₀ i j) ∘ τ := by
      funext i
      fin_cases i <;> simp [r₀, r₁, τ]
    rw [he]
    exact (h₀ j).comp τ.bijective
  have hne : r₀ ≠ r₁ := by
    intro he
    have h := congrArg (fun r : Fin 2 → Equiv.Perm (Fin 2) => r 0 0) he
    simp [r₀,r₁,τ] at h
  have Latin (r : Fin 2 → Equiv.Perm (Fin 2))
      (hr : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r i j)) : r = r₀ ∨ r = r₁ := by
    have hh : r 0 ≠ r 1 := fun e => (by decide : (0 : Fin 2) ≠ 1)
      ((hr 0).injective (congrArg (fun f : Equiv.Perm (Fin 2) => f 0) e))
    rcases permTwo (r 0) with e₀ | e₀ <;> rcases permTwo (r 1) with e₁ | e₁
    · exact (hh (e₀.trans e₁.symm)).elim
    · left
      funext i
      fin_cases i <;> simp [r₀, τ, e₀, e₁]
    · right
      funext i
      fin_cases i <;> simp [r₁, τ, e₀, e₁]
    · exact (hh (e₀.trans e₁.symm)).elim
  have hterm (r : Fin 2 → Equiv.Perm (Fin 2)) : signedTerm r =
      (if r = r₀ then 1 else 0) + (if r = r₁ then 1 else 0) := by
    by_cases h : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r i j)
    · rcases Latin r h with rfl | rfl
      · simp [signedTermTwo _ h₀, hne]
      · simp [signedTermTwo _ h₁, hne.symm]
    · have h01 : r ≠ r₀ := fun he => h (he.symm ▸ h₀)
      have h11 : r ≠ r₁ := fun he => h (he.symm ▸ h₁)
      simp only [signedTerm, dif_neg h, if_neg h01, if_neg h11, add_zero]
  simp_rw [hterm]
  simp [Finset.sum_add_distrib]

end AlonTarsiLatinDag.OrderTwoAlonTarsiExactWitness
