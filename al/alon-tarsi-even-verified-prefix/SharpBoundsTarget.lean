/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.AlonTarsiEvenVerifiedPrefixBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : AlonTarsiEvenVerifiedPrefixBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/al/alon-tarsi-even-verified-prefix/ (exclude .lake/) -/

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Alon–Tarsi Consecutive Even-Order Verified Prefix M (∀ 1 ≤ m ≤ C, AT(2m) ≠ 0) (`alon-tarsi-even-verified-prefix`):
    Largest consecutive prefix C such that AT(2m) ≠ 0 holds for all 1 ≤ m ≤ C. -/
def AlonTarsiEvenVerifiedPrefixBound (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ C →
    (∑ r : Fin (2 * m) → Equiv.Perm (Fin (2 * m)),
      if h : ∀ j : Fin (2 * m), Function.Bijective (fun i : Fin (2 * m) => r i j) then
        (∏ i : Fin (2 * m), (Equiv.Perm.sign (r i) : ℤ)) *
        (∏ j : Fin (2 * m), (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
      else 0) ≠ 0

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

private theorem orderTwo_nonzero :
    (∑ r : Fin 2 → Equiv.Perm (Fin 2), signedTerm r) ≠ 0 := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let r₀ : Fin 2 → Equiv.Perm (Fin 2) := ![1,τ]
  have h₀ : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r₀ i j) := by
    intro j
    fin_cases j
    · change Function.Bijective (fun i : Fin 2 => r₀ i 0)
      have h : (fun i : Fin 2 => r₀ i 0) = fun i => i := by
        funext i
        fin_cases i <;> simp [r₀,τ]
      rw [h]
      exact Function.bijective_id
    · change Function.Bijective (fun i : Fin 2 => r₀ i 1)
      have h : (fun i : Fin 2 => r₀ i 1) = τ := by
        funext i
        fin_cases i <;> simp [r₀,τ]
      rw [h]
      exact τ.bijective
  have hp (r : Fin 2 → Equiv.Perm (Fin 2)) : 0 ≤ signedTerm r := by
    by_cases h : ∀ j : Fin 2, Function.Bijective (fun i : Fin 2 => r i j)
    · rw [signedTermTwo r h]
      decide
    · simp only [signedTerm,dite_eq_right h,le_refl]
  have hsum := Finset.single_le_sum (s := Finset.univ) (f := signedTerm)
    (fun r _ => hp r) (Finset.mem_univ r₀)
  rw [signedTermTwo r₀ h₀] at hsum
  omega

private def mkPerm (f g : Fin 4 → Fin 4)
    (hl : ∀ i, g (f i)=i) (hr : ∀ i, f (g i)=i) : Equiv.Perm (Fin 4) :=
  ⟨f,g,hl,hr⟩

private def permutations : List (Equiv.Perm (Fin 4)) := [
  mkPerm ![0,1,2,3] ![0,1,2,3] (by decide) (by decide),
  mkPerm ![0,1,3,2] ![0,1,3,2] (by decide) (by decide),
  mkPerm ![0,2,1,3] ![0,2,1,3] (by decide) (by decide),
  mkPerm ![0,2,3,1] ![0,3,1,2] (by decide) (by decide),
  mkPerm ![0,3,1,2] ![0,2,3,1] (by decide) (by decide),
  mkPerm ![0,3,2,1] ![0,3,2,1] (by decide) (by decide),
  mkPerm ![1,0,2,3] ![1,0,2,3] (by decide) (by decide),
  mkPerm ![1,0,3,2] ![1,0,3,2] (by decide) (by decide),
  mkPerm ![1,2,0,3] ![2,0,1,3] (by decide) (by decide),
  mkPerm ![1,2,3,0] ![3,0,1,2] (by decide) (by decide),
  mkPerm ![1,3,0,2] ![2,0,3,1] (by decide) (by decide),
  mkPerm ![1,3,2,0] ![3,0,2,1] (by decide) (by decide),
  mkPerm ![2,0,1,3] ![1,2,0,3] (by decide) (by decide),
  mkPerm ![2,0,3,1] ![1,3,0,2] (by decide) (by decide),
  mkPerm ![2,1,0,3] ![2,1,0,3] (by decide) (by decide),
  mkPerm ![2,1,3,0] ![3,1,0,2] (by decide) (by decide),
  mkPerm ![2,3,0,1] ![2,3,0,1] (by decide) (by decide),
  mkPerm ![2,3,1,0] ![3,2,0,1] (by decide) (by decide),
  mkPerm ![3,0,1,2] ![1,2,3,0] (by decide) (by decide),
  mkPerm ![3,0,2,1] ![1,3,2,0] (by decide) (by decide),
  mkPerm ![3,1,0,2] ![2,1,3,0] (by decide) (by decide),
  mkPerm ![3,1,2,0] ![3,1,2,0] (by decide) (by decide),
  mkPerm ![3,2,0,1] ![2,3,1,0] (by decide) (by decide),
  mkPerm ![3,2,1,0] ![3,2,1,0] (by decide) (by decide)
]

private theorem perm_mem (p : Equiv.Perm (Fin 4)) : p ∈ permutations := by
  have hc : permutations.toFinset.card = Fintype.card (Equiv.Perm (Fin 4)) := by
    rw [Fintype.card_perm,Fintype.card_fin]
    decide +kernel
  apply List.mem_toFinset.mp
  rw [permutations.toFinset.eq_univ_of_card hc]
  exact Finset.mem_univ p

private def rowSign (f : Fin 4 → Fin 4) : ℤ :=
  (if f 0 < f 1 then 1 else -1) *
  ((if f 0 < f 2 then 1 else -1) * (if f 1 < f 2 then 1 else -1)) *
  (((if f 0 < f 3 then 1 else -1) * (if f 1 < f 3 then 1 else -1)) *
    (if f 2 < f 3 then 1 else -1))

private theorem sign_four (p : Equiv.Perm (Fin 4)) : (p.sign : ℤ) = rowSign p := by
  have h₀ : Finset.Iio (0:Fin 4) = ∅ := by decide
  have h₁ : Finset.Iio (1:Fin 4) = {0} := by decide
  have h₂ : Finset.Iio (2:Fin 4) = {0,1} := by decide
  have h₃ : Finset.Iio (3:Fin 4) = {0,1,2} := by decide
  have e₂ (f : Fin 4 → ℤˣ) : (∏ i ∈ ({0,1} : Finset (Fin 4)), f i) = f 0 * f 1 := by
    rw [Finset.prod_insert (by decide : (0:Fin 4) ∉ ({1}:Finset (Fin 4))),Finset.prod_singleton]
  have e₃ (f : Fin 4 → ℤˣ) : (∏ i ∈ ({0,1,2} : Finset (Fin 4)), f i) = f 0 * (f 1 * f 2) := by
    rw [Finset.prod_insert (by decide : (0:Fin 4) ∉ ({1,2}:Finset (Fin 4))),
      Finset.prod_insert (by decide : (1:Fin 4) ∉ ({2}:Finset (Fin 4))),Finset.prod_singleton]
  have castSign (a b : Fin 4) :
      Units.val (ite (a<b) (1:ℤˣ) (-1:ℤˣ)) = (if a<b then 1 else -1) := by
    split_ifs <;> rfl
  rw [Equiv.Perm.sign_eq_prod_prod_Iio,Fin.prod_univ_four,h₀,h₁,h₂,h₃,e₃,e₂,
    Finset.prod_empty,Finset.prod_singleton]
  simp only [Units.val_mul,one_mul,castSign]
  unfold rowSign
  ring

private def compatible (a b : Equiv.Perm (Fin 4)) : Bool := decide (∀ j, a j ≠ b j)

private def score (r : Fin 4 → Equiv.Perm (Fin 4)) : ℤ :=
  (∏ i, rowSign (r i)) * (∏ j, rowSign (fun i => r i j))

private def lastRow (a b c d : Equiv.Perm (Fin 4)) : Bool :=
  if compatible a d && compatible b d && compatible c d then
    decide (score ![a,b,c,d] = 1)
  else true

private def thirdRow (a b c : Equiv.Perm (Fin 4)) : Bool :=
  if compatible a c && compatible b c then permutations.all (lastRow a b c) else true

private def secondRow (a b : Equiv.Perm (Fin 4)) : Bool :=
  if compatible a b then permutations.all (thirdRow a b) else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem enumeration_valid :
    permutations.all (fun a => permutations.all (secondRow a)) = true := by
  decide +kernel

private theorem signedTermFour (r : Fin 4 → Equiv.Perm (Fin 4))
    (h : ∀ j : Fin 4, Function.Bijective (fun i : Fin 4 => r i j)) : signedTerm r = 1 := by
  have hcompat (i j : Fin 4) (hne : i ≠ j) : compatible (r i) (r j) = true :=
    decide_eq_true (fun k eq => hne ((h k).injective eq))
  have ha := List.all_eq_true.mp enumeration_valid (r 0) (perm_mem (r 0))
  have hb := List.all_eq_true.mp ha (r 1) (perm_mem (r 1))
  have hab := hcompat 0 1 (by decide)
  simp only [secondRow,hab,ite_true] at hb
  have hc := List.all_eq_true.mp hb (r 2) (perm_mem (r 2))
  have hac := hcompat 0 2 (by decide)
  have hbc := hcompat 1 2 (by decide)
  simp only [thirdRow,hac,hbc,Bool.and_self,ite_true] at hc
  have hd := List.all_eq_true.mp hc (r 3) (perm_mem (r 3))
  have had := hcompat 0 3 (by decide)
  have hbd := hcompat 1 3 (by decide)
  have hcd := hcompat 2 3 (by decide)
  simp only [lastRow,had,hbd,hcd,Bool.and_self,ite_true] at hd
  have e : (![r 0,r 1,r 2,r 3] : Fin 4 → Equiv.Perm (Fin 4)) = r := by
    funext i
    fin_cases i <;> rfl
  have hs : score r = 1 := e ▸ of_decide_eq_true hd
  unfold signedTerm
  rw [dite_eq_left h]
  simp only [sign_four]
  change score r = 1
  exact hs

private theorem orderFour_nonzero :
    (∑ r : Fin 4 → Equiv.Perm (Fin 4), signedTerm r) ≠ 0 := by
  let r₀ : Fin 4 → Equiv.Perm (Fin 4) :=
    ![mkPerm ![0,1,2,3] ![0,1,2,3] (by decide) (by decide),
    mkPerm ![1,2,3,0] ![3,0,1,2] (by decide) (by decide),
    mkPerm ![2,3,0,1] ![2,3,0,1] (by decide) (by decide),
    mkPerm ![3,0,1,2] ![1,2,3,0] (by decide) (by decide)]
  have hsym : ∀ i j, r₀ i j = r₀ j i := by decide +kernel
  have h₀ (j : Fin 4) : Function.Bijective (fun i : Fin 4 => r₀ i j) := by
    have he : (fun i : Fin 4 => r₀ i j) = r₀ j := funext (fun i => hsym i j)
    rw [he]
    exact (r₀ j).bijective
  have hp (r : Fin 4 → Equiv.Perm (Fin 4)) : 0 ≤ signedTerm r := by
    by_cases h : ∀ j : Fin 4, Function.Bijective (fun i : Fin 4 => r i j)
    · rw [signedTermFour r h]
      decide
    · simp only [signedTerm,dite_eq_right h,le_refl]
  have hsum := Finset.single_le_sum (s := Finset.univ) (f := signedTerm)
    (fun r _ => hp r) (Finset.mem_univ r₀)
  rw [signedTermFour r₀ h₀] at hsum
  omega

theorem target_bound : AlonTarsiEvenVerifiedPrefixBound 2 := by
  refine ⟨by norm_num,?_⟩
  intro m hm hM
  have hle : m ≤ 2 := by exact_mod_cast hM
  have he : m=1 ∨ m=2 := by omega
  rcases he with rfl | rfl
  · exact orderTwo_nonzero
  · exact orderFour_nonzero

#print axioms target_bound

end SharpBounds
