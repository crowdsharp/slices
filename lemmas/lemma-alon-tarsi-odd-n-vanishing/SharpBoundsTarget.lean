/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_alon_tarsi_odd_n_vanishing/ -/

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Alon–Tarsi Odd-Order Exact Cancellation Lemma (∀ odd n ≥ 3, AT(n) = 0) (`lemma-alon-tarsi-odd-n-vanishing`): Proves via column-(0,1) swap involution (flipping all 2k + 1 row signs by (−1)^{2k+1} = −1 while preserving the commutative product of column signs) that AT(n) = 0 for all odd n ≥ 3. -/
def lemma_alon_tarsi_odd_n_vanishing_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∑ r : Fin (2 * k + 1) → Equiv.Perm (Fin (2 * k + 1)),
      if h : ∀ j : Fin (2 * k + 1), Function.Bijective (fun i : Fin (2 * k + 1) => r i j) then
        (∏ i : Fin (2 * k + 1), (Equiv.Perm.sign (r i) : ℤ)) *
        (∏ j : Fin (2 * k + 1), (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
      else 0) = 0

private noncomputable def signedTerm {n : ℕ}
    (r : Fin n → Equiv.Perm (Fin n)) : ℤ :=
  if h : ∀ j : Fin n, Function.Bijective (fun i : Fin n => r i j) then
    (∏ i : Fin n, (Equiv.Perm.sign (r i) : ℤ)) *
    (∏ j : Fin n, (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
  else 0

theorem target_lemma : lemma_alon_tarsi_odd_n_vanishing_spec := by
  intro k hk
  change (∑ r : Fin (2*k+1) → Equiv.Perm (Fin (2*k+1)), signedTerm r) = 0
  let n := 2*k+1
  let a : Fin n := ⟨0,by dsimp [n]; omega⟩
  let b : Fin n := ⟨1,by dsimp [n]; omega⟩
  have hab : a ≠ b := fun he => by have := congrArg Fin.val he; simp [a,b] at this
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hswap (j : Fin n) : τ (τ j) = j := Equiv.swap_apply_self _ _ _
  let move (r : Fin n → Equiv.Perm (Fin n)) : Fin n → Equiv.Perm (Fin n) :=
    fun i => r i * τ
  have move_apply (r : Fin n → Equiv.Perm (Fin n)) (i j : Fin n) :
      move r i j = r i (τ j) := rfl
  have inv (r : Fin n → Equiv.Perm (Fin n)) : move (move r) = r := by
    funext i
    ext j
    simp only [move_apply, hswap]
  let e : (Fin n → Equiv.Perm (Fin n)) ≃ (Fin n → Equiv.Perm (Fin n)) :=
    ⟨move,move,inv,inv⟩
  have hsτ : (Equiv.Perm.sign τ : ℤ) = -1 := by
    change (Equiv.Perm.sign (Equiv.swap a b) : ℤ) = -1
    rw [Equiv.Perm.sign_swap hab]
    rfl
  have hf (r : Fin n → Equiv.Perm (Fin n)) : signedTerm (move r) = -signedTerm r := by
    have hiff : (∀ j, Function.Bijective (fun i => move r i j)) ↔
        (∀ j, Function.Bijective (fun i => r i j)) := by
      constructor
      · intro h j
        simpa only [move_apply,hswap] using h (τ j)
      · intro h j
        simpa only [move_apply] using h (τ j)
    by_cases h : ∀ j, Function.Bijective (fun i => r i j)
    · have h' := hiff.mpr h
      have hrow : (∏ i, (Equiv.Perm.sign (move r i) : ℤ)) =
          -(∏ i, (Equiv.Perm.sign (r i) : ℤ)) := by
        simp only [move,Equiv.Perm.sign_mul,Units.val_mul,hsτ,Finset.prod_mul_distrib]
        have hn : (-1:ℤ)^n = -1 := by simp [n,pow_succ,pow_mul]
        simp [hn]
      have hcol : (∏ j, (Equiv.Perm.sign (Equiv.ofBijective _ (h' j)) : ℤ)) =
          (∏ j, (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ)) := by
        let f (j : Fin n) := (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ)
        calc
          _ = ∏ j, f (τ j) := by
            apply Finset.prod_congr rfl
            intro j _
            congr 1
          _ = _ := Equiv.prod_comp τ f
      simp only [signedTerm, dite_eq_left h, dite_eq_left h',hrow,hcol,neg_mul]
    · simp only [signedTerm,dite_eq_right h,dite_eq_right (mt hiff.mp h),neg_zero]
  have hsum : (∑ r, signedTerm (move r)) = ∑ r, signedTerm r :=
    Equiv.sum_comp e signedTerm
  simp_rw [hf,Finset.sum_neg_distrib] at hsum
  exact neg_eq_self.mp hsum

#print axioms target_lemma

end CrowdSharp.Lemmas
