import AlonTarsiLatinDag.Specs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped Classical

namespace AlonTarsiLatinDag.TopRowFactorialNormalizationAdapter

open scoped BigOperators

private abbrev Rows (n : ℕ) := Fin n → Equiv.Perm (Fin n)

private abbrev Latin {n : ℕ} (r : Rows n) : Prop :=
  ∀ j, Function.Bijective (fun i => r i j)

private noncomputable def rowTerm {n : ℕ} (r : Rows n) : ℤ :=
  if h : Latin r then
    (∏ i, (Equiv.Perm.sign (r i) : ℤ)) *
    (∏ j, (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
  else 0

private def relabel {n : ℕ} (s : Equiv.Perm (Fin n)) : Equiv.Perm (Rows n) where
  toFun r i := s * r i
  invFun r i := s⁻¹ * r i
  left_inv r := by funext i; simp [← mul_assoc]
  right_inv r := by funext i; simp [← mul_assoc]

private theorem relabel_latin {n : ℕ} (s : Equiv.Perm (Fin n)) (r : Rows n) :
    Latin (relabel s r) ↔ Latin r := by
  constructor
  · intro h j
    have h' := s.symm.bijective.comp (h j)
    convert h' using 1
    funext i
    change r i j = s.symm (s (r i j))
    simp
  · intro h j
    exact s.bijective.comp (h j)

private theorem term_relabel {n : ℕ} (s : Equiv.Perm (Fin n)) (r : Rows n) :
    rowTerm (relabel s r) = rowTerm r := by
  by_cases h : Latin r
  · have h' := (relabel_latin s r).mpr h
    rw [rowTerm, dite_eq_left h', rowTerm, dite_eq_left h]
    have he (j : Fin n) :
        Equiv.ofBijective (fun i => relabel s r i j) (h' j) =
          s * Equiv.ofBijective (fun i => r i j) (h j) := by
      ext i
      rfl
    simp_rw [he]
    simp only [relabel, Equiv.coe_fn_mk, Equiv.Perm.sign_mul, Units.val_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hs : (Equiv.Perm.sign s : ℤ) * (Equiv.Perm.sign s : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;> simp [hs]
    have hp : ((Equiv.Perm.sign s : ℤ) ^ n) * ((Equiv.Perm.sign s : ℤ) ^ n) = 1 := by
      rw [← mul_pow, hs, one_pow]
    linear_combination hp * (∏ i, (Equiv.Perm.sign (r i) : ℤ)) *
      (∏ j, (Equiv.Perm.sign (Equiv.ofBijective _ (h j)) : ℤ))
  · simp only [rowTerm, relabel_latin, h, dite_false]

private theorem sum_by_first_row {n : ℕ} (i : Fin n) :
    (∑ r : Rows n, rowTerm r) =
      (Nat.factorial n : ℤ) * ∑ r : Rows n, if r i = 1 then rowTerm r else 0 := by
  let base := ∑ r : Rows n, if r i = 1 then rowTerm r else 0
  have hFib (s : Equiv.Perm (Fin n)) :
      (∑ r : Rows n, if r i = s then rowTerm r else 0) = base := by
    let f (r : Rows n) := if r i = s then rowTerm r else 0
    calc
      ∑ r : Rows n, f r = ∑ r : Rows n, f (relabel s r) := (Equiv.sum_comp _ _).symm
      _ = base := by
        apply Finset.sum_congr rfl
        intro r _
        have he : relabel s r i = s ↔ r i = 1 := by
          change s * r i = s ↔ r i = 1
          rw [← mul_one s] at *
          exact mul_right_inj _
        simp only [f, he, term_relabel]
  calc
    (∑ r : Rows n, rowTerm r) = ∑ r : Rows n, ∑ s : Equiv.Perm (Fin n),
        if r i = s then rowTerm r else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      exact (Fintype.sum_ite_eq (r i) (fun _ => rowTerm r)).symm
    _ = ∑ s : Equiv.Perm (Fin n), ∑ r : Rows n, if r i = s then rowTerm r else 0 := Finset.sum_comm
    _ = _ := by simp [hFib, base, Fintype.card_perm]
theorem top_row_factorial_norm_at_ok : AlonTarsiLatinDag.Specs.TopRowFactorialNormalizationAdapterSpec := by
  intro m hm
  let i : Fin (2 * m) := ⟨0, Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)⟩
  have hSum : Specs.alonTarsiSum (2 * m) = (∑ r : Rows (2 * m), rowTerm r) := rfl
  rw [hSum]
  rw [sum_by_first_row i]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  change (if r i = 1 then rowTerm r else 0) =
    (if h : r i = 1 ∧ Latin r then
      (∏ k, (Equiv.Perm.sign (r k) : ℤ)) *
        (∏ j, (Equiv.Perm.sign (Equiv.ofBijective _ (h.2 j)) : ℤ))
     else 0)
  by_cases hrow : r i = 1
  · by_cases hLatin : Latin r
    · rw [ite_eq_left hrow, rowTerm, dite_eq_left hLatin, dite_eq_left (And.intro hrow hLatin)]
    · have h : ¬ (r i = 1 ∧ Latin r) := fun hh => hLatin hh.2
      rw [ite_eq_left hrow, rowTerm, dite_eq_right hLatin, dite_eq_right h]
  · have h : ¬ (r i = 1 ∧ Latin r) := fun hh => hrow hh.1
    rw [ite_eq_right hrow, dite_eq_right h]

end AlonTarsiLatinDag.TopRowFactorialNormalizationAdapter
