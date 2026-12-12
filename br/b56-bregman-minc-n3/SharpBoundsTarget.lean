import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Brégman–Minc Permanent Upper Bound (`n = 3`):
    every `3×3` `{0, 1}`-matrix with row sums `r_i ≥ 1` has
    `perm(A) ≤ C · ∏ i, (r_i!)^(1/r_i)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℕ,
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (∀ i, 1 ≤ ∑ j : Fin 3, A i j) →
    ((∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, A i (σ i) : ℕ) : ℝ) ≤
      C * ∏ i : Fin 3, (Nat.factorial (∑ j : Fin 3, A i j) : ℝ) ^ ((1 : ℝ) / ((∑ j : Fin 3, A i j : ℕ) : ℝ))

end SharpBounds

namespace SharpBounds

private def permIndex : Fin 6 → Equiv.Perm (Fin 3) := ![Equiv.refl _,(Equiv.swap 0 1).trans (Equiv.swap 1 2),(Equiv.swap 1 2).trans (Equiv.swap 0 1),Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2]

private theorem permIndex_injective : Function.Injective permIndex := by
  change ∀ a b : Fin 6, permIndex a = permIndex b → a=b
  decide

private noncomputable def permListEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective permIndex
    ((Fintype.bijective_iff_injective_and_card permIndex).2
      ⟨permIndex_injective, by simp [Fintype.card_perm,Nat.factorial]⟩)

private theorem sum_perms {R : Type*} [AddCommMonoid R] (f : Equiv.Perm (Fin 3) → R) :
    (∑ p, f p) = ∑ i : Fin 6, f (permIndex i) :=
  (permListEquiv.sum_comp f).symm

private def digit (r : ℕ) (j : Fin 3) : ℕ := (r/2^j.val)%2

private def encodeRow (a : Fin 3 → ℕ) : ℕ := a 0+2*a 1+4*a 2

private theorem encode_bound (a : Fin 3 → ℕ) (hv : ∀ j, a j=0 ∨ a j=1) :
    encodeRow a < 8 := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  unfold encodeRow
  omega

private theorem digit_encode (a : Fin 3 → ℕ) (hv : ∀ j, a j=0 ∨ a j=1) (j : Fin 3) :
    digit (encodeRow a) j = a j := by
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  fin_cases j <;> rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> norm_num [digit,encodeRow,h0,h1,h2]

private def rowSize (r : ℕ) : ℕ := digit r 0+digit r 1+digit r 2
private def rowPower (r : ℕ) : ℕ := (rowSize r).factorial^(6/rowSize r)
private def permValue (r : Fin 3 → ℕ) : ℕ := (digit (r 0) ((permIndex 0) 0)*digit (r 1) ((permIndex 0) 1)*digit (r 2) ((permIndex 0) 2))+(digit (r 0) ((permIndex 1) 0)*digit (r 1) ((permIndex 1) 1)*digit (r 2) ((permIndex 1) 2))+(digit (r 0) ((permIndex 2) 0)*digit (r 1) ((permIndex 2) 1)*digit (r 2) ((permIndex 2) 2))+(digit (r 0) ((permIndex 3) 0)*digit (r 1) ((permIndex 3) 1)*digit (r 2) ((permIndex 3) 2))+(digit (r 0) ((permIndex 4) 0)*digit (r 1) ((permIndex 4) 1)*digit (r 2) ((permIndex 4) 2))+(digit (r 0) ((permIndex 5) 0)*digit (r 1) ((permIndex 5) 1)*digit (r 2) ((permIndex 5) 2))

private def goodRows (r : Fin 3 → ℕ) : Bool :=
  if (rowSize (r 0)=0 ∨ rowSize (r 1)=0 ∨ rowSize (r 2)=0) then true
  else permValue r ^ 6 ≤ rowPower (r 0)*rowPower (r 1)*rowPower (r 2)

private theorem scan : (List.range 8).all (fun r0 => (List.range 8).all (fun r1 => (List.range 8).all (fun r2 => goodRows ![r0,r1,r2]))) = true := by rfl

private theorem scan_at (r : Fin 3 → ℕ) (hr : ∀ i, r i < 8) : goodRows r = true := by
  have h := (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp scan (r 0) (List.mem_range.mpr (hr 0))) (r 1) (List.mem_range.mpr (hr 1))) (r 2) (List.mem_range.mpr (hr 2)))
  change goodRows ![r 0,r 1,r 2] = true at h
  have he : ![r 0,r 1,r 2] = r := by ext i; fin_cases i <;> rfl
  rwa [he] at h

private theorem bigPow (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 3) :
    (((r.factorial:ℝ)^((1:ℝ)/(r:ℝ)))^6) = ((r.factorial^(6/r):ℕ):ℝ) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
  interval_cases r <;> norm_num [Nat.factorial,Real.rpow_natCast]

theorem target_bound : target_pred (1) := by
  intro A hA hApos
  rw [one_mul]
  let r (i : Fin 3) := encodeRow (A i)
  have hr : ∀ i, r i < 8 := fun i => encode_bound (A i) (hA i)
  have hd (i j : Fin 3) : digit (r i) j = A i j := digit_encode (A i) (hA i) j
  have hsize (i : Fin 3) : rowSize (r i) = ∑ j : Fin 3, A i j := by
    simp [rowSize,Fin.sum_univ_three,hd,add_assoc]
  have hsize_max (i : Fin 3) : (∑ j : Fin 3, A i j) ≤ 3 := by
    have hh : ∀ j : Fin 3, A i j ≤ 1 := fun j => by rcases hA i j with h|h <;> omega
    exact (Finset.sum_le_sum (g := fun _ => 1) (fun j _ => hh j)).trans (by simp)
  have hnonzero (i : Fin 3) : rowSize (r i) ≠ 0 := by have := hApos i; rw [hsize]; omega
  have hcheck := scan_at r hr
  simp only [goodRows,hnonzero 0 ,hnonzero 1 ,hnonzero 2,or_false,if_false,
    decide_eq_true_eq] at hcheck
  have hperm : (∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, A i (σ i)) = permValue r := by
    rw [sum_perms]
    simp [Fin.sum_univ_six,Fin.prod_univ_three,permValue,hd,add_assoc,mul_assoc]
  have hpow : ((∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, A i (σ i) : ℕ) : ℝ)^6 ≤
      (∏ i : Fin 3, ((∑ j : Fin 3, A i j).factorial:ℝ)^((1:ℝ)/(∑ j : Fin 3, A i j : ℕ)))^6 := by
    rw [hperm, ← Finset.prod_pow]
    simp_rw [bigPow _ (hApos _) (hsize_max _)]
    simp_rw [← hsize]
    simp only [Fin.prod_univ_three,← Nat.cast_mul,← Nat.cast_pow]
    exact_mod_cast hcheck
  exact le_of_pow_le_pow_left₀ (by norm_num : (6:ℕ) ≠ 0) (by positivity) hpow

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
