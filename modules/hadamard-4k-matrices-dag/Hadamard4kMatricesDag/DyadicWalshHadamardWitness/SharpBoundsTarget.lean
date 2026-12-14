import Hadamard4kMatricesDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace Hadamard4kMatricesDag.DyadicWalshHadamardWitness

private def IsHadamard {n : ℕ} (H : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  ∀ i j, (∑ k : Fin n, H i k * H j k) = if i = j then (n : ℤ) else 0

private theorem at_locked_order (k : ℕ) :
    Specs.HasHadamard4k k ↔ ∃ H : Fin (4*k) → Fin (4*k) → ℤ, IsHadamard H := by
  simp only [Specs.HasHadamard4k, IsHadamard, Nat.cast_mul, Nat.cast_ofNat]

private def seed (i j : Fin 2) : ℤ :=
  if i = 1 ∧ j = 1 then -1 else 1

private theorem seed_ok : IsHadamard seed := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem tensor_sum {n : ℕ} (H : Fin n → Fin n → ℤ)
    (i j : Fin 2 × Fin n) :
    (∑ k : Fin 2 × Fin n,
        seed i.1 k.1 * H i.2 k.2 * (seed j.1 k.1 * H j.2 k.2)) =
      (∑ s : Fin 2, seed i.1 s * seed j.1 s) * (∑ t : Fin n, H i.2 t * H j.2 t) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem double {n : ℕ} (h : ∃ H : Fin n → Fin n → ℤ, IsHadamard H) :
    ∃ H : Fin (2*n) → Fin (2*n) → ℤ, IsHadamard H := by
  obtain ⟨H,hH⟩ := h
  let e : Fin (2*n) ≃ Fin 2 × Fin n := finProdFinEquiv.symm
  let T : Fin (2*n) → Fin (2*n) → ℤ := fun i j =>
    seed (e i).1 (e j).1 * H (e i).2 (e j).2
  refine ⟨T, ?_, ?_⟩
  · intro i j
    rcases seed_ok.1 (e i).1 (e j).1 with h | h <;>
      rcases hH.1 (e i).2 (e j).2 with h' | h' <;> simp [T,h,h']
  · intro i j
    have hSum :
        (∑ k : Fin (2*n), T i k * T j k) =
        ∑ k : Fin 2 × Fin n, seed (e i).1 k.1 * H (e i).2 k.2 *
          (seed (e j).1 k.1 * H (e j).2 k.2) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hSum, tensor_sum, seed_ok.2, hH.2]
    by_cases h : i = j
    · subst j
      simp
    · by_cases h₁ : (e i).1 = (e j).1
      · have h₂ : (e i).2 ≠ (e j).2 := fun he => h (e.injective (Prod.ext h₁ he))
        simp [h, h₂]
      · simp [h, h₁]

theorem dyadic_walsh_hadamard_ok : Specs.DyadicWalshHadamardWitnessSpec := by
  intro m
  rw [at_locked_order]
  let P (n : ℕ) := ∃ H : Fin n → Fin n → ℤ, IsHadamard H
  change P (4*2^m)
  induction m with
  | zero => exact double ⟨seed, seed_ok⟩
  | succ m ih =>
    have hd : 4 * 2^(m+1) = 2 * (4 * 2^m) := by rw [pow_succ]; omega
    rw [hd]
    exact double ih

end Hadamard4kMatricesDag.DyadicWalshHadamardWitness
