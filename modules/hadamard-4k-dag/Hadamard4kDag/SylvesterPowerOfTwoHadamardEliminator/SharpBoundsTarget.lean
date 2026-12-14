import Hadamard4kDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace Hadamard4kDag.SylvesterPowerOfTwoHadamardEliminator

private def seed : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = 1 ∧ j = 1 then -1 else 1

private theorem seed_ok : Specs.isHadamard seed := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private lemma tensor_sum {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin 2 × Fin n) :
    (∑ k : Fin 2 × Fin n,
        seed i.1 k.1 * H i.2 k.2 * (seed j.1 k.1 * H j.2 k.2)) =
      (∑ s : Fin 2, seed i.1 s * seed j.1 s) * (∑ t : Fin n, H i.2 t * H j.2 t) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

private theorem sylvester_doubling_hadamard_ok : Hadamard4kDag.Specs.SylvesterDoublingAndKroneckerHadamardAdapterSpec := by

  refine ⟨⟨seed, seed_ok⟩, ?_⟩
  intro n _hn
  rintro ⟨H,hH⟩
  let e : Fin (2*n) ≃ Fin 2 × Fin n := finProdFinEquiv.symm
  let T : Matrix (Fin (2*n)) (Fin (2*n)) ℤ := fun i j =>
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
theorem pow2_sylvester_hadamard_ok : Hadamard4kDag.Specs.SylvesterPowerOfTwoHadamardEliminatorSpec := by

  intro e
  let P (n : ℕ) := ∃ A : Matrix (Fin n) (Fin n) ℤ, Specs.isHadamard A
  have hTwo : P 2 := sylvester_doubling_hadamard_ok.1
  have hDouble (n : ℕ) (hn : 1 ≤ n) : P n → P (2*n) :=
    sylvester_doubling_hadamard_ok.2 n hn
  change P (4 * 2^e)
  induction e with
  | zero => exact hDouble 2 (by decide) hTwo
  | succ e ih =>
    have hd : 2 * (4 * 2^e) = 4 * 2^(e+1) := by
      rw [pow_succ]
      omega
    rw [← hd]
    exact hDouble (4*2^e) (by have := Nat.pow_pos (n := e) (by decide : 0 < 2); omega) ih


end Hadamard4kDag.SylvesterPowerOfTwoHadamardEliminator
