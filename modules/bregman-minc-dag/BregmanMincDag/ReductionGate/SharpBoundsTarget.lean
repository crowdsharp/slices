import BregmanMincDag.Specs
import Mathlib.Tactic.NormNum

namespace BregmanMincDag.ReductionGate
open BregmanMincDag.Specs
open scoped Classical

theorem reduction_gate_ok : ReductionGateSpec := by
  intro support kraft average n A hn hA hrows
  let rowFactor (i : Fin n) : ℝ :=
    (Nat.factorial (∑ j : Fin n, A i j) : ℝ) ^ ((1 : ℝ) / ((∑ j : Fin n, A i j : ℕ) : ℝ))
  let P : ℝ := ∏ i : Fin n, rowFactor i
  let W (σ π : Equiv.Perm (Fin n)) : ℝ :=
    ∏ i : Fin n, (1 : ℝ) / (availDeg A σ π i : ℝ)
  have hP : 0 < P := Finset.prod_pos (fun i _ =>
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
  let S := validPerms n A
  have hsum : (S.card : ℝ) * P⁻¹ ≤ 1 := calc
    _ = ∑ σ ∈ S, P⁻¹ := by simp
    _ ≤ ∑ σ ∈ S, (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), W σ π := by
      apply Finset.sum_le_sum
      intro σ hσ
      simpa only [P, rowFactor, W, Finset.prod_inv_distrib] using average n A hn hA hrows σ hσ
    _ = (Nat.factorial n : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑ σ ∈ S, W σ π := by
      rw [← Finset.mul_sum, Finset.sum_comm (s := S)]
    _ ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun π _ => kraft n A π hA))
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    _ = 1 := by
      simp [Fintype.card_perm, Nat.factorial_ne_zero]
  rw [← div_eq_mul_inv] at hsum
  have hbound := (div_le_iff₀ hP).mp hsum
  rw [(support n A hA).1]
  simpa only [one_mul] using hbound

#print axioms reduction_gate_ok
end BregmanMincDag.ReductionGate
