import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.DelsarteN7D4SimplexCodeCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : DelsarteN7D4SimplexCodeCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/delsarte-n7-d4-simplex-code-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Maximum Size A(7, 4) of a Length-7 Minimum-Distance-4 Binary Code via Delsarte k = 1 Moment (|C| ≤ C = 8) (`delsarte-n7-d4-simplex-code-cap`):
    Exact maximum number of codewords C = 8 in any binary code of length 7 and minimum distance 4. -/
def DelsarteN7D4SimplexCodeCapBound (C : ℝ) : Prop :=
  ∀ Code : Finset (Fin 7 → Bool),
    (∀ u ∈ Code, ∀ v ∈ Code, u ≠ v →
      4 ≤ (Finset.univ.filter (fun i : Fin 7 => u i ≠ v i)).card) →
    (Code.card : ℝ) ≤ C

private def Hamming {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

private def character (b : Bool) : ℤ := if b then -1 else 1

private theorem pair_moment {n : ℕ} (u v : Fin n → Bool) :
    (n : ℤ) - 2 * (Hamming u v : ℤ) = ∑ i : Fin n, character (u i) * character (v i) := by
  have h (i : Fin n) : character (u i) * character (v i) =
      1 - 2 * (if u i ≠ v i then 1 else 0) := by
    cases u i <;> cases v i <;> decide
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Hamming]

private theorem square_moment {n : ℕ} (Code : Finset (Fin n → Bool)) :
    (∑ u ∈ Code, ∑ v ∈ Code, ((n : ℤ) - 2 * (Hamming u v : ℤ))) =
      ∑ i : Fin n, (∑ u ∈ Code, character (u i)) ^ 2 := by
  simp only [pair_moment]
  calc
    _ = ∑ u ∈ Code, ∑ i : Fin n, ∑ v ∈ Code, character (u i) * character (v i) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ u ∈ Code, ∑ v ∈ Code, character (u i) * character (v i) :=
      Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem lengthSevenBound (Code : Finset (Fin 7 → Bool))
    (h : ∀ u ∈ Code, ∀ v ∈ Code, u ≠ v → 4 ≤ Hamming u v) : Code.card ≤ 8 := by
  have hnonneg : 0 ≤ (∑ u ∈ Code, ∑ v ∈ Code, (7 - 2 * (Hamming u v : ℤ))) := by
    change 0 ≤ (∑ u ∈ Code, ∑ v ∈ Code, (((7 : ℕ) : ℤ) - 2 * (Hamming u v : ℤ)))
    rw [square_moment Code]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (u : Fin 7 → Bool) (hu : u ∈ Code) :
      (∑ v ∈ Code, (7 - 2 * (Hamming u v : ℤ))) ≤ 8 - (Code.card : ℤ) := by
    calc
      _ ≤ ∑ v ∈ Code, ((if v = u then 8 else 0 : ℤ) - 1) := by
        apply Finset.sum_le_sum
        intro v hv
        split
        · rename_i e
          subst v
          simp only [Hamming, ne_self_iff_false, Finset.filter_false, Finset.card_empty]
          norm_num
        · rename_i hn
          have hvd := h u hu v hv (Ne.symm hn)
          omega
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', hu, ite_true,
        Finset.sum_const, nsmul_eq_mul, mul_one]
  have htotal := hnonneg.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, nsmul_eq_mul] at htotal
  by_contra hn
  have hp : (0 : ℤ) < Code.card := by omega
  have := nonneg_of_mul_nonneg_right htotal hp
  omega

theorem target_bound : DelsarteN7D4SimplexCodeCapBound (8) := by
  intro Code h
  exact_mod_cast lengthSevenBound Code h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
