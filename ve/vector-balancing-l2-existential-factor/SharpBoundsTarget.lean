import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.VectorBalancingL2ExistentialFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : VectorBalancingL2ExistentialFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ve/vector-balancing-l2-existential-factor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Euclidean Sign-Balancing L² Norm Factor (∃ ε ∈ {±1}^n, ‖∑ ε_i v_i‖₂² ≤ C · n) (`vector-balancing-l2-existential-factor`):
    Exact sharp constant C = 1 such that any n vectors of Euclidean norm <= 1 admit +-1 signs with squared sum norm <= C * n. -/
def VectorBalancingL2ExistentialFactorBound (C : ℝ) : Prop :=
  ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
    1 ≤ n →
    (∀ i : Fin n, (∑ j : Fin d, (v i j) ^ 2) ≤ 1) →
    ∃ ε : Fin n → Bool,
      (∑ j : Fin d, (∑ i : Fin n, (if ε i then v i j else -v i j)) ^ 2) ≤ C * (n : ℝ)

private theorem scalarSignMoment (n : ℕ) (v : Fin n → ℝ) :
    (∑ S : Fin n → Bool, (∑ i : Fin n, if S i then v i else -v i) ^ 2) =
      (2 : ℝ) ^ n * ∑ i : Fin n, v i ^ 2 := by
  classical
  let sv (S : Fin n → Bool) (i : Fin n) := if S i then v i else -v i
  have hcount : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hcross (i k : Fin n) :
      (∑ S : Fin n → Bool, sv S i * sv S k) = if k = i then (2 : ℝ) ^ n * v i ^ 2 else 0 := by
    by_cases hik : k = i
    · subst k
      rw [ite_eq_left rfl]
      calc
        _ = ∑ _S : Fin n → Bool, v i ^ 2 := by
          apply Finset.sum_congr rfl
          intro S _
          cases h : S i <;> simp [sv, h, pow_two]
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount]
    rw [ite_eq_right hik]
    let flip (S : Fin n → Bool) (j : Fin n) := if j = i then ! S j else S j
    have hinv : Function.Involutive flip := by
      intro S
      funext j
      by_cases h : j = i <;> simp [flip, h]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨flip, flip, hinv, hinv⟩
    have hp := Equiv.sum_comp e (fun S => sv S i * sv S k)
    change (∑ S : Fin n → Bool, sv (flip S) i * sv (flip S) k) = ∑ S : Fin n → Bool, sv S i * sv S k at hp
    have hneg (S : Fin n → Bool) : sv (flip S) i * sv (flip S) k = -(sv S i * sv S k) := by
      simp only [sv, flip, ite_eq_right hik]
      cases S i <;> cases S k <;> simp
    simp only [hneg, Finset.sum_neg_distrib] at hp
    linarith only [hp]
  change (∑ S : Fin n → Bool, (∑ i : Fin n, sv S i) ^ 2) = _
  calc
    _ = ∑ S : Fin n → Bool, ∑ i : Fin n, ∑ k : Fin n, sv S i * sv S k := by
      apply Finset.sum_congr rfl
      intro S _
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ S : Fin n → Bool, sv S i * sv S k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ k : Fin n, (if k = i then (2 : ℝ) ^ n * v i ^ 2 else 0) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => hcross i k))
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]

private theorem vectorSignMoment (d n : ℕ) (v : Fin n → Fin d → ℝ) :
    (∑ S : Fin n → Bool, ∑ j : Fin d, (∑ i : Fin n, if S i then v i j else -v i j) ^ 2) =
      (2 : ℝ) ^ n * ∑ i : Fin n, ∑ j : Fin d, v i j ^ 2 := by
  classical
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin d, (2 : ℝ) ^ n * ∑ i : Fin n, v i j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => scalarSignMoment n (fun i => v i j))
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

theorem target_bound : VectorBalancingL2ExistentialFactorBound (1) := by
  classical
  intro d n v _ hv
  let W (S : Fin n → Bool) := ∑ j : Fin d, (∑ i : Fin n, if S i then v i j else -v i j) ^ 2
  obtain ⟨S, _, hS⟩ := Finset.exists_min_image Finset.univ W Finset.univ_nonempty
  have hcount : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hsum : (2 : ℝ) ^ n * W S ≤ ∑ T : Fin n → Bool, W T := calc
    _ = ∑ _T : Fin n → Bool, W S := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount]
    _ ≤ _ := Finset.sum_le_sum hS
  have hmoment := vectorSignMoment d n v
  change (∑ T : Fin n → Bool, W T) = _ at hmoment
  rw [hmoment] at hsum
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hW := (mul_le_mul_iff_of_pos_left hp).mp hsum
  have he : (∑ i : Fin n, ∑ j : Fin d, v i j ^ 2) ≤ n := calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hv i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ⟨S, by simpa only [one_mul] using hW.trans he⟩

end SharpBounds

#print axioms SharpBounds.target_bound
