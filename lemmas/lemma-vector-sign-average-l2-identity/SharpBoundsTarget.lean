import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_vector_sign_average_l2_identity/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rademacher Sign-Averaging Exact Euclidean Second-Moment Identity (`lemma-vector-sign-average-l2-identity`): Averaging ‖∑ ε_i v_i‖₂² over all 2^n sign vectors ε ∈ {±1}^n cancels every cross term i ≠ k and yields ∑_i ‖v_i‖₂². -/
def lemma_vector_sign_average_l2_identity_spec : Prop :=
  ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
    (((1 : ℝ) / ((2 : ℝ) ^ n)) *
      ∑ ε : Fin n → Bool, ∑ j : Fin d, (∑ i : Fin n, (if ε i then v i j else -v i j)) ^ 2) =
    ∑ i : Fin n, ∑ j : Fin d, (v i j) ^ 2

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

theorem target_lemma : lemma_vector_sign_average_l2_identity_spec := by
  intro d n v
  rw [vectorSignMoment]
  have h : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
