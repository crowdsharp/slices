import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_rademacher_parseval_second_moment/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rademacher Parseval Second-Moment Identity (∑_{ε ∈ {±1}ⁿ} (∑_{i=1}^n ε_i a_i)² = 2ⁿ ∑_{i=1}^n a_i²) (`lemma-rademacher-parseval-second-moment`): Proves exact orthogonality of the Rademacher characters on {±1}ⁿ: averaging (∑ ε_i a_i)² over all 2ⁿ sign vectors equals ∑ a_i². -/
def lemma_rademacher_parseval_second_moment_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (Finset.univ.sum (fun ε : Fin n → Bool =>
      (∑ i : Fin n, (if ε i then a i else -(a i))) ^ 2)) =
      (2 ^ n : ℝ) * (∑ i : Fin n, (a i) ^ 2)

private theorem sign_cube_second_moment (n : ℕ) (a : Fin n → ℝ) :
    (∑ ε : Fin n → Bool, (∑ i : Fin n, (if ε i then a i else -(a i))) ^ 2) =
      (2 ^ n : ℝ) * (∑ i : Fin n, (a i) ^ 2) := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun ε => (ε 0, fun i => ε i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun ε => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact Fin.cons_zero _ _
          · exact Fin.cons_succ _ _ _
        right_inv := fun p => by
          apply Prod.ext
          · simp only [Fin.cons_zero]
          · funext i
            simp only [Fin.cons_succ] }
    let b (ε : Fin n → Bool) := ∑ i, if ε i then a i.succ else -(a i.succ)
    calc
      _ = ∑ p : Bool × (Fin n → Bool), ((if p.1 then a 0 else -(a 0)) + b p.2) ^ 2 := by
        apply Fintype.sum_equiv e
        intro ε
        rw [Fin.sum_univ_succ]
        rfl
      _ = ∑ ε : Fin n → Bool, ((a 0 + b ε)^2 + (-a 0 + b ε)^2) := by
        rw [Fintype.sum_prod_type_right]
        simp only [Fintype.sum_bool, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]
      _ = ∑ ε : Fin n → Bool, (2 * (a 0)^2 + 2 * (b ε)^2) := by
        apply Finset.sum_congr rfl
        intro ε _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
        have hsum : (∑ ε : Fin n → Bool, (b ε)^2) = (2 ^ n : ℝ) * (∑ i : Fin n, (a i.succ)^2) :=
          ih (fun i => a i.succ)
        rw [hsum]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Fin.sum_univ_succ, pow_succ]
        ring

theorem target_lemma : lemma_rademacher_parseval_second_moment_spec := by
  exact sign_cube_second_moment

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
