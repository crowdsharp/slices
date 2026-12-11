module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cy/b132-cyclotomic-phi14-at-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Cyclotomic Polynomial Evaluation Φ_{14}(2) ≥ C (Exact 43) (Exact evaluation of the 14-th cyclotomic polynomial at x = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Polynomial.cyclotomic 14 ℤ).eval 2 : ℤ) : ℝ)

theorem target_bound : target_pred (43) := by
  unfold target_pred
  have h1 : (Polynomial.cyclotomic 1 ℤ).eval 2 = 1 := by
    have he := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < (1 : ℕ) by norm_num) ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Nat.divisors_ofNat] at he
    norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;> linarith only [he]
  have h2 : (Polynomial.cyclotomic 2 ℤ).eval 2 = 3 := by
    have he := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < (2 : ℕ) by norm_num) ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Nat.divisors_ofNat] at he
    norm_num [h1, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;> linarith only [he]
  have h7 : (Polynomial.cyclotomic 7 ℤ).eval 2 = 127 := by
    have he := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < (7 : ℕ) by norm_num) ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Nat.divisors_ofNat] at he
    norm_num [h1, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;> linarith only [he]
  have h14 : (Polynomial.cyclotomic 14 ℤ).eval 2 = 43 := by
    have he := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < (14 : ℕ) by norm_num) ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Nat.divisors_ofNat] at he
    norm_num [h1, h2, h7, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;> linarith only [he]
  norm_num [h14]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
