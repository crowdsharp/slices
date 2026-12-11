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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cy/b132-cyclotomic-phi16-at-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Cyclotomic Polynomial Evaluation Φ_{16}(2) ≥ C (Exact 257) (Exact evaluation of the 16-th cyclotomic polynomial at x = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Polynomial.cyclotomic 16 ℤ).eval 2 : ℤ) : ℝ)

theorem target_bound : target_pred (257) := by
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
  have h4 : (Polynomial.cyclotomic 4 ℤ).eval 2 = 5 := by
    have he := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < (4 : ℕ) by norm_num) ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Nat.divisors_ofNat] at he
    norm_num [h1, h2, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;> linarith only [he]
  have h8 : (Polynomial.cyclotomic 8 ℤ).eval 2 = 17 := by
    have he := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < (8 : ℕ) by norm_num) ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Nat.divisors_ofNat] at he
    norm_num [h1, h2, h4, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;> linarith only [he]
  have h16 : (Polynomial.cyclotomic 16 ℤ).eval 2 = 257 := by
    have he := congrArg (Polynomial.eval (2 : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < (16 : ℕ) by norm_num) ℤ)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Nat.divisors_ofNat] at he
    norm_num [h1, h2, h4, h8, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;> linarith only [he]
  norm_num [h16]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
