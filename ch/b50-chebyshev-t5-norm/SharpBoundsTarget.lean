module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b50-chebyshev-t5-norm/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Chebyshev Monic Minimax Deviation of degree `5` on `[-1, 1]`:
    existence of lower-degree coefficients `c : Fin 5 → ℝ` such that
    `|x^5 + ∑_{k<{d} c_k x^k| ≤ C` for all `x ∈ [-1, 1]` (sharp `C = 2^(1-5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ c : Fin 5 → ℝ, ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
    |x ^ 5 + ∑ k : Fin 5, c k * x ^ k.1| ≤ C

theorem target_bound : target_pred (1 / 16) := by
  unfold target_pred
  let c : Fin 5 → ℝ := ![(0 : ℝ), (5 / 16 : ℝ), (0 : ℝ), (-5 / 4 : ℝ), (0 : ℝ)]
  refine ⟨c, ?_⟩
  intro x hx hy
  have h0 : (Polynomial.Chebyshev.T ℝ 0).eval x = 1 := by simp
  have h1 : (Polynomial.Chebyshev.T ℝ 1).eval x = x := by simp
  have h2 : (Polynomial.Chebyshev.T ℝ 2).eval x = 2*x^2-1 := by
    nth_rw 1 [Polynomial.Chebyshev.T_eq ℝ (2:ℤ)]
    norm_num [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      h1, h0] <;> ring
  have h3 : (Polynomial.Chebyshev.T ℝ 3).eval x = 4*x^3-3*x := by
    nth_rw 1 [Polynomial.Chebyshev.T_eq ℝ (3:ℤ)]
    norm_num [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      h2, h1] <;> ring
  have h4 : (Polynomial.Chebyshev.T ℝ 4).eval x = 8*x^4-8*x^2+1 := by
    nth_rw 1 [Polynomial.Chebyshev.T_eq ℝ (4:ℤ)]
    norm_num [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      h3, h2] <;> ring
  have h5 : (Polynomial.Chebyshev.T ℝ 5).eval x = 16*x^5-20*x^3+5*x := by
    nth_rw 1 [Polynomial.Chebyshev.T_eq ℝ (5:ℤ)]
    norm_num [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      h4, h3] <;> ring
  have he : x^5 + (∑ j : Fin 5, c j * x^j.val) = (Polynomial.Chebyshev.T ℝ 5).eval x / 16 := by
    rw [h5]
    norm_num [Fin.sum_univ_succ,c,Fin.val_succ] <;> ring
  have ht : |(Polynomial.Chebyshev.T ℝ 5).eval x| ≤ 1 := by
    rw [← Real.cos_arccos hx hy, Polynomial.Chebyshev.T_real_cos]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 16)).mpr (ht.trans (by norm_num))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
