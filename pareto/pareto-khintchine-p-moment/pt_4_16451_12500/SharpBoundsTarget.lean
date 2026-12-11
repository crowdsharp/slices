import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Khintchine Moment Order p vs. Normalized Constant B_p -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 < x ∧ 1 ≤ y ∧ ∀ (n : ℕ) (a : Fin n → ℝ), ((∑ e : Fin n → Bool, |∑ i : Fin n, (if e i then a i else -a i)| ^ x) / ((2 : ℝ) ^ n)) ^ (1 / x) ≤ y * Real.sqrt (∑ i : Fin n, (a i) ^ 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private noncomputable def signedSum {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) : ℝ :=
  ∑ i, if e i then a i else -a i

private theorem sum_signs {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ e, f e) = ∑ e : Fin n → Bool, (f (Fin.cons true e) + f (Fin.cons false e)) := by
  calc
    _ = ∑ p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
        (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type_right]; simp only [Fintype.sum_bool]

private theorem signed_cons {n : ℕ} (a : Fin (n+1) → ℝ) (b : Bool) (e : Fin n → Bool) :
    signedSum a (Fin.cons b e) =
      (if b then a 0 else -a 0) + signedSum (fun i => a i.succ) e := by
  simp only [signedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem sum_const_signs (n : ℕ) (c : ℝ) :
    (∑ _e : Fin n → Bool, c) = 2 ^ n * c := by
  simp [Fintype.card_fun]

private theorem momentTwo (n : ℕ) (a : Fin n → ℝ) :
    (∑ e : Fin n → Bool, signedSum a e ^ 2) = 2 ^ n * ∑ i, a i ^ 2 := by
  induction n with
  | zero => simp [signedSum]
  | succ n ih =>
    let b : Fin n → ℝ := fun i => a i.succ
    change (∑ e : Fin (n+1) → Bool, signedSum a e ^ 2) = _
    rw [sum_signs]
    calc
      _ = ∑ e : Fin n → Bool, (2 * signedSum b e ^ 2 + 2 * a 0 ^ 2) := by
        apply Finset.sum_congr rfl
        intro e _
        simp [signed_cons, b]
        ring
      _ = 2 * (2 ^ n * ∑ i, b i ^ 2) + 2 ^ n * (2 * a 0 ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_const_signs]
      _ = _ := by rw [pow_succ, Fin.sum_univ_succ]; dsimp [b]; ring

private theorem momentFour (n : ℕ) (a : Fin n → ℝ) :
    (∑ e : Fin n → Bool, signedSum a e ^ 4) ≤ (2 : ℝ)^n * (3 * (∑ i, a i ^ 2)^2) := by
  induction n with
  | zero => simp [signedSum]
  | succ n ih =>
    let b : Fin n → ℝ := fun i => a i.succ
    change (∑ e : Fin (n+1) → Bool, signedSum a e ^ 4) ≤ _
    rw [sum_signs]
    calc
      _ = ∑ e : Fin n → Bool, (2 * signedSum b e ^ 4 +
          12 * a 0 ^ 2 * signedSum b e ^ 2 + 2 * a 0 ^ 4) := by
        apply Finset.sum_congr rfl
        intro e _
        simp [signed_cons, b]
        ring
      _ = 2 * (∑ e : Fin n → Bool, signedSum b e ^ 4) +
          12 * a 0 ^ 2 * (2 ^ n * ∑ i, b i ^ 2) + 2 ^ n * (2 * a 0 ^ 4) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, momentTwo, sum_const_signs]
        ring
      _ ≤ 2 * ((2 : ℝ)^n * (3 * (∑ i, b i ^ 2)^2)) +
          12 * a 0 ^ 2 * (2 ^ n * ∑ i, b i ^ 2) + 2 ^ n * (2 * a 0 ^ 4) := by
        gcongr
        exact ih b
      _ ≤ _ := by
        rw [pow_succ, Fin.sum_univ_succ]
        have h : 0 ≤ (2 : ℝ)^n * a 0 ^ 4 := by positivity
        change _ ≤ (2 : ℝ)^n * 2 * (3 * (a 0 ^ 2 + ∑ i, b i ^ 2)^2)
        nlinarith only [h]

theorem target_point : pareto_pred 4 (16451/12500 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n a
  change ((∑ e, |signedSum a e| ^ (4 : ℝ)) / (2 : ℝ)^n) ^ (1 / (4 : ℝ)) ≤
    (16451/12500 : ℝ) * Real.sqrt (∑ i, a i ^ 2)
  have habs (e : Fin n → Bool) : |signedSum a e| ^ (4 : ℝ) = signedSum a e ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow]
    exact abs_of_nonneg (by positivity)
  simp_rw [habs]
  let S : ℝ := ∑ i, a i ^ 2
  let K : ℝ := 16451/12500
  let A : ℝ := (∑ e, signedSum a e ^ 4) / (2 : ℝ)^n
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hK : 0 ≤ K := by norm_num [K]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm : A ≤ 3 * S ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).2
    simpa [mul_comm] using momentFour n a
  have hscale : (Real.sqrt S)^4 = S^2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hS]
  have hconst : 3 ≤ K ^ 4 := by norm_num [K]
  have h4 : A ≤ (K * Real.sqrt S)^4 := by
    rw [mul_pow, hscale]
    exact hm.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg S))
  have hroot := Real.rpow_le_rpow hA h4 (by norm_num : 0 ≤ (1/4 : ℝ))
  rw [← Real.rpow_natCast_mul (mul_nonneg hK (Real.sqrt_nonneg S)),
    show ((4 : ℕ) : ℝ) * (1/4 : ℝ) = 1 by norm_num, Real.rpow_one] at hroot
  exact hroot

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
