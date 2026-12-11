import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-trace-det-dim`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: PSD Trace–Determinant Exponent: Dimension n vs. (det A)^{1/n} / (tr A / n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 ≤ y ∧ ∃ (n : ℕ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → (∏ i : Fin n, lam i) ≤ (y * ((∑ i : Fin n, lam i) / (n : ℝ))) ^ n

theorem target_point : pareto_pred (64) (1) := by
  refine ⟨by norm_num,le_rfl,64,by decide,by norm_num,?_⟩
  intro lam hlam
  let s : Finset (Fin 64) := Finset.univ
  have hs : (∑ _ ∈ s, (1:ℝ)) = 64 := by
    simp only [s,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat]
  have h :=
    Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) lam (fun _ _ => zero_le_one)
      (by rw [hs]; norm_num) (fun i _ => hlam i)
  simp only [Real.rpow_one,one_mul,hs,s] at h
  have hp : 0 ≤ ∏ i : Fin 64, lam i := Finset.prod_nonneg fun i _ => hlam i
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h 64
  rw [← Real.rpow_mul_natCast hp,show (64:ℝ)⁻¹*(↑(64:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at hpow
  simpa only [one_mul,Nat.cast_ofNat] using hpow

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
