import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Flat ±1 Polynomial Frontier: Length n vs. Normalized Sup-Norm ‖P‖_∞ / √n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 ≤ y ∧ ∃ (n : ℕ) (a : Fin n → ℤ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ (∀ k, a k = 1 ∨ a k = -1) ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k : Fin n, (a k : ℂ) * z ^ k.1‖ ≤ y * Real.sqrt (n : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private def packet (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1,1)
  | m+1 =>
    let p := packet z m
    (p.1+z^(2^m:ℕ)*p.2, p.1-z^(2^m:ℕ)*p.2)

private theorem packetEnergy (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖(packet z m).1‖^2 + ‖(packet z m).2‖^2 = (2:ℝ)^(m+1) := by
  induction m with
  | zero => norm_num [packet]
  | succ m ih =>
    change ‖(packet z m).1+z^(2^m:ℕ)*(packet z m).2‖^2 +
      ‖(packet z m).1-z^(2^m:ℕ)*(packet z m).2‖^2 = _
    rw [parallelogram_law_with_norm ℝ, norm_mul, norm_pow, hz, one_pow, one_mul, ih]
    rw [show (2:ℝ)^(m+1+1) = (2:ℝ)^(m+1)*2 from pow_succ _ _]
    ring

private def signs : Fin 64 → ℤ := ![1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1]

set_option maxRecDepth 5000 in
private theorem packetAtSix (z : ℂ) :
    (∑ k : Fin 64, (signs k : ℂ)*z^k.val) = (packet z 6).1 := by
  norm_num [Fin.sum_univ_succ, packet, signs]
  ring

theorem target_point : pareto_pred (64) (141421356237309504881/100000000000000000000) := by
  refine ⟨by norm_num,by norm_num,64,signs,by decide,by norm_num,?_ ,?_⟩
  · intro k
    fin_cases k <;> decide
  · intro z hz
    rw [packetAtSix]
    have he := packetEnergy z hz 6
    norm_num at he
    have hl : ‖(packet z 6).1‖^2 ≤ 128 := by linarith [sq_nonneg ‖(packet z 6).2‖]
    have hr : (128:ℝ) ≤ ((141421356237309504881/100000000000000000000) * Real.sqrt 64)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤64)]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hl.trans hr)

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
