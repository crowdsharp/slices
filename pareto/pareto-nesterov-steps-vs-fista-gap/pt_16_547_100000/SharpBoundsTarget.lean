import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Accelerated Gradient Iteration Budget K vs. FISTA Normalized Objective Error 2 / (K + 2)² (`pareto-nesterov-steps-vs-fista-gap`):
    2D iteration count K vs. exact FISTA Lyapunov prefactor 1 / (2 t_K²). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ (K : ℕ) (t : Fin (K + 1) → ℝ),
    1 ≤ K ∧ (K : ℝ) ≤ x ∧
    t 0 = 1 ∧
    (∀ k : Fin K, t k.succ = (1 + Real.sqrt (1 + 4 * ((t k.castSucc) ^ 2))) / 2) ∧
    (1 / (2 * ((t (Fin.last K)) ^ 2))) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private noncomputable def seq : ℕ → ℝ
  | 0 => 1
  | k+1 => (1+Real.sqrt (1+4*(seq k)^2))/2
private theorem advance {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ seq k)
    (ht : (2*b-1)^2 ≤ 1+4*a^2) : b ≤ seq (k+1) := by
  have h : 2*b-1 ≤ Real.sqrt (1+4*(seq k)^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [ht,pow_le_pow_left₀ ha hl 2])
  rw [seq]
  linarith

theorem target_point : pareto_pred (16) (547/100000) := by
  have h0 : (1:ℝ) ≤ seq 0 := by rfl
  have h1 : (161803/100000:ℝ) ≤ seq 1 := advance (by norm_num) h0 (by norm_num)
  have h2 : (219352/100000:ℝ) ≤ seq 2 := advance (by norm_num) h1 (by norm_num)
  have h3 : (274978/100000:ℝ) ≤ seq 3 := advance (by norm_num) h2 (by norm_num)
  have h4 : (329486/100000:ℝ) ≤ seq 4 := advance (by norm_num) h3 (by norm_num)
  have h5 : (383258/100000:ℝ) ≤ seq 5 := advance (by norm_num) h4 (by norm_num)
  have h6 : (436505/100000:ℝ) ≤ seq 6 := advance (by norm_num) h5 (by norm_num)
  have h7 : (489359/100000:ℝ) ≤ seq 7 := advance (by norm_num) h6 (by norm_num)
  have h8 : (541906/100000:ℝ) ≤ seq 8 := advance (by norm_num) h7 (by norm_num)
  have h9 : (594207/100000:ℝ) ≤ seq 9 := advance (by norm_num) h8 (by norm_num)
  have h10 : (646306/100000:ℝ) ≤ seq 10 := advance (by norm_num) h9 (by norm_num)
  have h11 : (698237/100000:ℝ) ≤ seq 11 := advance (by norm_num) h10 (by norm_num)
  have h12 : (750024/100000:ℝ) ≤ seq 12 := advance (by norm_num) h11 (by norm_num)
  have h13 : (801688/100000:ℝ) ≤ seq 13 := advance (by norm_num) h12 (by norm_num)
  have h14 : (853245/100000:ℝ) ≤ seq 14 := advance (by norm_num) h13 (by norm_num)
  have h15 : (904708/100000:ℝ) ≤ seq 15 := advance (by norm_num) h14 (by norm_num)
  have h16 : (956088/100000:ℝ) ≤ seq 16 := advance (by norm_num) h15 (by norm_num)
  refine ⟨by norm_num,by norm_num,16,(fun i => seq i.val),by norm_num,by norm_num,rfl,(fun _ => rfl),?_⟩
  change 1/(2*(seq 16)^2) ≤ _
  have hp : 0 < seq 16 := by linarith only [h16]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 956088/100000) h16 2]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
