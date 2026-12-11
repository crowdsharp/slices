import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Johnson Graph J(n, 3) Edge Count Nonnegativity -/
noncomputable def lemma_w13_johnson_k3_edges_nonneg_spec : Prop :=
  ∀ n : ℕ, 4 ≤ n → 0 ≤ ((3 : ℝ) * ((n : ℝ) - 3) * ((Nat.choose n 3) : ℝ) / 2)

theorem target_lemma : lemma_w13_johnson_k3_edges_nonneg_spec := by
  intro n hn
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnat : 4 ≤ n.choose 3 := Nat.choose_le_choose 3 hn
  have hc : (4:ℝ) ≤ (n.choose 3:ℝ) := by exact_mod_cast hnat
  have hm : (3:ℝ)*4 ≤ 3*((n:ℝ)-3)*(n.choose 3:ℝ) :=
    mul_le_mul (by linarith) hc (by norm_num) (by linarith)
  have lower : (6:ℝ) ≤ 3*((n:ℝ)-3)*(n.choose 3:ℝ)/2 := by linarith
  linarith only [lower]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
