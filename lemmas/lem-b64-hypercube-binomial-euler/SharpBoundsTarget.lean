import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hypercube Face Euler Identity: ∑ (-1)^k C(d, k) 2^{d-k} = 1 -/
noncomputable def lem_b64_hypercube_binomial_euler_spec : Prop :=
  ∀ d : ℕ, (∑ k ∈ Finset.range (d + 1), ((-1 : ℝ) ^ k) * (Nat.choose d k : ℝ) * ((2 : ℝ) ^ (d - k))) = 1

theorem target_lemma : lem_b64_hypercube_binomial_euler_spec := by
  intro d
  have e := add_pow (-1:ℝ) 2 d
  rw [show (-1:ℝ)+2=1 by norm_num,one_pow] at e
  refine Eq.trans ?_ e.symm
  apply Finset.sum_congr rfl
  intro k _
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
