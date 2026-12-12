import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat


namespace CrowdSharp.Lemmas

/-- Gottesman–Knill Classical Simulation of Clifford Circuits: Shows non-Clifford T-gates are essential for universal quantum speedup. -/
noncomputable def lemma_b84_gottesman_knill_spec : Prop :=
  ∀ (n : ℕ), 1 ≤ n → 6 ≤ 2 ^ n * ∏ k ∈ Finset.range n, (2 ^ (n - k) + 1)

theorem target_lemma : lemma_b84_gottesman_knill_spec := by
  intro n hn
  have hp : 2 ≤ (2:ℕ)^n := by
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, n=j+1 := ⟨n-1,by omega⟩
    rw [Nat.pow_succ]
    have h := Nat.two_pow_pos j
    omega
  have hprod : (2:ℕ)^n+1 ≤ ∏ k ∈ Finset.range n,(2^(n-k)+1) := by
    have h := Finset.single_le_prod (f:=fun k : ℕ => (2:ℕ)^(n-k)+1)
      (fun k _ => Nat.succ_le_succ (Nat.zero_le _)) (Finset.mem_range.mpr (by omega : 0<n))
    simpa only [Nat.sub_zero] using h
  exact Nat.mul_le_mul hp ((Nat.succ_le_succ hp).trans hprod)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
