import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Uniform-Grid Lipschitz Approximate Fixed-Point Constant (min_k |f(k/N) − k/N| ≤ C · (L+1)/N) (`discrete-brouwer-grid-fixed-point-const`):
    Exact sharp constant C = 1/2 for discrete uniform-grid approximate Brouwer fixed points of L-Lipschitz maps. -/
def DiscreteBrouwerGridFixedPointConstBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) (L : ℝ) (f : ℝ → ℝ),
    1 ≤ N → 0 ≤ L →
    0 ≤ f 0 → f 1 ≤ 1 →
    (∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) →
    ∃ k ∈ Finset.Icc 0 N,
      |f ((k : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ)| ≤ C * (L + 1) / (N : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : DiscreteBrouwerGridFixedPointConstBound (1/2) := by
  intro N L f hN hL ha hb hLip
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let x (i : ℕ) : ℝ := (i:ℝ)/N
  let g (i : ℕ) : ℝ := f (x i)-x i
  have g0 : 0≤g 0 := by simpa [g,x] using ha
  have gN : g N≤0 := by simpa [g,x,div_self hp.ne'] using hb
  have ex : ∃ i : ℕ, i≤N ∧ g i≤0 := ⟨N,le_rfl,gN⟩
  obtain ⟨hk,hr⟩ := Nat.find_spec ex
  let B : ℝ := (1/2)*(L+1)/N
  have hB : 0≤B := div_nonneg (mul_nonneg (by norm_num) (by linarith)) hp.le
  change ∃ i ∈ Finset.Icc 0 N, |g i| ≤ B
  cases e : Nat.find ex with
  | zero =>
    rw [e] at hr
    exact ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩,by simpa [le_antisymm hr g0] using hB⟩
  | succ j =>
    rw [e] at hk hr
    have hj : j≤N := by omega
    have hlt : j<Nat.find ex := by omega
    have left : 0≤g j := le_of_lt (lt_of_not_ge (fun h => Nat.find_min ex hlt ⟨hj,h⟩))
    have step : x (j+1) - x j = 1/(N:ℝ) := by simp [x,add_div,Nat.cast_add]
    have ab : |x j-x (j+1)| = 1/(N:ℝ) := by
      rw [abs_sub_comm, step,abs_of_nonneg (div_nonneg zero_le_one hp.le)]
    have hf := (le_abs_self _).trans (hLip (x j) (x (j+1)))
    rw [ab] at hf
    have span : g j - g (j+1) ≤ 2*B := calc
      _ = (f (x j)-f (x (j+1)))+(x (j+1)-x j) := by dsimp [g]; ring
      _ ≤ L*(1/N)+1/N := by rw [step]; exact add_le_add hf le_rfl
      _ = 2*B := by dsimp [B]; ring
    by_cases small : g j ≤ B
    · exact ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le _,hj⟩,by simpa [abs_of_nonneg left] using small⟩
    · refine ⟨j+1,Finset.mem_Icc.mpr ⟨Nat.zero_le _,hk⟩,?_⟩
      rw [abs_of_nonpos hr]
      linarith
end SharpBounds

#print axioms SharpBounds.target_bound
