import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b55-leibniz-pi4-tail/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Leibniz `π/4` Series Remainder Bound:
    for all `N : ℕ`, `|π / 4 - ∑_{k<N} (-1)^k / (2k + 1)| ≤ C / (2N + 1)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, |Real.pi / 4 - ∑ k : Fin N, ((-1 : ℝ) ^ k.1) / (2 * (k.1 : ℝ) + 1)| ≤ C / (2 * (N : ℝ) + 1)

theorem target_bound : target_pred (1) := by
  intro N
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (-1 : ℝ)^k / (2 * (k : ℝ)+1))]
  let a : ℕ → ℝ := fun n => 1 / (2 * (n : ℝ) + 1)
  let s : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, (-1 : ℝ)^i * a i
  have ha : Antitone a := antitone_iff_forall_lt.mpr fun i j hij => by
    dsimp [a]
    gcongr
  have hlim : Filter.Tendsto s Filter.atTop (nhds (Real.pi/4)) := by
    simpa only [s, a, mul_one_div] using Real.tendsto_sum_pi_div_four
  have hl (k : ℕ) : s (2*k) ≤ Real.pi/4 := ha.alternating_series_le_tendsto hlim k
  have hu (k : ℕ) : Real.pi/4 ≤ s (2*k+1) := ha.tendsto_le_alternating_series hlim k
  have hs (k : ℕ) : s (k+1) = s k + (-1 : ℝ)^k * a k := Finset.sum_range_succ ..
  change |Real.pi/4 - ∑ i ∈ Finset.range N, (-1 : ℝ)^i / (2 * (i : ℝ) + 1)| ≤ a N
  rw [← show s N = ∑ i ∈ Finset.range N, (-1 : ℝ)^i / (2 * (i : ℝ) + 1) by
    simp only [s, a, mul_one_div]]
  rw [abs_le]
  rcases Nat.mod_two_eq_zero_or_one N with he | ho
  · obtain ⟨k, rfl⟩ : ∃ k, N = 2*k := ⟨N/2, by omega⟩
    have h := hu k
    rw [hs, pow_mul, neg_one_sq, one_pow, one_mul] at h
    exact ⟨by linarith only [hl k, show 0 ≤ a (2*k) by dsimp [a]; positivity],
      by linarith only [h]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, N = 2*k+1 := ⟨N/2, by omega⟩
    have h := hl (k+1)
    rw [Nat.mul_succ, show 2*k+2 = (2*k+1)+1 by omega, hs, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul, neg_one_mul] at h
    have hn : 0 ≤ a (2*k+1) := by dsimp [a]; positivity
    exact ⟨by linarith only [h], by linarith only [hu k, hn]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
