import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w11-odd-cycle-maxcut-parity-c15`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w11-odd-cycle-maxcut-parity-c15/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w11-odd-cycle-maxcut-parity-c15`, `S-2107`):
    Odd-Cycle Max-Cut Parity Obstruction Theorem on C_15 (Max Cut = 14/15).
    Proves that every binary ±1 cut on the 15-vertex odd cycle C_15 cuts at most 14 edges, certifying frustration gap 1/15 below bipartite completeness.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w11-odd-cycle-maxcut-parity-c15/`. -/
def target_conjecture : Prop :=
  ∀ s : ℕ → ℝ,
    s 15 = s 0 →
    (∀ j ∈ Finset.range 15, s j = 1 ∨ s j = -1) →
    (∑ j ∈ Finset.range 15, ((s (j + 1) - s j) ^ 2) / 4) ≤ (14 : ℝ)

theorem target_theorem : target_conjecture := by
  intro s hloop hsign
  have hpm (j : ℕ) (hj : j ≤ 15) : s j = 1 ∨ s j = -1 := by
    by_cases he : j = 15
    · subst j
      rw [hloop]
      exact hsign 0 (by decide)
    · exact hsign j (Finset.mem_range.mpr (by omega))
  obtain ⟨j, hj, he⟩ : ∃ j ∈ Finset.range 15, s (j + 1) = s j := by
    by_contra! h
    have alternating : ∀ k ≤ 15, s k = (-1 : ℝ)^k * s 0 := by
      intro k
      induction k with
      | zero => simp only [pow_zero, one_mul, implies_true]
      | succ k ih =>
        intro hk
        have hk0 : k ∈ Finset.range 15 := Finset.mem_range.mpr (by omega)
        have hflip : s (k + 1) = -(s k) := by
          have hne := h k hk0
          rcases hpm (k + 1) hk with ha | ha <;>
            rcases hpm k (by omega) with hb | hb <;>
            first | (exfalso; exact hne (ha.trans hb.symm)) | (norm_num [ha, hb])
        rw [hflip, ih (by omega), pow_succ]
        ring
    have hs := alternating 15 (by decide)
    rw [hloop] at hs
    norm_num at hs
    rcases hpm 0 (by decide) with he | he <;> linarith only [hs, he]
  let f (i : ℕ) := ((s (i + 1) - s i) ^ 2) / 4
  change (∑ i ∈ Finset.range 15, f i) ≤ (14 : ℝ)
  have hej : f j = 0 := by simp only [f, he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  have hpoint (i) (hi : i ∈ (Finset.range 15).erase j) : f i ≤ 1 := by
    have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    rcases hpm i (by omega) with ha | ha <;>
      rcases hpm (i + 1) (by omega) with hb | hb <;> norm_num [f, ha, hb]
  have hs := Finset.sum_le_sum hpoint
  have hc : ((Finset.range 15).erase j).card = 14 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_range]
  rw [Finset.sum_const, nsmul_eq_mul, hc, mul_one] at hs
  rw [← Finset.sum_erase_add _ f hj, hej, add_zero]
  exact hs

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
