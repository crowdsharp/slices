import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b38-sums-three-nonneg-cubes-count-200-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Count of Integers n ∈ [1, 200] Representable as a³ + b³ + c³ (a, b, c ≥ 0): ≥ C (`|{1 <= n <= 200 : exists a, b, c >= 0, a^3 + b^3 + c^3 = n}| >= C  (exact count = 47)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ∃ a ∈ Finset.Icc 0 6, ∃ b ∈ Finset.Icc 0 6, ∃ c ∈ Finset.Icc 0 6, a ^ 3 + b ^ 3 + c ^ 3 = n)).card : ℕ) : ℝ)

private theorem cubeWitness (a b c : ℕ)
    (h : 1 ≤ a ^ 3 + b ^ 3 + c ^ 3 ∧ a ^ 3 + b ^ 3 + c ^ 3 ≤ 200 ∧
      a ≤ 6 ∧ b ≤ 6 ∧ c ≤ 6) :
    a ^ 3 + b ^ 3 + c ^ 3 ∈ (Finset.Icc 1 200).filter (fun n =>
      ∃ x ∈ Finset.Icc 0 6, ∃ y ∈ Finset.Icc 0 6, ∃ z ∈ Finset.Icc 0 6,
        x ^ 3 + y ^ 3 + z ^ 3 = n) := by
  obtain ⟨h₁, h₂, ha, hb, hc⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁, h₂⟩,
    a, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ha⟩,
    b, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hb⟩,
    c, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hc⟩, rfl⟩

theorem target_bound : target_pred (47) := by
  unfold target_pred
  change ((47 : ℕ) : ℝ) ≤ _
  apply Nat.cast_le.mpr
  let S : Finset ℕ := {1, 2, 3, 8, 9, 10, 16, 17, 24, 27, 28, 29, 35, 36, 43, 54, 55, 62, 64, 65, 66, 72, 73, 80, 81, 91, 92, 99, 118, 125, 126, 127, 128, 129, 133, 134, 136, 141, 152, 153, 155, 160, 179, 189, 190, 192, 197}
  have hCard : S.card = 47 := by decide +kernel
  rw [← hCard]
  apply Finset.card_le_card
  intro n hn
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cubeWitness 0 0 1 (by decide)
  · exact cubeWitness 0 1 1 (by decide)
  · exact cubeWitness 1 1 1 (by decide)
  · exact cubeWitness 0 0 2 (by decide)
  · exact cubeWitness 0 1 2 (by decide)
  · exact cubeWitness 1 1 2 (by decide)
  · exact cubeWitness 0 2 2 (by decide)
  · exact cubeWitness 1 2 2 (by decide)
  · exact cubeWitness 2 2 2 (by decide)
  · exact cubeWitness 0 0 3 (by decide)
  · exact cubeWitness 0 1 3 (by decide)
  · exact cubeWitness 1 1 3 (by decide)
  · exact cubeWitness 0 2 3 (by decide)
  · exact cubeWitness 1 2 3 (by decide)
  · exact cubeWitness 2 2 3 (by decide)
  · exact cubeWitness 0 3 3 (by decide)
  · exact cubeWitness 1 3 3 (by decide)
  · exact cubeWitness 2 3 3 (by decide)
  · exact cubeWitness 0 0 4 (by decide)
  · exact cubeWitness 0 1 4 (by decide)
  · exact cubeWitness 1 1 4 (by decide)
  · exact cubeWitness 0 2 4 (by decide)
  · exact cubeWitness 1 2 4 (by decide)
  · exact cubeWitness 2 2 4 (by decide)
  · exact cubeWitness 3 3 3 (by decide)
  · exact cubeWitness 0 3 4 (by decide)
  · exact cubeWitness 1 3 4 (by decide)
  · exact cubeWitness 2 3 4 (by decide)
  · exact cubeWitness 3 3 4 (by decide)
  · exact cubeWitness 0 0 5 (by decide)
  · exact cubeWitness 0 1 5 (by decide)
  · exact cubeWitness 1 1 5 (by decide)
  · exact cubeWitness 0 4 4 (by decide)
  · exact cubeWitness 1 4 4 (by decide)
  · exact cubeWitness 0 2 5 (by decide)
  · exact cubeWitness 1 2 5 (by decide)
  · exact cubeWitness 2 4 4 (by decide)
  · exact cubeWitness 2 2 5 (by decide)
  · exact cubeWitness 0 3 5 (by decide)
  · exact cubeWitness 1 3 5 (by decide)
  · exact cubeWitness 3 4 4 (by decide)
  · exact cubeWitness 2 3 5 (by decide)
  · exact cubeWitness 3 3 5 (by decide)
  · exact cubeWitness 0 4 5 (by decide)
  · exact cubeWitness 1 4 5 (by decide)
  · exact cubeWitness 4 4 4 (by decide)
  · exact cubeWitness 2 4 5 (by decide)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
