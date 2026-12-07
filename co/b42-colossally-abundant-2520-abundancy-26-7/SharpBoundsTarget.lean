/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b42-colossally-abundant-2520-abundancy-26-7/ (or sharded slices/co/b42-colossally-abundant-2520-abundancy-26-7/; exclude .lake/) -/

import Mathlib

namespace SharpBounds

/-- Exact Abundancy Index σ(2520) / 2520 = 26 / 7 ≥ C at the Seventh Colossally Abundant Number (`sigma(2520) / 2520 >= C  (7/2 = 3.50 -> sharp 26/7 = 3.7142857...)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 2520 ≤ ((((Finset.Icc 1 2520).filter (fun d => d ∣ 2520)).sum id : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
/- Divisor-set identity reused from the verified Stage 2 Robin window. -/

private theorem locked_divs (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun d => d ∣ n)) = n.divisors := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hk, hn⟩, hd⟩
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, hn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hd⟩

theorem target_bound : target_pred (26/7) := by
  have h : ((2520 : ℕ).divisors.sum id) = 9360 := by decide +kernel
  rw [target_pred, locked_divs, h]
  norm_num
end SharpBounds
#print axioms SharpBounds.target_bound
