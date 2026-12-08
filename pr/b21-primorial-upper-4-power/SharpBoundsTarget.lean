import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every integer `n ≥ 1`, the primorial satisfies
    `∏_{p ≤ n, p prime} p ≤ C^n` (Erdős's elementary 1932 bound: `C = 4`). -/
def B21PrimorialUpper4PowerBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) ≤ C ^ n

theorem target_bound : B21PrimorialUpper4PowerBound (4/1) := by
  intro n _
  have he : (Finset.Icc 1 n).filter Nat.Prime =
      (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hl⟩, hp⟩
      exact ⟨Nat.lt_succ_of_le hl, hp⟩
    · rintro ⟨hl, hp⟩
      exact ⟨⟨hp.pos, Nat.le_of_lt_succ hl⟩, hp⟩
  rw [he, div_one]
  exact_mod_cast primorial_le_four_pow n

#print axioms target_bound

end SharpBounds
