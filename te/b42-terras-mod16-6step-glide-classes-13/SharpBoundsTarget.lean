import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Count of Modulo-16 Residue Classes r ∈ [0, 15] Certified to Drop Below 16m + r in ≤ 6 Collatz Steps (≥ C) (`|{0 <= r <= 15 : forall m >= 1, exists 1 <= k <= 6, T^(k)(16*m + r) < 16*m + r}| >= C  (10 -> sharp 13)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 0 15 ∧ (∀ r ∈ S, ∀ m : ℕ, 1 ≤ m → ∃ orb : ℕ → ℕ, orb 0 = 16 * m + r ∧ (∀ j ∈ Finset.Icc 0 5, orb (j + 1) = if orb j % 2 = 0 then orb j / 2 else 3 * orb j + 1) ∧ (∃ k ∈ Finset.Icc 1 6, orb k < 16 * m + r)) ∧ C ≤ ((S.card : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
private def step (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
private def orbit (n k : ℕ) := Nat.iterate step k n
private theorem orbit_succ (n k : ℕ) : orbit n (k+1) = step (orbit n k) :=
  Function.iterate_succ_apply' step k n
private def classes : Finset ℕ := {0,1,2,3,4,5,6,8,9,10,12,13,14}
theorem target_bound : target_pred 13 := by
  refine ⟨classes, by decide, ?_, ?_⟩
  · intro r hr m hm
    refine ⟨orbit (16*m+r), rfl, fun j _ => orbit_succ _ j, ?_⟩
    simp only [classes, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨1, by decide, ?_⟩
      have z0 : orbit (16*m+0) 0 = 16*m+0 := rfl
      have z1 : orbit (16*m+0) 1 = 8*m+0 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      rw [z1]
      omega
    · refine ⟨3, by decide, ?_⟩
      have z0 : orbit (16*m+1) 0 = 16*m+1 := rfl
      have z1 : orbit (16*m+1) 1 = 48*m+4 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      have z2 : orbit (16*m+1) 2 = 24*m+2 := by
        rw [orbit_succ, z1]
        unfold step
        split <;> omega
      have z3 : orbit (16*m+1) 3 = 12*m+1 := by
        rw [orbit_succ, z2]
        unfold step
        split <;> omega
      rw [z3]
      omega
    · refine ⟨1, by decide, ?_⟩
      have z0 : orbit (16*m+2) 0 = 16*m+2 := rfl
      have z1 : orbit (16*m+2) 1 = 8*m+1 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      rw [z1]
      omega
    · refine ⟨6, by decide, ?_⟩
      have z0 : orbit (16*m+3) 0 = 16*m+3 := rfl
      have z1 : orbit (16*m+3) 1 = 48*m+10 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      have z2 : orbit (16*m+3) 2 = 24*m+5 := by
        rw [orbit_succ, z1]
        unfold step
        split <;> omega
      have z3 : orbit (16*m+3) 3 = 72*m+16 := by
        rw [orbit_succ, z2]
        unfold step
        split <;> omega
      have z4 : orbit (16*m+3) 4 = 36*m+8 := by
        rw [orbit_succ, z3]
        unfold step
        split <;> omega
      have z5 : orbit (16*m+3) 5 = 18*m+4 := by
        rw [orbit_succ, z4]
        unfold step
        split <;> omega
      have z6 : orbit (16*m+3) 6 = 9*m+2 := by
        rw [orbit_succ, z5]
        unfold step
        split <;> omega
      rw [z6]
      omega
    · refine ⟨1, by decide, ?_⟩
      have z0 : orbit (16*m+4) 0 = 16*m+4 := rfl
      have z1 : orbit (16*m+4) 1 = 8*m+2 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      rw [z1]
      omega
    · refine ⟨3, by decide, ?_⟩
      have z0 : orbit (16*m+5) 0 = 16*m+5 := rfl
      have z1 : orbit (16*m+5) 1 = 48*m+16 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      have z2 : orbit (16*m+5) 2 = 24*m+8 := by
        rw [orbit_succ, z1]
        unfold step
        split <;> omega
      have z3 : orbit (16*m+5) 3 = 12*m+4 := by
        rw [orbit_succ, z2]
        unfold step
        split <;> omega
      rw [z3]
      omega
    · refine ⟨1, by decide, ?_⟩
      have z0 : orbit (16*m+6) 0 = 16*m+6 := rfl
      have z1 : orbit (16*m+6) 1 = 8*m+3 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      rw [z1]
      omega
    · refine ⟨1, by decide, ?_⟩
      have z0 : orbit (16*m+8) 0 = 16*m+8 := rfl
      have z1 : orbit (16*m+8) 1 = 8*m+4 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      rw [z1]
      omega
    · refine ⟨3, by decide, ?_⟩
      have z0 : orbit (16*m+9) 0 = 16*m+9 := rfl
      have z1 : orbit (16*m+9) 1 = 48*m+28 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      have z2 : orbit (16*m+9) 2 = 24*m+14 := by
        rw [orbit_succ, z1]
        unfold step
        split <;> omega
      have z3 : orbit (16*m+9) 3 = 12*m+7 := by
        rw [orbit_succ, z2]
        unfold step
        split <;> omega
      rw [z3]
      omega
    · refine ⟨1, by decide, ?_⟩
      have z0 : orbit (16*m+10) 0 = 16*m+10 := rfl
      have z1 : orbit (16*m+10) 1 = 8*m+5 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      rw [z1]
      omega
    · refine ⟨1, by decide, ?_⟩
      have z0 : orbit (16*m+12) 0 = 16*m+12 := rfl
      have z1 : orbit (16*m+12) 1 = 8*m+6 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      rw [z1]
      omega
    · refine ⟨3, by decide, ?_⟩
      have z0 : orbit (16*m+13) 0 = 16*m+13 := rfl
      have z1 : orbit (16*m+13) 1 = 48*m+40 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      have z2 : orbit (16*m+13) 2 = 24*m+20 := by
        rw [orbit_succ, z1]
        unfold step
        split <;> omega
      have z3 : orbit (16*m+13) 3 = 12*m+10 := by
        rw [orbit_succ, z2]
        unfold step
        split <;> omega
      rw [z3]
      omega
    · refine ⟨1, by decide, ?_⟩
      have z0 : orbit (16*m+14) 0 = 16*m+14 := rfl
      have z1 : orbit (16*m+14) 1 = 8*m+7 := by
        rw [orbit_succ, z0]
        unfold step
        split <;> omega
      rw [z1]
      omega
  · norm_num [show classes.card = 13 by decide]
end SharpBounds
#print axioms SharpBounds.target_bound
