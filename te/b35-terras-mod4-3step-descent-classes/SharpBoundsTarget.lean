import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
open scoped Classical
namespace SharpBounds

/-- Terras (1976) 2-Adic Glide Sieve: Residue Classes r ∈ {0, 1, 2, 3} (mod 4) Descending Below n in ≤ 3 Collatz Steps (`#{r in {0,1,2,3} : forall m >= 1, 4*m + r >= 2 -> exists k in {1,2,3}, T^[k](4*m + r) < 4*m + r} = C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.range 4).filter (fun r => ∀ m : ℕ, 1 ≤ m → ∃ k ∈ Finset.Icc 1 3, Nat.iterate (fun n => if n % 2 = 0 then n / 2 else 3 * n + 1) k (4 * m + r) < 4 * m + r)).card : ℝ) = C

end SharpBounds
namespace SharpBounds
private def step (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
private def orbit (n k : ℕ) := Nat.iterate step k n
private theorem orbit_succ (n k : ℕ) : orbit n (k+1) = step (orbit n k) :=
  Function.iterate_succ_apply' step k n
private def good (r : ℕ) := ∀ m : ℕ, 1 ≤ m →
  ∃ k ∈ Finset.Icc 1 3, orbit (4*m+r) k < 4*m+r
private theorem good0 : good 0 := by
  intro m hm
  refine ⟨1,by decide,?_⟩
  have z0 : orbit (4*m+0) 0 = 4*m+0 := rfl
  have z1 : orbit (4*m+0) 1 = 2*m+0 := by
    rw [orbit_succ, z0]
    unfold step
    split <;> omega
  rw [z1]
  omega
private theorem good1 : good 1 := by
  intro m hm
  refine ⟨3,by decide,?_⟩
  have z0 : orbit (4*m+1) 0 = 4*m+1 := rfl
  have z1 : orbit (4*m+1) 1 = 12*m+4 := by
    rw [orbit_succ, z0]
    unfold step
    split <;> omega
  have z2 : orbit (4*m+1) 2 = 6*m+2 := by
    rw [orbit_succ, z1]
    unfold step
    split <;> omega
  have z3 : orbit (4*m+1) 3 = 3*m+1 := by
    rw [orbit_succ, z2]
    unfold step
    split <;> omega
  rw [z3]
  omega
private theorem good2 : good 2 := by
  intro m hm
  refine ⟨1,by decide,?_⟩
  have z0 : orbit (4*m+2) 0 = 4*m+2 := rfl
  have z1 : orbit (4*m+2) 1 = 2*m+1 := by
    rw [orbit_succ, z0]
    unfold step
    split <;> omega
  rw [z1]
  omega
private theorem bad3 : ¬good 3 := by
  intro h
  obtain ⟨k,hk,hv⟩ := h 1 le_rfl
  have hc : k = 1 ∨ k = 2 ∨ k = 3 := by
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hk
    omega
  rcases hc with rfl|rfl|rfl <;> revert hv <;> decide
theorem target_bound : target_pred 3 := by
  classical
  change (((Finset.range 4).filter good).card : ℝ) = 3
  have eq : (Finset.range 4).filter good = {0,1,2} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h,hr⟩
      have hn : r ≠ 3 := fun he => bad3 (he ▸ hr)
      omega
    · rintro (rfl|rfl|rfl)
      · exact ⟨by decide, good0⟩
      · exact ⟨by decide, good1⟩
      · exact ⟨by decide, good2⟩
  rw [eq]
  norm_num
end SharpBounds
#print axioms SharpBounds.target_bound
