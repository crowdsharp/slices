import TwinJacobsthal.Certificates

/-! The endpoint-symmetry implication in Corollary 2.2(2), stated directly
in terms of a paired interval bound, without assuming an analytic estimate. -/
namespace TwinJacobsthal

theorem goldbachCount_pos_iff (P N : ℕ) :
    0 < goldbachCount P N ↔
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ N / 2 ∧ Nat.gcd (h * (N - h)) (6 * P) = 1 := by
  unfold goldbachCount
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨i, hi⟩
    simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hi
    exact ⟨i + 1, by omega, by omega, hi.2⟩
  · rintro ⟨h, hh, hhN, hgood⟩
    refine ⟨h - 1, ?_⟩
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨by omega, by simpa [Nat.sub_add_cancel hh] using hgood⟩

/-- Symmetry folds a coprime interior pair into the counted half interval. -/
theorem goldbach_of_interior_pair {P N x : ℕ}
    (hx : 0 < x) (hxN : x < N)
    (hleft : Nat.gcd x (6 * P) = 1) (hright : Nat.gcd (N - x) (6 * P) = 1) :
    0 < goldbachCount P N := by
  apply (goldbachCount_pos_iff P N).mpr
  by_cases hh : x ≤ N / 2
  · refine ⟨x, hx, hh, ?_⟩
    exact (Nat.coprime_mul_iff_left).mpr ⟨hleft, hright⟩
  · refine ⟨N - x, by omega, by omega, ?_⟩
    rw [Nat.sub_sub_self (Nat.le_of_lt hxN)]
    exact (Nat.coprime_mul_iff_left).mpr ⟨hright, hleft⟩

/-- The full endpoint-symmetry step: a paired bound prevents Goldbach vanishing
as soon as its length fits inside the interval with both endpoints included. -/
theorem goldbach_nonvanishing_of_pairedBound {P N L : ℕ}
    (_hP : 0 < P) (hN : N % 2 = 0)
    (hb : PairedBound (6 * P) L) (hLN : L ≤ N + 1) :
    0 < goldbachCount P N := by
  have hN' : (N : ℤ) % 2 = 0 := by exact_mod_cast hN
  obtain ⟨q, hq, hqL, hleft, hright⟩ :=
    hb.2 (-1) (-(N : ℤ) - 1) (by omega)
  let x := q - 1
  have hxN : x ≤ N := by dsimp [x]; omega
  have hxcast : (x : ℤ) = -1 + q := by dsimp [x]; omega
  have hleft' : Nat.gcd x (6 * P) = 1 := by
    change Int.gcd (x : ℤ) ((6 * P : ℕ) : ℤ) = 1
    rw [hxcast]
    exact hleft
  have hright' : Nat.gcd (N - x) (6 * P) = 1 := by
    change Int.gcd ((N - x : ℕ) : ℤ) ((6 * P : ℕ) : ℤ) = 1
    have heq : -(N : ℤ) - 1 + q = -((N - x : ℕ) : ℤ) := by omega
    rw [heq, Int.neg_gcd] at hright
    exact hright
  have hx0 : 0 < x := by
    by_contra h
    have : x = 0 := by omega
    rw [this, Nat.gcd_zero_left] at hleft'
    omega
  have hxlt : x < N := by
    by_contra h
    have : N - x = 0 := by omega
    rw [this, Nat.gcd_zero_left] at hright'
    omega
  exact goldbach_of_interior_pair hx0 hxlt hleft' hright'

/-- Applying a 6(C+1) paired bound gives the manuscript's even-N threshold. -/
theorem goldbach_threshold {P C N : ℕ} (hP : 0 < P) (hN : N % 2 = 0)
    (hb : PairedBound (6 * P) (6 * (C + 1))) (hCN : 6 * C + 6 ≤ N) :
    0 < goldbachCount P N :=
  goldbach_nonvanishing_of_pairedBound hP hN hb (by omega)

end TwinJacobsthal
