import TwinJacobsthal.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace TwinJacobsthal

/-- Exact count of one residue in an initial interval no longer than its modulus. -/
theorem residue_count_short {d a r : ℕ} (_ha : a < d) (hr : r ≤ d) :
    Nat.count (fun t => t % d = a) r = if a < r then 1 else 0 := by
  rw [Nat.count_eq_card_filter_range]
  have hfilter : (Finset.range r).filter (fun t => t % d = a) =
      (Finset.range r).filter (fun t => t = a) := by
    apply Finset.filter_congr
    intro t ht
    rw [Nat.mod_eq_of_lt ((Finset.mem_range.mp ht).trans_le hr)]
  rw [hfilter]
  by_cases har : a < r <;> simp [Finset.filter_eq', Finset.mem_range, har]

/-- Full periods plus the exact final partial period. -/
theorem residue_count_periods {d a r : ℕ} (ha : a < d) (hr : r ≤ d) (q : ℕ) :
    Nat.count (fun t => t % d = a) (q*d+r) = q + if a < r then 1 else 0 := by
  induction q with
  | zero => simpa using residue_count_short ha hr
  | succ q ih =>
    have heq : (q+1)*d+r = d+(q*d+r) := by ring
    rw [heq, Nat.count_add]
    have hshift : (fun k => (d+k) % d = a) = (fun k => k % d = a) := by
      funext k
      simp
    simp only [hshift]
    rw [residue_count_short ha (le_refl d), if_pos ha, ih]
    omega

/-- The floor-plus-remainder formula for a single residue class. -/
theorem residue_count_exact {d a : ℕ} (ha : a < d) (L : ℕ) :
    Nat.count (fun t => t % d = a) L = L/d + if a < L%d then 1 else 0 := by
  have hd : 0 < d := by omega
  have heq : L/d*d + L%d = L := by nlinarith [Nat.mod_add_div L d]
  have h := residue_count_periods ha (Nat.le_of_lt (Nat.mod_lt L hd)) (L/d)
  rwa [heq] at h

/-- A single congruence class has strictly less than one unit of counting discrepancy. -/
theorem residue_count_discrepancy {d a : ℕ} (ha : a < d) (L : ℕ) :
    |(Nat.count (fun t => t % d = a) L : ℚ) - (L : ℚ)/d| < 1 := by
  have hd : 0 < d := by omega
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hr : L%d < d := Nat.mod_lt L hd
  have hrq : ((L%d : ℕ) : ℚ) < d := by exact_mod_cast hr
  have hrem0 : (0 : ℚ) ≤ (L%d : ℕ) := by positivity
  have hfrac0 : (0 : ℚ) ≤ ((L%d : ℕ) : ℚ)/d := div_nonneg hrem0 hdq.le
  have hfrac1 : ((L%d : ℕ) : ℚ)/d < 1 := (div_lt_iff₀ hdq).mpr (by simpa using hrq)
  have hL : (L : ℚ) = ((L/d : ℕ) : ℚ)*d + (L%d : ℕ) := by
    exact_mod_cast (show L = L/d*d + L%d by nlinarith [Nat.mod_add_div L d])
  have hquot : (L : ℚ)/d = ((L/d : ℕ) : ℚ) + ((L%d : ℕ) : ℚ)/d := by
    rw [hL, add_div, mul_div_cancel_right₀ _ (ne_of_gt hdq)]
  rw [residue_count_exact ha L, hquot]
  split_ifs with har
  · have hrpos : 0 < L%d := by omega
    have hfracpos : (0 : ℚ) < ((L%d : ℕ) : ℚ)/d :=
      div_pos (by exact_mod_cast hrpos) hdq
    push_cast
    rw [abs_lt]
    constructor <;> linarith
  · push_cast
    rw [abs_lt]
    constructor <;> linarith

/-- Equivalent finite-set count, ready for CRT residue certificates. -/
theorem residue_filter_card_discrepancy {d a : ℕ} (ha : a < d) (L : ℕ) :
    |(((Finset.range L).filter fun t => t % d = a).card : ℚ) - (L : ℚ)/d| < 1 := by
  simpa only [Nat.count_eq_card_filter_range] using residue_count_discrepancy ha L

/-- Distinct canonical residues give disjoint sets of positions. -/
theorem residue_filters_disjoint (L d : ℕ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint ((Finset.range L).filter fun t => t % d = a)
      ((Finset.range L).filter fun t => t % d = b) := by
  apply Finset.disjoint_left.mpr
  intro t hta htb
  exact hab ((Finset.mem_filter.mp hta).2.symm.trans (Finset.mem_filter.mp htb).2)

/-- Counting a finite set of residues is the sum of its individual residue counts. -/
theorem residue_set_count_sum (L d : ℕ) (A : Finset ℕ) :
    ((Finset.range L).filter fun t => t % d ∈ A).card =
      ∑ a ∈ A, Nat.count (fun t => t % d = a) L := by
  have heq : (Finset.range L).filter (fun t => t % d ∈ A) =
      A.biUnion (fun a => (Finset.range L).filter fun t => t % d = a) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨ht, ha⟩
      exact ⟨t%d, ha, ht, rfl⟩
    · rintro ⟨a, ha, ht, he⟩
      exact ⟨ht, he.symm ▸ ha⟩
  rw [heq, Finset.card_biUnion]
  · simp only [Nat.count_eq_card_filter_range]
  · intro a _ b _ hab
    exact residue_filters_disjoint L d hab

/-- A nonempty set of canonical residues has discrepancy strictly below its size. -/
theorem residue_set_count_discrepancy {d : ℕ} (L : ℕ) (A : Finset ℕ)
    (hA : A.Nonempty) (hcanonical : ∀ a ∈ A, a < d) :
    |(((Finset.range L).filter fun t => t % d ∈ A).card : ℚ) -
      (L : ℚ)/d * A.card| < A.card := by
  rw [residue_set_count_sum, Nat.cast_sum]
  have heq : (∑ a ∈ A, (Nat.count (fun t => t%d=a) L : ℚ)) - (L : ℚ)/d * A.card =
      ∑ a ∈ A, ((Nat.count (fun t => t%d=a) L : ℚ) - (L : ℚ)/d) := by
    rw [Finset.sum_sub_distrib]
    simp [mul_comm]
  rw [heq]
  have hsum := Finset.sum_lt_sum_of_nonempty hA
    (fun a ha => residue_count_discrepancy (hcanonical a ha) L)
  have hsum' : (∑ a ∈ A, |(Nat.count (fun t => t%d=a) L : ℚ) - (L : ℚ)/d|) <
      (A.card : ℚ) := by simpa using hsum
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hsum'

end TwinJacobsthal
