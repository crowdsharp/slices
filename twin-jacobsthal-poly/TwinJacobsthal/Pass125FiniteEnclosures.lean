import TwinJacobsthal.Pass125SelbergEnclosures
import TwinJacobsthal.Pass124FiniteCounts

/-! Transfer of rational enclosures to actual finite interval cardinalities.
The unit root is deducted only after a positive lower main term certifies it. -/
namespace TwinJacobsthal.Pass125
open Pass124
noncomputable section
set_option maxHeartbeats 2000000

def rowCount (r : Row) (L : ℕ) : ℚ :=
  if 0 < r.lo then max 0 ((L : ℚ) * r.lo - (r.loCost - 1)) else 0

theorem rowCount_nonneg (r : Row) (L : ℕ) : 0 ≤ rowCount r L := by
  unfold rowCount
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem rowCount_bound {Q : Finset ℕ} (r : Row) (a : SignedPair Q)
    (h : Valid r a) (L : ℕ) (N : ℚ) (hN : 0 ≤ N)
    (hc : (L : ℚ) * a.lower.main - a.lower.rootError ≤ N) : rowCount r L ≤ N := by
  unfold rowCount
  split_ifs with hp
  · apply max_le hN
    have hn := (a.lower.normalized_of_main_pos (hp.trans_le h.lower)).normalized
    have hm := mul_le_mul_of_nonneg_left h.lower (Nat.cast_nonneg L : (0 : ℚ) ≤ L)
    have hb := h.lowerCost
    simp only [BuchstabCandidate.rootError, hn, abs_one] at hc
    linarith
  · exact hN

theorem iterateRows_interval_lower (initial : RowTable) (cap : BudgetCap)
    (h : TableValid initial seed) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (D : ℝ) (hprime : ∀ p ∈ ps, p.Prime)
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ ps, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ ps, (B p).card ≤ 2) (L : ℕ) :
    rowCount (iterateRows initial cap n ps D) L ≤ (intervalCount ps B L : ℚ) :=
  rowCount_bound _ _ (iterateRows_valid initial cap h n ps hn h5 D) L _
    (Nat.cast_nonneg _) (iterate_interval_lower_le_two cap n ps hn h5 D hprime B hc hcard L)

theorem iterateRows_interval_upper (initial : RowTable) (cap : BudgetCap)
    (h : TableValid initial seed) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (D : ℝ) (hprime : ∀ p ∈ ps, p.Prime)
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ ps, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ ps, (B p).card = 2) (L : ℕ) :
    (intervalCount ps B L : ℚ) ≤
      (L : ℚ) * (iterateRows initial cap n ps D).hi +
        (iterateRows initial cap n ps D).hiCost - 1 := by
  have hv := iterateRows_valid initial cap h n ps hn h5 D
  have hm := mul_le_mul_of_nonneg_left hv.upper (Nat.cast_nonneg L : (0 : ℚ) ≤ L)
  have hb := hv.upperCost
  have hh := (iterate_interval_bounds cap n ps hn h5 D hprime B hc hcard L).2
  have hn := (show BuchstabExtendedBudget true ps.toFinset
      (iterate cap n ps hn h5 D).upper.weights (iterate cap n ps hn h5 D).upper.budget
      from (iterate cap n ps hn h5 D).upper.certificate).normalized
  simp only [BuchstabCandidate.rootError, hn, abs_one] at hh
  change (intervalCount ps B L : ℚ) ≤ _ at hh
  linarith

def rowHistory (initial : RowTable) (cap : BudgetCap) (ps : List ℕ)
    (D : ℝ) (L : ℕ) : ℕ → ℚ
  | 0 => rowCount (iterateRows initial cap 0 ps D) L
  | n + 1 => max (rowHistory initial cap ps D L n)
      (rowCount (iterateRows initial cap (n + 1) ps D) L)

theorem rowHistory_mono (initial : RowTable) (cap : BudgetCap)
    (ps : List ℕ) (D : ℝ) (L : ℕ) : Monotone (rowHistory initial cap ps D L) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

theorem rowHistory_lower (initial : RowTable) (cap : BudgetCap)
    (h : TableValid initial seed) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (D : ℝ) (hprime : ∀ p ∈ ps, p.Prime)
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ ps, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ ps, (B p).card ≤ 2) (L : ℕ) :
    rowHistory initial cap ps D L n ≤ (intervalCount ps B L : ℚ) := by
  induction n with
  | zero => exact iterateRows_interval_lower initial cap h 0 ps hn h5 D hprime B hc hcard L
  | succ n ih =>
    exact max_le ih
      (iterateRows_interval_lower initial cap h (n + 1) ps hn h5 D hprime B hc hcard L)

theorem exists_survivor_of_rowHistory (initial : RowTable) (cap : BudgetCap)
    (h : TableValid initial seed) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (D : ℝ) (hprime : ∀ p ∈ ps, p.Prime)
    (B : ℕ → Finset ℕ) (hc : ∀ p ∈ ps, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ ps, (B p).card ≤ 2) (L : ℕ)
    (hpos : 0 < rowHistory initial cap ps D L n) :
    ∃ t < L, ∀ p ∈ ps, t % p ∉ B p := by
  have hcount : 0 < intervalCount ps B L := by
    exact_mod_cast hpos.trans_le (rowHistory_lower initial cap h n ps hn h5 D hprime B hc hcard L)
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcount
  obtain ⟨ht, hs⟩ := Finset.mem_filter.mp ht
  exact ⟨t, Finset.mem_range.mp ht, hs⟩

end
end TwinJacobsthal.Pass125
