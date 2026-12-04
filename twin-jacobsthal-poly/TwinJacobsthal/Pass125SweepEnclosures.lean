import TwinJacobsthal.Pass125EnclosureCore

/-! Every depth of the rational recurrence encloses the corresponding finite
arithmetic sweep.  Its branch uses the previous depth at D/p. -/
namespace TwinJacobsthal.Pass125
open Pass124
noncomputable section
set_option maxHeartbeats 2000000

abbrev RowTable := List ℕ → ℝ → Row

def TableValid (rows : RowTable) (pairs : PrimeTable) : Prop :=
  ∀ ps hn h5 D, Valid (rows ps D) (pairs ps hn h5 D)

def sweepRows (old : RowTable) (cap : BudgetCap) : RowTable
  | [], D => old [] D
  | p :: ps, D => stepRow (cap (p :: ps) D) p (old (p :: ps) D)
      (sweepRows old cap ps D) (old ps (D / (p : ℝ)))

theorem sweepRows_valid (old : RowTable) (pairs : PrimeTable) (cap : BudgetCap)
    (h : TableValid old pairs) : TableValid (sweepRows old cap) (sweep pairs cap) := by
  intro ps hn h5 D
  induction ps with
  | nil => exact h [] hn h5 D
  | cons p ps ih =>
    let hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp hn).1
    let ht : ∀ q ∈ ps, 5 ≤ q := fun q hq => h5 q (List.mem_cons_of_mem p hq)
    let ip := pairs (p :: ps) hn h5 D
    let ip' : SignedPair (insert p ps.toFinset) :=
      ⟨reindex (List.toFinset_cons ..) ip.lower, reindex (List.toFinset_cons ..) ip.upper⟩
    have hi : Valid (old (p :: ps) D) ip' := by
      have hh := h (p :: ps) hn h5 D
      exact ⟨hh.lower, hh.upper, hh.lowerCost, hh.upperCost⟩
    have hh := stepRow_valid hp (cap (p :: ps) D) (old (p :: ps) D)
      (sweepRows old cap ps D) (old ps (D / (p : ℝ))) ip'
      (sweep pairs cap ps hn.of_cons ht D) (pairs ps hn.of_cons ht (D / (p : ℝ)))
      hi (ih hn.of_cons ht) (h ps hn.of_cons ht (D / (p : ℝ)))
    let a := sweep pairs cap ps hn.of_cons ht D
    let b := pairs ps hn.of_cons ht (D / (p : ℝ))
    let c := cap (p :: ps) D
    let lo := BuchstabCandidate.select c ip.lower
      (reindex (List.toFinset_cons ..).symm (lowerExtend hp a.lower b.upper))
    let hi := BuchstabCandidate.select c ip.upper
      (reindex (List.toFinset_cons ..).symm (upperStep hp a.upper b.lower))
    change Valid (sweepRows old cap (p :: ps) D) ⟨lo, hi⟩
    constructor
    · simpa only [lo, c, a, b, stepPair, ip', reindex,
        select_main_eq, BuchstabCandidate.score] using hh.lower
    · simpa only [hi, c, a, b, stepPair, ip', reindex,
        select_main_eq, BuchstabCandidate.score] using hh.upper
    · simpa only [lo, c, a, b, stepPair, ip', reindex,
        select_budget_eq, BuchstabCandidate.score] using hh.lowerCost
    · simpa only [hi, c, a, b, stepPair, ip', reindex,
        select_budget_eq, BuchstabCandidate.score] using hh.upperCost

def iterateRows (initial : RowTable) (cap : BudgetCap) : ℕ → RowTable
  | 0 => initial
  | n + 1 => sweepRows (iterateRows initial cap n) cap

theorem iterateRows_valid (initial : RowTable) (cap : BudgetCap)
    (h : TableValid initial seed) (n : ℕ) :
    TableValid (iterateRows initial cap n) (iterate cap n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact sweepRows_valid _ _ cap ih

theorem sweepRows_lower (old : RowTable) (cap : BudgetCap) (ps : List ℕ) (D : ℝ) :
    (old ps D).lo ≤ (sweepRows old cap ps D).lo := by
  cases ps with
  | nil => exact le_rfl
  | cons p ps =>
    change _ ≤ (if _ then _ else _)
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem sweepRows_upper (old : RowTable) (cap : BudgetCap) (ps : List ℕ) (D : ℝ) :
    (sweepRows old cap ps D).hi ≤ (old ps D).hi := by
  cases ps with
  | nil => exact le_rfl
  | cons p ps =>
    change (if _ then _ else _) ≤ _
    split_ifs
    · exact max_le (old (p :: ps) D).hi_nonneg (min_le_left _ _)
    · exact le_rfl

theorem iterateRows_lower_mono (initial : RowTable) (cap : BudgetCap)
    (ps : List ℕ) (D : ℝ) : Monotone (fun n => (iterateRows initial cap n ps D).lo) := by
  apply monotone_nat_of_le_succ
  intro n
  exact sweepRows_lower _ cap ps D

theorem iterateRows_upper_antitone (initial : RowTable) (cap : BudgetCap)
    (ps : List ℕ) (D : ℝ) : Antitone (fun n => (iterateRows initial cap n ps D).hi) := by
  apply antitone_nat_of_succ_le
  intro n
  exact sweepRows_upper _ cap ps D

end
end TwinJacobsthal.Pass125
