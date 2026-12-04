import Subcubic.PowerIntervals

/-! Lemma 4.1(b): an unconditional mod-18 upper bound, including its additive
8/9 endpoint term. The residue calculation is checked by the Lean kernel. -/
namespace Subcubic
open scoped BigOperators

def oddNoNineIndicator (n : ℕ) : ℕ := if Odd n ∧ ¬9 ∣ n then 1 else 0

def oddNoNineCount (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n+1), oddNoNineIndicator k

def oddSquarefreeCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => Odd k ∧ Squarefree k)).card

theorem oddNoNineIndicator_periodic (n : ℕ) :
    oddNoNineIndicator (18+n) = oddNoNineIndicator n := by
  unfold oddNoNineIndicator
  have ho : Odd (18+n) ↔ Odd n := by simp [Nat.odd_iff, Nat.add_mod]
  have hd : 9 ∣ 18+n ↔ 9 ∣ n := by omega
  simp only [ho, hd]

theorem oddNoNineCount_add_eighteen (n : ℕ) :
    oddNoNineCount (n+18) = 8 + oddNoNineCount n := by
  unfold oddNoNineCount
  rw [show n+18+1=18+(n+1) by omega, Finset.sum_range_add]
  simp_rw [oddNoNineIndicator_periodic]
  congr 1

theorem oddNoNineCount_scaled_bound (n : ℕ) : 9*oddNoNineCount n ≤ 4*n+8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 18
    · interval_cases n <;> decide
    · have hlt : n-18 < n := by omega
      have h := ih (n-18) hlt
      have he : n = (n-18)+18 := by omega
      rw [he, oddNoNineCount_add_eighteen]
      omega

theorem squarefree_not_nine_dvd {n : ℕ} (h : Squarefree n) : ¬9 ∣ n := by
  intro hd
  have hu : IsUnit (3 : ℕ) := h 3 (by simpa using hd)
  norm_num at hu

theorem oddSquarefreeCount_le_oddNoNineCount (n : ℕ) :
    oddSquarefreeCount n ≤ oddNoNineCount n := by
  have he : oddNoNineCount n =
      ((Finset.range (n+1)).filter (fun k => Odd k ∧ ¬9 ∣ k)).card := by
    simp [oddNoNineCount, oddNoNineIndicator]
  rw [he]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hm, ho, hs⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨?_, ho, squarefree_not_nine_dvd hs⟩
  exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)

theorem oddSquarefreeCount_scaled_bound (n : ℕ) :
    9*oddSquarefreeCount n ≤ 4*n+8 := by
  have h := oddSquarefreeCount_le_oddNoNineCount n
  have hb := oddNoNineCount_scaled_bound n
  omega

theorem oddSquarefreeCount_real_bound {Y : ℝ} (hY : 0 ≤ Y) :
    (oddSquarefreeCount ⌊Y⌋₊ : ℝ) ≤ (4/9 : ℝ)*Y+8/9 := by
  have h : (9 : ℝ)*oddSquarefreeCount ⌊Y⌋₊ ≤ 4*(⌊Y⌋₊ : ℝ)+8 := by
    exact_mod_cast oddSquarefreeCount_scaled_bound ⌊Y⌋₊
  have hf := Nat.floor_le hY
  linarith only [h, hf]

/-- A fully explicit finite set of precisely the positive odd squarefree
integers at most the real cutoff Y. -/
noncomputable def oddSquarefreeUpTo (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Odd k ∧ Squarefree k)

theorem mem_oddSquarefreeUpTo {Y : ℝ} (hY : 0 ≤ Y) {n : ℕ} :
    n ∈ oddSquarefreeUpTo Y ↔ 1 ≤ n ∧ (n : ℝ) ≤ Y ∧ Odd n ∧ Squarefree n := by
  simp only [oddSquarefreeUpTo, Finset.mem_filter, Finset.mem_Icc,
    Nat.le_floor_iff hY, and_assoc]

theorem oddSquarefreeUpTo_card_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ((oddSquarefreeUpTo Y).card : ℝ) ≤ (4/9 : ℝ)*Y+8/9 := by
  exact oddSquarefreeCount_real_bound (by linarith)

end Subcubic
