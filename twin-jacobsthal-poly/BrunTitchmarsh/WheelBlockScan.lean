import BrunTitchmarsh.Wheel

/-! A rolling recurrence certifies a wheel block upper bound over one whole period. -/
namespace BrunTitchmarsh

def wheelBlockScan (Q k : ℕ) (B : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | count + 1, a, b => decide (b ≤ B) &&
      wheelBlockScan Q k B count (a + 1)
        (b + unitIndicator Q (a + k + 1) - unitIndicator Q (a + 1))

theorem block_slide (Q a k : ℕ) :
    block Q (a + 1) k = block Q a k +
      unitIndicator Q (a + k + 1) - unitIndicator Q (a + 1) := by
  rw [block_eq_prefix_sub, block_eq_prefix_sub]
  rw [show a + 1 + k = a + k + 1 by omega, prefix_succ, prefix_succ]
  ring

theorem wheelBlockScan_sound {Q k count a : ℕ} {B b : ℤ}
    (hb : block Q a k = b) (hc : wheelBlockScan Q k B count a b = true) :
    ∀ i < count, block Q (a + i) k ≤ B := by
  induction count generalizing a b with
  | zero => intro i hi; omega
  | succ count ih =>
    simp only [wheelBlockScan, Bool.and_eq_true, decide_eq_true_eq] at hc
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero, hb] using hc.1
    | succ i =>
      have hn : block Q (a + 1) k =
          b + unitIndicator Q (a + k + 1) - unitIndicator Q (a + 1) := by
        rw [block_slide, hb]
      have h := ih hn hc.2 i (by omega)
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 i] using h

theorem upperEnvelope_le_of_scan {Q k B : ℕ}
    (hc : wheelBlockScan Q k B Q 0 (prefixCount Q k) = true) :
    upperEnvelope Q k ≤ B := by
  have hz : block Q 0 k = prefixCount Q k := by simp [block_eq_prefix_sub]
  have hs := wheelBlockScan_sound hz hc
  unfold upperEnvelope
  apply Finset.sup_le
  intro a ha
  have h := hs a (Finset.mem_range.mp ha)
  simp only [Nat.zero_add] at h
  exact Int.toNat_le.mpr h

end BrunTitchmarsh
