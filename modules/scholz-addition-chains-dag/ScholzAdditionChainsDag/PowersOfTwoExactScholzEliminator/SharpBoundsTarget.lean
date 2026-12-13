import ScholzAdditionChainsDag.Specs

open scoped Classical

namespace ScholzAdditionChainsDag.PowersOfTwoExactScholzEliminator

open ScholzAdditionChainsDag.Specs

private theorem doubleBlock (k h : ℕ) (c : ℕ → ℕ)
    (hc : IsAddChain h c (2^k - 1)) :
    ∃ d, IsAddChain (h + k + 1) d (2^(k+k) - 1) := by
  let x := c h
  let d (i : ℕ) :=
    if i ≤ h then c i else
    if i ≤ h + k then x * 2^(i-h) else x * 2^k + x
  have old (i : ℕ) (hi : i ≤ h) : d i = c i := by simp [d, hi]
  have mid (i : ℕ) (hlo : h ≤ i) (hhi : i ≤ h + k) : d i = x * 2^(i-h) := by
    by_cases hi : i ≤ h
    · have he : i = h := by omega
      subst i
      simp [d, x]
    · simp [d, hi, hhi]
  have endVal : d (h+k+1) = x * 2^k + x := by
    simp [d, show ¬ h+k+1 ≤ h by omega, show ¬ h+k+1 ≤ h+k by omega]
  refine ⟨d, (old 0 (by omega)).trans hc.1, ?_, ?_⟩
  · rw [endVal, show x = 2^k-1 from hc.2.1, Nat.pow_add, Nat.sub_mul, Nat.one_mul]
    have hp := Nat.pow_pos (by decide : 0 < 2) (n := k)
    have hb := Nat.mul_le_mul_right (2^k) hp
    simp at hb
    omega
  · intro i hi
    by_cases hiold : i < h
    · obtain ⟨j, l, hj, hl, he⟩ := hc.2.2 i hiold
      refine ⟨j, l, hj, hl, ?_⟩
      rwa [old (i+1) (by omega), old j (by omega), old l (by omega)]
    by_cases himid : i < h+k
    · refine ⟨i, i, Nat.le_refl _, Nat.le_refl _, ?_⟩
      rw [mid i (by omega) (by omega), mid (i+1) (by omega) (by omega),
        show i+1-h = (i-h)+1 by omega, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    · have he : i = h+k := by omega
      subst i
      refine ⟨h+k, h, Nat.le_refl _, by omega, ?_⟩
      rw [endVal, mid (h+k) (by omega) (by omega), old h (Nat.le_refl _),
        show h+k-h = k by omega]

private theorem powerChain (m : ℕ) :
    ∃ h c, h ≤ 2^m - 1 + m ∧ IsAddChain h c (2^(2^m) - 1) := by
  induction m with
  | zero =>
    exact ⟨0, fun _ => 1, by decide, rfl, rfl, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨h, c, hb, hc⟩ := ih
    obtain ⟨d, hd⟩ := doubleBlock (2^m) h c hc
    rw [Nat.pow_succ, Nat.mul_two]
    have hp := Nat.pow_pos (by decide : 0 < 2) (n := m)
    exact ⟨h+2^m+1, d, by omega, hd⟩
theorem powers_of_two_scholz_ok : ScholzAdditionChainsDag.Specs.PowersOfTwoExactScholzEliminatorSpec := by
  intro bound m h c hc
  obtain ⟨l, d, hl, hd⟩ := powerChain m
  have hmh : m ≤ h := by
    have hb := bound h (2 ^ m) c hc
    by_cases hh : m ≤ h
    · exact hh
    · have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (show h < m by omega)
      omega
  exact ⟨l, d, Nat.le_trans hl (Nat.add_le_add_left hmh _), hd⟩

end ScholzAdditionChainsDag.PowersOfTwoExactScholzEliminator
