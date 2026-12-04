import Subcubic.PrimePowerFamilies

/-! Exact correspondence with the manuscript's parity and gcd conditions. -/
namespace Subcubic

theorem wheelBase_coprime {W : ℝ} {p u B : ℕ} (hu : WheelBase W p u)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ B → q < p) : u.Coprime B := by
  apply Nat.Coprime.symm
  exact Nat.coprime_of_dvd (fun q hq hqB => hu.2.2 q hq (hsmall q hq hqB))

theorem wheelBase_three_iff {W : ℝ} {u : ℕ} :
    WheelBase W 3 u ↔ W/9 < u ∧ (u:ℝ) ≤ W/3 ∧ Odd u := by
  constructor
  · intro h
    exact ⟨by convert h.1 using 1 <;> norm_num, h.2.1, wheelBase_odd (by omega) h⟩
  · rintro ⟨hlo,hhi,ho⟩
    exact wheelBase_three hlo hhi ho

theorem wheelBase_five_iff {W : ℝ} {u : ℕ} :
    WheelBase W 5 u ↔ W/25 < u ∧ (u:ℝ) ≤ W/5 ∧ u.Coprime 6 := by
  constructor
  · intro h
    refine ⟨by convert h.1 using 1 <;> norm_num, h.2.1, wheelBase_coprime h ?_⟩
    intro q hq hqB
    have hle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hqB
    interval_cases q <;> norm_num at hq hqB ⊢
  · rintro ⟨hlo,hhi,hc⟩
    exact wheelBase_five hlo hhi hc

theorem wheelBase_seven_iff {W : ℝ} {u : ℕ} :
    WheelBase W 7 u ↔ W/49 < u ∧ (u:ℝ) ≤ W/7 ∧ u.Coprime 30 := by
  constructor
  · intro h
    refine ⟨by convert h.1 using 1 <;> norm_num, h.2.1, wheelBase_coprime h ?_⟩
    intro q hq hqB
    have hle : q ≤ 30 := Nat.le_of_dvd (by norm_num) hqB
    interval_cases q <;> norm_num at hq hqB ⊢
  · rintro ⟨hlo,hhi,hc⟩
    exact wheelBase_seven hlo hhi hc

end Subcubic
