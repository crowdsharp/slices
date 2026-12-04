import TwinJacobsthal.Pass163HalfHeight

namespace TwinJacobsthal.Pass164
open Pass126 Pass127 Pass128 Pass129 Pass138 Pass139 Pass146 Pass153 Pass160 Pass161 Pass162 Pass163
open Pass102.DPMesh
noncomputable section

def seedHeight (t : ℕ) : ℕ := if t < 2745 then 1250000 else 600001

/-- At stage zero every upper row uses its seed. Later stages can use
the recursive weights only from the first selected row onward. -/
def firstActive (n : ℕ) : ℕ := ([11008, 3326, 3070, 2937, 2846, 2797, 2766, 2748][n]?).getD 2745

theorem first_active_ge (n : ℕ) : 2745 ≤ firstActive n := by
  by_cases h : n < 8
  · interval_cases n <;> decide
  · rw [firstActive, List.getElem?_eq_none (by simp; omega)]
    exact le_rfl

theorem first_active_mono (n : ℕ) : firstActive (n+1) ≤ firstActive n := by
  by_cases h : n < 8
  · interval_cases n <;> decide
  · rw [firstActive, firstActive]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The budgets are in units of half-index times log cutoff. The factors
come from the smallest active bins of the two signs. -/
def lowerBudgetOf (n u : ℕ) : ℕ :=
  max (16128*600001) (roundUp ((firstActive n+513)*u) (firstActive n))

def upperBudget : ℕ → ℕ
  | 0 => 11008*600001
  | n+1 => max (upperBudget n)
      (roundUp ((firstActive (n+1)+1)*lowerBudgetOf n (upperBudget n)) (firstActive (n+1)-512))

def lowerBudget (n : ℕ) : ℕ := lowerBudgetOf n (upperBudget n)

def upperBudgetAt (n t : ℕ) : ℕ :=
  if t < firstActive n ∨ 11008 ≤ t then t*seedHeight t else upperBudget n

theorem lower_endpoint_le (n : ℕ) : 16128*600001 ≤ lowerBudget n := le_max_left ..

theorem upper_carry_le (n : ℕ) : upperBudget n ≤ upperBudget (n+1) := le_max_left ..

theorem upper_endpoint_le (n : ℕ) : 11008*600001 ≤ upperBudget n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (upper_carry_le n)

private theorem mul_le_from_ratio {a b c d u l : ℕ} (hc : 0 < c)
    (h₁ : c*a ≤ d*b) (h₂ : d*u ≤ c*l) : a*u ≤ b*l := by
  apply Nat.le_of_mul_le_mul_left (c := c) _ hc
  calc
    c*(a*u) = (c*a)*u := by ac_rfl
    _ ≤ (d*b)*u := Nat.mul_le_mul_right _ h₁
    _ = b*(d*u) := by ac_rfl
    _ ≤ b*(c*l) := Nat.mul_le_mul_left _ h₂
    _ = c*(b*l) := by ac_rfl

private theorem ratio_decreasing {c k : ℕ} (hk : 512 ≤ k) (hc : c ≤ k-512) :
    c*(k+1) ≤ (c+513)*(k-512) := by
  rw [show k+1 = (k-512)+513 by omega, Nat.mul_add, Nat.add_mul, Nat.mul_comm c 513]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 513 hc) _

theorem lower_child_le (n : ℕ) {k : ℕ} (hk : 2187 ≤ k) (hkb : k < 16128) :
    (k+1)*upperBudgetAt n (k-512) ≤ (k-512)*lowerBudget n := by
  by_cases hout : k-512 < firstActive n ∨ 11008 ≤ k-512
  · rw [upperBudgetAt, if_pos hout]
    rw [Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    apply le_trans _ (lower_endpoint_le n)
    by_cases he : k-512 < 2745
    · rw [seedHeight, if_pos he]
      exact (Nat.mul_le_mul_right _ (show k+1 ≤ 3257 by omega)).trans (by decide)
    · rw [seedHeight, if_neg he]
      exact Nat.mul_le_mul_right _ (by omega)
  · have hstart := first_active_ge n
    let c := firstActive n
    let u := upperBudget n
    have h := le_roundUp_mul ((c+513)*u) (b:=c) (by dsimp [c]; omega)
    rw [Nat.mul_comm (roundUp ((c+513)*u) c) c] at h
    rw [upperBudgetAt, if_neg hout]
    have hr : c ≤ k-512 := by dsimp [c]; omega
    apply mul_le_from_ratio (c:=c) (d:=c+513) (by dsimp [c]; omega) (ratio_decreasing (by omega) hr)
    exact h.trans (Nat.mul_le_mul_left _ (le_max_right ..))

theorem upper_child_le (n : ℕ) {k : ℕ} (hk : firstActive (n+1) ≤ k) :
    (k+1)*lowerBudget n ≤ (k-512)*upperBudget (n+1) := by
  have hstart := first_active_ge (n+1)
  let c := firstActive (n+1)-512
  have hc : 0 < c := by dsimp [c]; omega
  have he : c+513 = firstActive (n+1)+1 := by dsimp [c]; omega
  have h := le_roundUp_mul ((firstActive (n+1)+1)*lowerBudget n) (b:=c) hc
  rw [Nat.mul_comm (roundUp ((firstActive (n+1)+1)*lowerBudget n) c) c] at h
  apply mul_le_from_ratio (c:=c) (d:=firstActive (n+1)+1) hc
  · rw [← he]
    exact ratio_decreasing (by omega) (by dsimp [c]; omega)
  · exact h.trans (Nat.mul_le_mul_left _ (le_max_right ..))

theorem upper_seed_le (n t : ℕ) : t*seedHeight t ≤ upperBudgetAt n t := by
  by_cases hout : t < firstActive n ∨ 11008 ≤ t
  · rw [upperBudgetAt,if_pos hout]
  · have hstart := first_active_ge n
    rw [upperBudgetAt,if_neg hout,seedHeight,if_neg (by omega : ¬t < 2745)]
    exact (Nat.mul_le_mul_right _ (by omega : t ≤ 11008)).trans (upper_endpoint_le n)

theorem upper_budget_at_carry_le (n t : ℕ) : upperBudgetAt n t ≤ upperBudgetAt (n+1) t := by
  by_cases hout : t < firstActive n ∨ 11008 ≤ t
  · rw [upperBudgetAt,if_pos hout]
    exact upper_seed_le (n+1) t
  · have hmono := first_active_mono n
    have ho' : ¬ (t < firstActive (n+1) ∨ 11008 ≤ t) := by omega
    simpa only [upperBudgetAt,if_neg hout,if_neg ho'] using upper_carry_le n

/-- The first active rows can be tightened by checking the actual choices
below each proposed start. -/
def ChecksActiveBand (T : Schedule) (depth : ℕ) : Prop :=
  ∀ n < depth, ∀ t, 2745 ≤ t → t < firstActive (n+1) → T.select n t = false

theorem upper_late_seed_valid {z : ℝ} (hz : 1 < z) {t : ℕ} (ht : 2745 ≤ t) (hu : t < 15616)
    (hlog : (600001:ℝ) ≤ Real.log z) : HalfValid false (seedRow t) t z (seedWeight t z) := by
  have he : ¬ 2*t ≤ 5489 := by omega
  have hb := exp_cut_of_scaled_log hz (i:=1) (j:=1) (by decide) (by simpa using hlog)
  have hbig : Real.exp 600000+1 ≤ z := by simpa [meshCut] using hb
  have hm := high_seed_main hbig (b:=2*t/32) (by omega) (by omega)
  have hcost : (highSeedCost (2*t/32):ℝ) ≤ (seedRow t).cost := by
    exact_mod_cast (show highSeedCost (2*t/32) ≤ (seedRow t).cost by
      simp only [seedRow, fineSeedExcess, if_neg he, le_max_right])
  have hpos : (1:ℝ) ≤ (seedRow t).cost := by exact_mod_cast (le_max_left 1 (fineSeedExcess (2*t)))
  have hmain : scaledMain D z (seedWeight t z)-(D:ℝ) ≤ (seedRow t).cost := by
    simp only [seedWeight,fineSeedLevel,if_neg he]
    linarith only [hm,hcost]
  have hn := seed_norm_le hz (by linarith : (30000:ℝ) ≤ Real.log z) (i:=2*t/32) (by omega)
  have hgrid : (32:ℝ)*((2*t/32:ℕ):ℝ) ≤ ((2*t:ℕ):ℝ) := by
    exact_mod_cast (show 32*(2*t/32) ≤ 2*t by omega)
  have hp := Real.rpow_le_rpow_of_exponent_le hz.le
    (show ((2*t/32:ℕ):ℝ)/32 ≤ ((2*t:ℕ):ℝ)/1024 by linarith only [hgrid])
  refine ⟨(strictSeed z _).upper.certificate.upper,hmain,?_⟩
  simp only [seedWeight,fineSeedLevel,if_neg he]
  refine hn.trans ?_
  unfold scheduleScale halfScale
  calc
    _ ≤ z^((2*t:ℕ)/1024:ℝ)*sieveV z/10^76 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sieveV_pos z).le) (by norm_num)
    _ ≤ z^((2*t:ℕ)/1024:ℝ)*sieveV z/10^18 :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sieveV_pos z).le)
        (by norm_num) (by norm_num)
    _ = z^((2*t:ℕ)/1024:ℝ)/10^18*sieveV z := by ring
    _ ≤ _ :=
      le_mul_of_one_le_right (mul_nonneg (half_scale_pos hz t).le (sieveV_pos z).le) hpos

theorem seed_valid {z : ℝ} (hz : 1 < z) {t : ℕ} (ht : 1675 ≤ t) (hu : t < 15616)
    (hlog : (seedHeight t:ℝ) ≤ Real.log z) : HalfValid false (seedRow t) t z (seedWeight t z) := by
  by_cases he : t < 2745
  · have hh : ((seedRow t).height:ℝ)/2 ≤ Real.log z := by
      norm_num [seedRow]
      simpa [seedHeight,if_pos he] using hlog
    obtain ⟨hs,hm,hn⟩ := half_seed_row_valid hz (by omega : 1025 ≤ t) hu hh
    exact ⟨hs,hm,hn⟩
  · exact upper_late_seed_valid hz (by omega) hu (by simpa [seedHeight,if_neg he] using hlog)

end
end TwinJacobsthal.Pass164
