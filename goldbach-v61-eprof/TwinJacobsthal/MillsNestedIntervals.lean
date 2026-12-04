import TwinJacobsthal.MillsAlmostPrimePairs

namespace TwinJacobsthal
noncomputable section

/-- The lower endpoint for the digit at exponent `β^(n+1)`. -/
def millsRootLower (β : ℝ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a n : ℝ) ^ ((β ^ (n + 1))⁻¹)

def millsRootUpper (β : ℝ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((a n : ℝ) + 1) ^ ((β ^ (n + 1))⁻¹)

/-- A concrete real chosen from an infinite nested family, without assuming
convergence of its endpoints or a pre-existing Mills constant. -/
def millsRootLimit (β : ℝ) (a : ℕ → ℕ) : ℝ :=
  sSup (Set.range (millsRootLower β a))

theorem mills_root_step {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) (n : ℕ) :
    (t ^ β) ^ ((β ^ (n + 1 + 1))⁻¹) = t ^ ((β ^ (n + 1))⁻¹) := by
  rw [← Real.rpow_mul ht]
  congr 1
  rw [pow_succ]
  field_simp
  ring

theorem millsRootLower_strictMono {β : ℝ} (hβ : 0 < β) {a : ℕ → ℕ}
    (ha : ∀ n, (a n : ℝ) ^ β < (a (n + 1) : ℝ)) :
    StrictMono (millsRootLower β a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hh := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg (a n)) β)
    (ha n) (inv_pos.mpr (pow_pos hβ (n + 1 + 1)))
  rw [mills_root_step hβ (Nat.cast_nonneg (a n)) n] at hh
  exact hh

theorem millsRootUpper_strictAnti {β : ℝ} (hβ : 0 < β) {a : ℕ → ℕ}
    (ha : ∀ n, (a (n + 1) : ℝ) + 1 < ((a n : ℝ) + 1) ^ β) :
    StrictAnti (millsRootUpper β a) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have hh := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ (a (n + 1) : ℝ) + 1)
    (ha n) (inv_pos.mpr (pow_pos hβ (n + 1 + 1)))
  rw [mills_root_step hβ (by positivity : (0 : ℝ) ≤ (a n : ℝ) + 1) n] at hh
  exact hh

theorem millsRootLower_lt_upper {β : ℝ} (hβ : 0 < β) (a : ℕ → ℕ) (n : ℕ) :
    millsRootLower β a n < millsRootUpper β a n := by
  exact Real.rpow_lt_rpow (Nat.cast_nonneg _) (by linarith)
    (inv_pos.mpr (pow_pos hβ _))

theorem millsRootLower_le_upper_all {β : ℝ} (hβ : 0 < β) {a : ℕ → ℕ}
    (hl : ∀ n, (a n : ℝ) ^ β < (a (n + 1) : ℝ))
    (hu : ∀ n, (a (n + 1) : ℝ) + 1 < ((a n : ℝ) + 1) ^ β) (m n : ℕ) :
    millsRootLower β a m ≤ millsRootUpper β a n := by
  rcases le_total m n with h | h
  · exact ((millsRootLower_strictMono hβ hl).monotone h).trans
      (millsRootLower_lt_upper hβ a n).le
  · exact (millsRootLower_lt_upper hβ a m).le.trans
      ((millsRootUpper_strictAnti hβ hu).antitone h)

theorem millsRootLimit_bounds {β : ℝ} (hβ : 0 < β) {a : ℕ → ℕ}
    (hl : ∀ n, (a n : ℝ) ^ β < (a (n + 1) : ℝ))
    (hu : ∀ n, (a (n + 1) : ℝ) + 1 < ((a n : ℝ) + 1) ^ β) (n : ℕ) :
    millsRootLower β a n ≤ millsRootLimit β a ∧
      millsRootLimit β a < millsRootUpper β a n := by
  have hbd : BddAbove (Set.range (millsRootLower β a)) :=
    ⟨millsRootUpper β a 0, by
      rintro _ ⟨m, rfl⟩
      exact millsRootLower_le_upper_all hβ hl hu m 0⟩
  constructor
  · exact le_csSup hbd ⟨n, rfl⟩
  · have hs : millsRootLimit β a ≤ millsRootUpper β a (n + 1) := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨m, rfl⟩
      exact millsRootLower_le_upper_all hβ hl hu m (n + 1)
    exact hs.trans_lt ((millsRootUpper_strictAnti hβ hu) (Nat.lt_succ_self n))

theorem millsRootLimit_gt_one {β : ℝ} (hβ : 0 < β) {a : ℕ → ℕ} (ha : 2 ≤ a 0)
    (hl : ∀ n, (a n : ℝ) ^ β < (a (n + 1) : ℝ))
    (hu : ∀ n, (a (n + 1) : ℝ) + 1 < ((a n : ℝ) + 1) ^ β) :
    1 < millsRootLimit β a := by
  have hp : 1 < millsRootLower β a 0 := Real.one_lt_rpow
    (by exact_mod_cast (show 1 < a 0 by omega)) (inv_pos.mpr (pow_pos hβ _))
  exact hp.trans_le (millsRootLimit_bounds hβ hl hu 0).1

/-- Strict containment at the next level rules out the upper endpoint,
which is essential for the floor identity. -/
theorem millsRootLimit_floor {β : ℝ} (hβ : 0 < β) {a : ℕ → ℕ} (ha : 2 ≤ a 0)
    (hl : ∀ n, (a n : ℝ) ^ β < (a (n + 1) : ℝ))
    (hu : ∀ n, (a (n + 1) : ℝ) + 1 < ((a n : ℝ) + 1) ^ β) (n : ℕ) :
    ⌊millsRootLimit β a ^ (β ^ (n + 1))⌋₊ = a n := by
  have ht : 0 < millsRootLimit β a := lt_trans zero_lt_one
    (millsRootLimit_gt_one hβ ha hl hu)
  have hb := millsRootLimit_bounds hβ hl hu n
  apply (Nat.floor_eq_iff (Real.rpow_nonneg ht.le _)).mpr
  have hpow : 0 < β ^ (n + 1) := pow_pos hβ _
  constructor
  · have hh := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg (a n)) _)
      hb.1 hpow.le
    simpa only [millsRootLower, Real.rpow_inv_rpow (Nat.cast_nonneg (a n)) hpow.ne'] using hh
  · have hh := Real.rpow_lt_rpow ht.le hb.2 hpow
    simpa only [millsRootUpper, Real.rpow_inv_rpow (by positivity : (0 : ℝ) ≤ (a n : ℝ) + 1)
      hpow.ne'] using hh

end
end TwinJacobsthal
