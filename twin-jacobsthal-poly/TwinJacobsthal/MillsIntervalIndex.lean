import TwinJacobsthal.MillsApplicationExamples

namespace TwinJacobsthal
noncomputable section

/-- Zero-based indices for a natural interval of rough fixed-shift pairs. -/
def roughPairIndexSet (z : ℝ) (h a L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range L).filter (fun t =>
    RoughAtReal z (a + t) ∧ RoughAtReal z (a + t + 2 * h))

theorem mem_roughPairIndexSet {z : ℝ} {h a L t : ℕ} :
    t ∈ roughPairIndexSet z h a L ↔ t < L ∧
      RoughAtReal z (a + t) ∧ RoughAtReal z (a + t + 2 * h) := by
  classical
  simp only [roughPairIndexSet, Finset.mem_filter, Finset.mem_range]

/-- The first integer strictly above the lower real endpoint. -/
def millsIntervalFirst (β x : ℝ) : ℕ := ⌊x ^ β⌋₊ + 1

/-- The exclusive upper integer endpoint for the open interval. -/
def millsIntervalStop (β x : ℝ) : ℕ := ⌈(x + 1) ^ β - 1⌉₊

def millsStartingLength (β x : ℝ) : ℕ := millsIntervalStop β x - millsIntervalFirst β x

/-- Exact length after allowing room for the shifted member; natural subtraction
also handles empty or reversed endpoint ranges. -/
def millsPairLength (β : ℝ) (h : ℕ) (x : ℝ) : ℕ :=
  millsIntervalStop β x - (millsIntervalFirst β x + 2 * h)

theorem millsPairLength_eq_sub (β x : ℝ) (h : ℕ) :
    millsPairLength β h x = millsStartingLength β x - 2 * h := by
  simp only [millsPairLength, millsStartingLength, Nat.sub_sub]

theorem millsIntervalFirst_le_iff {β x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    millsIntervalFirst β x ≤ n ↔ x ^ β < (n : ℝ) := by
  exact (Nat.succ_le_iff).trans (Nat.floor_lt (Real.rpow_nonneg hx β))

theorem lt_millsIntervalStop_iff (β x : ℝ) (n : ℕ) :
    n < millsIntervalStop β x ↔ (n : ℝ) < (x + 1) ^ β - 1 := Nat.lt_ceil

theorem powerPairInInterval_iff_indices {β x : ℝ} (hx : 0 ≤ x) (h n : ℕ) :
    PowerPairInInterval β h x n ↔
      millsIntervalFirst β x ≤ n ∧ n + 2 * h < millsIntervalStop β x := by
  rw [millsIntervalFirst_le_iff hx, lt_millsIntervalStop_iff]
  rfl

/-- A larger family where only the starting integer must lie in the interval. -/
def millsStartingRoughPairs (β : ℝ) (r h : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (millsIntervalStop β x)).filter (fun n =>
    x ^ β < (n : ℝ) ∧ RoughAtReal (millsPaperRoughCutoff β r x) n ∧
      RoughAtReal (millsPaperRoughCutoff β r x) (n + 2 * h))

theorem mem_millsStartingRoughPairs {β x : ℝ} {r h n : ℕ} :
    n ∈ millsStartingRoughPairs β r h x ↔
      (x ^ β < (n : ℝ) ∧ (n : ℝ) < (x + 1) ^ β - 1) ∧
      RoughAtReal (millsPaperRoughCutoff β r x) n ∧
      RoughAtReal (millsPaperRoughCutoff β r x) (n + 2 * h) := by
  classical
  simp only [millsStartingRoughPairs, Finset.mem_filter, Finset.mem_range,
    lt_millsIntervalStop_iff]
  tauto

theorem millsRoughPairs_subset_starting (β x : ℝ) (r h : ℕ) :
    millsRoughPairs β r h x ⊆ millsStartingRoughPairs β r h x := by
  intro n hn
  have hd := mem_millsRoughPairs.mp hn
  exact mem_millsStartingRoughPairs.mpr ⟨powerPairInInterval_left hd.1, hd.2⟩

theorem millsRoughPairs_eq_image {β x : ℝ} (hx : 0 ≤ x) (r h : ℕ) :
    millsRoughPairs β r h x =
      (roughPairIndexSet (millsPaperRoughCutoff β r x) h (millsIntervalFirst β x)
        (millsPairLength β h x)).image (fun t => millsIntervalFirst β x + t) := by
  classical
  ext n
  rw [mem_millsRoughPairs, powerPairInInterval_iff_indices hx]
  simp only [Finset.mem_image, mem_roughPairIndexSet, millsPairLength]
  constructor
  · rintro ⟨⟨ha, hb⟩, hr⟩
    refine ⟨n - millsIntervalFirst β x, ⟨by omega, ?_⟩, by omega⟩
    simpa only [Nat.add_sub_of_le ha] using hr
  · rintro ⟨t, ⟨ht, hr⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, hr⟩

theorem millsStartingRoughPairs_eq_image {β x : ℝ} (hx : 0 ≤ x) (r h : ℕ) :
    millsStartingRoughPairs β r h x =
      (roughPairIndexSet (millsPaperRoughCutoff β r x) h (millsIntervalFirst β x)
        (millsStartingLength β x)).image (fun t => millsIntervalFirst β x + t) := by
  classical
  ext n
  rw [mem_millsStartingRoughPairs, ← millsIntervalFirst_le_iff hx,
    ← lt_millsIntervalStop_iff]
  simp only [Finset.mem_image, mem_roughPairIndexSet, millsStartingLength]
  constructor
  · rintro ⟨⟨ha, hb⟩, hr⟩
    refine ⟨n - millsIntervalFirst β x, ⟨by omega, ?_⟩, by omega⟩
    simpa only [Nat.add_sub_of_le ha] using hr
  · rintro ⟨t, ⟨ht, hr⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, hr⟩

theorem millsRoughPairs_card_eq_indices {β x : ℝ} (hx : 0 ≤ x) (r h : ℕ) :
    (millsRoughPairs β r h x).card =
      (roughPairIndexSet (millsPaperRoughCutoff β r x) h (millsIntervalFirst β x)
        (millsPairLength β h x)).card := by
  rw [millsRoughPairs_eq_image hx]
  exact Finset.card_image_of_injective _ (by intros a b hab; exact Nat.add_left_cancel hab)

theorem millsStartingRoughPairs_card_eq_indices {β x : ℝ} (hx : 0 ≤ x) (r h : ℕ) :
    (millsStartingRoughPairs β r h x).card =
      (roughPairIndexSet (millsPaperRoughCutoff β r x) h (millsIntervalFirst β x)
        (millsStartingLength β x)).card := by
  rw [millsStartingRoughPairs_eq_image hx]
  exact Finset.card_image_of_injective _ (by intros a b hab; exact Nat.add_left_cancel hab)

theorem filter_range_card_le_trim_add (P : ℕ → Prop) [DecidablePred P] (L k : ℕ) :
    ((Finset.range L).filter P).card ≤ ((Finset.range (L - k)).filter P).card + k := by
  let S := (Finset.range L).filter P
  let T := (Finset.range (L - k)).filter P
  have hsub : T ⊆ S := by
    intro n hn
    simp only [T, S, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  have htail : S \ T ⊆ Finset.Ico (L - k) L := by
    intro n hn
    simp only [S, T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico] at hn ⊢
    constructor
    · by_contra hh
      exact hn.2 ⟨by omega, hn.1.2⟩
    · exact hn.1.1
  have hb := Finset.card_le_card htail
  rw [Nat.card_Ico] at hb
  have he := Finset.card_sdiff_add_card_eq_card hsub
  change S.card ≤ T.card + k
  omega

/-- The precise finite endpoint loss, before any asymptotic argument. -/
theorem millsStartingRoughPairs_card_le_pair_add_shift {β x : ℝ} (hx : 0 ≤ x) (r h : ℕ) :
    (millsStartingRoughPairs β r h x).card ≤ (millsRoughPairs β r h x).card + 2 * h := by
  classical
  rw [millsStartingRoughPairs_card_eq_indices hx, millsRoughPairs_card_eq_indices hx,
    millsPairLength_eq_sub]
  exact filter_range_card_le_trim_add _ _ _

end
end TwinJacobsthal
