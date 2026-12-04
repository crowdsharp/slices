import TwinJacobsthal.RoughAlmostPrime

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- Both members of the fixed-shift pair lie in the manuscript's open interval. -/
def PowerPairInInterval (β : ℝ) (h : ℕ) (x : ℝ) (n : ℕ) : Prop :=
  x ^ β < (n : ℝ) ∧ ((n + 2 * h : ℕ) : ℝ) < (x + 1) ^ β - 1

theorem powerPairInInterval_left {β x : ℝ} {h n : ℕ} (hi : PowerPairInInterval β h x n) :
    x ^ β < (n : ℝ) ∧ (n : ℝ) < (x + 1) ^ β - 1 := by
  exact ⟨hi.1, (Nat.cast_le.mpr (Nat.le_add_right n (2 * h))).trans_lt hi.2⟩

theorem powerPairInInterval_right {β x : ℝ} {h n : ℕ} (hi : PowerPairInInterval β h x n) :
    x ^ β < ((n + 2 * h : ℕ) : ℝ) ∧ ((n + 2 * h : ℕ) : ℝ) < (x + 1) ^ β - 1 := by
  exact ⟨hi.1.trans_le (Nat.cast_le.mpr (Nat.le_add_right n (2 * h))), hi.2⟩

/-- A concrete finite family; the raw lower bound for this family remains open. -/
def millsRoughPairs (β : ℝ) (r h : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range ⌈(x + 1) ^ β - 1⌉₊).filter (fun n =>
    PowerPairInInterval β h x n ∧ RoughAtReal (millsPaperRoughCutoff β r x) n ∧
      RoughAtReal (millsPaperRoughCutoff β r x) (n + 2 * h))

theorem mem_millsRoughPairs {β x : ℝ} {r h n : ℕ} : n ∈ millsRoughPairs β r h x ↔
    PowerPairInInterval β h x n ∧ RoughAtReal (millsPaperRoughCutoff β r x) n ∧
      RoughAtReal (millsPaperRoughCutoff β r x) (n + 2 * h) := by
  classical
  simp only [millsRoughPairs, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hn
    exact ⟨Nat.lt_ceil.mpr (powerPairInInterval_left hn.1).2, hn⟩

def millsAlmostPrimePairs (β : ℝ) (r h : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (millsRoughPairs β r h x).filter (fun n =>
    OddSquarefreeAlmostPrime r n ∧ OddSquarefreeAlmostPrime r (n + 2 * h))

theorem mem_millsAlmostPrimePairs {β x : ℝ} {r h n : ℕ} : n ∈ millsAlmostPrimePairs β r h x ↔
    n ∈ millsRoughPairs β r h x ∧
      OddSquarefreeAlmostPrime r n ∧ OddSquarefreeAlmostPrime r (n + 2 * h) := by
  classical
  exact Finset.mem_filter

theorem millsRoughPairs_eventually_almostPrime {β : ℝ} (hβ : 1 ≤ β) (r h : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ n ∈ millsRoughPairs β r h x,
      (AlmostPrime r n ∧ Odd n) ∧ (AlmostPrime r (n + 2 * h) ∧ Odd (n + 2 * h)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), millsPaperRoughCutoff_eventually_ge_two hβ r]
    with x hx hz
  intro n hn
  have hd := mem_millsRoughPairs.mp hn
  exact ⟨⟨mills_paper_cutoff_almostPrime hβ hx (powerPairInInterval_left hd.1) hd.2.1,
    roughAtReal_odd hz hd.2.1⟩,
    ⟨mills_paper_cutoff_almostPrime hβ hx (powerPairInInterval_right hd.1) hd.2.2,
    roughAtReal_odd hz hd.2.2⟩⟩

theorem millsAlmostPrimePairs_eventually_eq_squarefree {β : ℝ} (hβ : 1 ≤ β) (r h : ℕ) :
    ∀ᶠ x : ℝ in atTop, millsAlmostPrimePairs β r h x =
      (millsRoughPairs β r h x).filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h)) := by
  classical
  filter_upwards [millsRoughPairs_eventually_almostPrime hβ r h] with x hx
  ext n
  simp only [mem_millsAlmostPrimePairs, Finset.mem_filter]
  constructor
  · rintro ⟨hn, ha, hb⟩
    exact ⟨hn, ha.2.2, hb.2.2⟩
  · rintro ⟨hn, ha, hb⟩
    have hd := hx n hn
    exact ⟨hn, ⟨hd.1.1, hd.1.2, ha⟩, ⟨hd.2.1, hd.2.2, hb⟩⟩

/-- Conditional Corollary 4.6(2) interval count: only the concrete raw sieve
lower bound remains assumed. The numerical sieve theorem is not proved here. -/
theorem mills_almostPrimePairs_count {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ)) :
    ∀ᶠ x : ℝ in atTop, (c / 2) * powerLogScale (β - 1) x ≤
      ((millsAlmostPrimePairs β r h x).card : ℝ) := by
  classical
  have hb : 3 / 2 < β := (le_max_left _ _).trans_lt hβ
  have hg := (mills_paper_cutoff_squarefree_count hr hβ hc (millsRoughPairs β r h) h
    (Filter.Eventually.of_forall (fun x n hn =>
      ⟨powerPairInInterval_left (mem_millsRoughPairs.mp hn).1,
        (mem_millsRoughPairs.mp hn).2⟩)) hraw).2
  filter_upwards [hg, millsAlmostPrimePairs_eventually_eq_squarefree (β := β) (by linarith) r h]
    with x hx he
  simpa only [he] using hx

theorem mills_almostPrimePairs_exists {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, PowerPairInInterval β h x n ∧
      OddSquarefreeAlmostPrime r n ∧ OddSquarefreeAlmostPrime r (n + 2 * h) := by
  have hg := mills_almostPrimePairs_count hr hβ hc h hraw
  filter_upwards [hg, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hp : (0 : ℝ) < (millsAlmostPrimePairs β r h x).card :=
    (mul_pos (by linarith : 0 < c / 2) (powerLogScale_pos (β - 1) hx1)).trans_le hx
  have hp' : 0 < (millsAlmostPrimePairs β r h x).card := by exact_mod_cast hp
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hp'
  have hd := mem_millsAlmostPrimePairs.mp hn
  exact ⟨n, (mem_millsRoughPairs.mp hd.1).1, hd.2⟩

end
end TwinJacobsthal
