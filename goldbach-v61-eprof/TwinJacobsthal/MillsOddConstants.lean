import TwinJacobsthal.MillsPairedConstants

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- The ordinary odd almost-prime class does not impose squarefreeness. -/
def OddAlmostPrime (r n : ℕ) : Prop := AlmostPrime r n ∧ Odd n

def millsOddAlmostPrimePairs (β : ℝ) (r h : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (millsRoughPairs β r h x).filter (fun n =>
    OddAlmostPrime r n ∧ OddAlmostPrime r (n + 2 * h))

theorem mem_millsOddAlmostPrimePairs {β x : ℝ} {r h n : ℕ} :
    n ∈ millsOddAlmostPrimePairs β r h x ↔ n ∈ millsRoughPairs β r h x ∧
      OddAlmostPrime r n ∧ OddAlmostPrime r (n + 2 * h) := by
  classical
  exact Finset.mem_filter

theorem millsOddAlmostPrimePairs_eventually_eq_rough {β : ℝ} (hβ : 1 ≤ β) (r h : ℕ) :
    ∀ᶠ x : ℝ in atTop, millsOddAlmostPrimePairs β r h x = millsRoughPairs β r h x := by
  classical
  filter_upwards [millsRoughPairs_eventually_almostPrime hβ r h] with x hx
  ext n
  simp only [mem_millsOddAlmostPrimePairs]
  exact ⟨fun hn => hn.1, fun hn => ⟨hn, hx n hn⟩⟩

/-- No loss of the count constant is needed for the ordinary odd class. -/
theorem mills_oddAlmostPrimePairs_count {β c : ℝ} (hβ : 1 ≤ β) (r h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ)) :
    ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsOddAlmostPrimePairs β r h x).card : ℝ) := by
  filter_upwards [hraw, millsOddAlmostPrimePairs_eventually_eq_rough hβ r h] with x hx he
  simpa only [he] using hx

def millsOddPairedConstants (β : ℝ) (r h : ℕ) : Set ℝ :=
  {θ | 1 < θ ∧ ∀ m : ℕ, 1 ≤ m →
    OddAlmostPrime r ⌊θ ^ (β ^ m)⌋₊ ∧ OddAlmostPrime r (⌊θ ^ (β ^ m)⌋₊ + 2 * h)}

/-- Assuming the raw count, the ordinary odd-class construction only needs
β>1. In particular it does not inherit the squarefree threshold β>3/2. -/
theorem mills_oddPairedConstants_uncountable {β c : ℝ} (hβ : 1 < β) (hc : 0 < c)
    (r h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ)) :
    ¬ (millsOddPairedConstants β r h).Countable := by
  have ht := eventually_two_of_powerLog_lower (millsOddAlmostPrimePairs β r h)
    (by linarith : 0 < β - 1) hc (mills_oddAlmostPrimePairs_count hβ.le r h hraw)
  obtain ⟨R, hR⟩ := ht.exists_forall_of_atTop
  let N : ℕ := max 2 ⌈R⌉₊
  apply mills_constants_uncountable_of_two_choices
    (P := fun n => OddAlmostPrime r n ∧ OddAlmostPrime r (n + 2 * h)) hβ
    (show 2 ≤ N from le_max_left _ _)
  intro a ha
  have hRa : R ≤ (a : ℝ) := (Nat.le_ceil R).trans
    (Nat.cast_le.mpr ((le_max_right 2 ⌈R⌉₊).trans ha))
  obtain ⟨b₀, hb₀, b₁, hb₁, hne⟩ := Finset.one_lt_card.mp (hR a hRa)
  refine ⟨b₀, b₁, hne, ?_, ?_⟩
  · have hd := mem_millsOddAlmostPrimePairs.mp hb₀
    have hi := powerPairInInterval_left (mem_millsRoughPairs.mp hd.1).1
    exact ⟨hd.2, hi.1, by linarith [hi.2]⟩
  · have hd := mem_millsOddAlmostPrimePairs.mp hb₁
    have hi := powerPairInInterval_left (mem_millsRoughPairs.mp hd.1).1
    exact ⟨hd.2, hi.1, by linarith [hi.2]⟩

/-- The ordinary odd-class conclusion in the exponent range of the latest
supplied manuscript. The raw interval-sieve count remains explicit. -/
theorem mills_oddPairedConstants_uncountable_paper {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsSieveThreshold r < β) (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ)) :
    ¬ (millsOddPairedConstants β r h).Countable :=
  mills_oddPairedConstants_uncountable ((millsSieveThreshold_gt_one hr).trans hβ) hc r h hraw

theorem millsPairedConstants_subset_odd (β : ℝ) (r h : ℕ) :
    millsPairedConstants β r h ⊆ millsOddPairedConstants β r h := by
  intro θ hθ
  refine ⟨hθ.1, ?_⟩
  intro m hm
  have hh := hθ.2 m hm
  exact ⟨⟨hh.1.1, hh.1.2.1⟩, ⟨hh.2.1, hh.2.2.1⟩⟩

end
end TwinJacobsthal
