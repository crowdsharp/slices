import TwinJacobsthal.MillsBinaryTree

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- A positive power divided by log squared eventually supplies two choices
in every family with a positive lower-bound constant. -/
theorem eventually_two_of_powerLog_lower {ι : Type*} (S : ℝ → Finset ι)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hcount : ∀ᶠ x : ℝ in atTop, c * powerLogScale b x ≤ ((S x).card : ℝ)) :
    ∀ᶠ x : ℝ in atTop, 1 < (S x).card := by
  have he := (power_isLittleO_powerLogScale 0 b hb).bound (by linarith : 0 < c / 2)
  filter_upwards [hcount, he, eventually_gt_atTop (1 : ℝ)] with x hx he hx1
  simp only [Real.rpow_zero, norm_one, Real.norm_eq_abs,
    abs_of_pos (powerLogScale_pos b hx1)] at he
  have hh : (1 : ℝ) < (S x).card := by linarith
  exact_mod_cast hh

theorem mills_almostPrimePairs_eventually_two {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∃ a ∈ millsAlmostPrimePairs β r h x,
      ∃ b ∈ millsAlmostPrimePairs β r h x, a ≠ b := by
  have hb : 3 / 2 < β := (le_max_left _ _).trans_lt hβ
  have hh := eventually_two_of_powerLog_lower (millsAlmostPrimePairs β r h)
    (by linarith : 0 < β - 1) (by linarith : 0 < c / 2)
    (mills_almostPrimePairs_count hr hβ hc h hraw)
  exact hh.mono (fun _ hx => Finset.one_lt_card.mp hx)

/-- The actual paired Mills constants: each required natural floor and its
fixed even translate are odd squarefree almost primes, with multiplicity. -/
def millsPairedConstants (β : ℝ) (r h : ℕ) : Set ℝ :=
  {θ | 1 < θ ∧ ∀ m : ℕ, 1 ≤ m →
    OddSquarefreeAlmostPrime r ⌊θ ^ (β ^ m)⌋₊ ∧
      OddSquarefreeAlmostPrime r (⌊θ ^ (β ^ m)⌋₊ + 2 * h)}

/-- Conditional Mills conclusion with no separate nesting, branching,
squarefree-removal, or almost-prime transfer hypotheses. The raw sieve
count is the remaining analytic assumption. -/
theorem mills_pairedConstants_uncountable {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ)) :
    ¬ (millsPairedConstants β r h).Countable := by
  have hb : 3 / 2 < β := (le_max_left _ _).trans_lt hβ
  obtain ⟨R, hR⟩ := (mills_almostPrimePairs_eventually_two hr hβ hc h hraw).exists_forall_of_atTop
  let N : ℕ := max 2 ⌈R⌉₊
  apply mills_constants_uncountable_of_two_choices
    (P := fun n => OddSquarefreeAlmostPrime r n ∧ OddSquarefreeAlmostPrime r (n + 2 * h))
    (by linarith : 1 < β)
    (show 2 ≤ N from le_max_left _ _)
  intro a ha
  have hRa : R ≤ (a : ℝ) := (Nat.le_ceil R).trans
    (Nat.cast_le.mpr ((le_max_right 2 ⌈R⌉₊).trans ha))
  obtain ⟨b₀, hb₀, b₁, hb₁, hne⟩ := hR a hRa
  refine ⟨b₀, b₁, hne, ?_, ?_⟩
  · have hd := mem_millsAlmostPrimePairs.mp hb₀
    have hi := powerPairInInterval_left (mem_millsRoughPairs.mp hd.1).1
    exact ⟨hd.2, hi.1, by linarith [hi.2]⟩
  · have hd := mem_millsAlmostPrimePairs.mp hb₁
    have hi := powerPairInInterval_left (mem_millsRoughPairs.mp hd.1).1
    exact ⟨hd.2, hi.1, by linarith [hi.2]⟩

theorem mills_pairedConstants_exists {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ)) :
    ∃ θ : ℝ, 1 < θ ∧ ∀ m : ℕ, 1 ≤ m →
      OddSquarefreeAlmostPrime r ⌊θ ^ (β ^ m)⌋₊ ∧
        OddSquarefreeAlmostPrime r (⌊θ ^ (β ^ m)⌋₊ + 2 * h) := by
  have hh := mills_pairedConstants_uncountable hr hβ hc h hraw
  have hn : (millsPairedConstants β r h).Nonempty := by
    by_contra he
    exact hh (by rw [Set.not_nonempty_iff_eq_empty.mp he]; exact Set.countable_empty)
  exact hn

end
end TwinJacobsthal
