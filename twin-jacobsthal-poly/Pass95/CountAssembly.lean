import Pass95.WindowSifting

/-! The remaining window obligations compare the arithmetic constants with
the cardinality of the actual witness set. -/
namespace Subcubic.Pass95

def witnessSet (x : ℝ) : Set ℕ :=
  {a | InPowerInterval (9/4) x a ∧ OddSquarefreeAlmostPrime 2 a ∧ Nat.Coprime a 30030}

noncomputable def countScale (x : ℝ) : ℝ :=
  (9/4) * x ^ ((9/4 : ℝ) - 1) / Real.log (x ^ (9/4 : ℝ))

theorem scale_pos {x : ℝ} (hx : 1 ≤ x) (hX : windowStart ≤ x ^ (9/4 : ℝ)) :
    0 < countScale x := by
  have h1 : (1 : ℝ) < windowStart := by norm_num [windowStart]
  have hlog := Real.log_pos (h1.trans_le hX)
  unfold countScale
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)) hlog

/-- For each window the outstanding analytic inequality is about a concrete
cardinality, scaled exactly as in Theorem 1.1(e). -/
def WindowCountInput : Prop := ∀ (i : Fin 8) (x : ℝ), 1 ≤ x →
  inWindow i (x ^ (9/4 : ℝ)) →
    ((windowTerms i).multiplicity : ℝ) * countScale x ≤ (witnessSet x).ncard

theorem count_floor_of_windows (hw : WindowCountInput) {x : ℝ} (hx : 1 ≤ x)
    (hX : windowStart ≤ x ^ (9/4 : ℝ)) :
    (48534/1000000 : ℝ) * countScale x < (witnessSet x).ncard := by
  have hs := scale_pos hx hX
  apply (lt_div_iff₀ hs).mp
  apply uniform_floor_of_window_bounds hX
  intro i hi
  exact (le_div_iff₀ hs).mpr (hw i x hx hi)

theorem large_rough_of_windows (hw : WindowCountInput) (x : ℝ) (hx : 1 ≤ x)
    (hX : windowStart ≤ x ^ (9/4 : ℝ)) : RoughWitness (9/4) x := by
  have hcount := count_floor_of_windows hw hx hX
  have hpos := mul_pos (by norm_num : (0 : ℝ) < 48534/1000000) (scale_pos hx hX)
  by_contra hn
  have hempty : witnessSet x = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    intro a ha
    exact False.elim (hn ⟨a, ha⟩)
  rw [hempty, Set.ncard_empty, Nat.cast_zero] at hcount
  exact (hpos.trans hcount).false

theorem sharp_rough_iff_of_windows (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18)) (hw : WindowCountInput)
    {x : ℝ} (hx : 1 ≤ x) : RoughWitness (9/4) x ↔ cutoff < x :=
  global_rough_iff_of_large hleg hgap (large_rough_of_windows hw) hx

theorem uniform_rough_of_windows (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18)) (hw : WindowCountInput)
    {x β : ℝ} (hx : 131/50 ≤ x) (hβ : 9/4 ≤ β) : RoughWitness β x :=
  uniform_rough_of_large hleg hgap (large_rough_of_windows hw) (by linarith)
    (cutoff_enclosure.2.trans_le hx) hβ

theorem integer_rough_iff_of_windows (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18)) (hw : WindowCountInput)
    {n : ℕ} (hn : 1 ≤ n) : RoughWitness (9/4) n ↔ 3 ≤ n := by
  rw [sharp_rough_iff_of_windows hleg hgap hw (by exact_mod_cast hn)]
  constructor
  · intro ht
    by_contra! hsmall
    have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    linarith only [cutoff_enclosure.1, ht, hn2]
  · intro h3
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
    linarith only [cutoff_enclosure.2, hn3]

end Subcubic.Pass95
