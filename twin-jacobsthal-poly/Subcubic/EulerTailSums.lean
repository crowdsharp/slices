import Subcubic.EulerTailSteps

/-! Uniform finite tail bounds from the two telescoping comparisons. -/
namespace Subcubic
open scoped BigOperators

theorem sum_Ico_le_telescope {f g : ℕ → ℝ} {lo hi : ℕ} (hhi : lo ≤ hi)
    (hstep : ∀ k, lo ≤ k → f k ≤ g k-g (k+1)) :
    (∑ k ∈ Finset.Ico lo hi, f k) ≤ g lo-g hi := by
  induction hi, hhi using Nat.le_induction with
  | base => simp
  | succ hi hhi ih =>
    rw [Finset.sum_Ico_succ_top hhi]
    have h := hstep hi hhi
    linarith

theorem finite_sum_le_telescope {f g : ℕ → ℝ} {lo : ℕ} (s : Finset ℕ)
    (hmin : ∀ k ∈ s, lo ≤ k) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, lo ≤ k → 0 ≤ g k)
    (hstep : ∀ k, lo ≤ k → f k ≤ g k-g (k+1)) :
    (∑ k ∈ s, f k) ≤ g lo := by
  let hi := lo+s.sup id+1
  have hsub : s ⊆ Finset.Ico lo hi := by
    intro k hk
    refine Finset.mem_Ico.mpr ⟨hmin k hk,?_⟩
    have hh : k ≤ s.sup id := Finset.le_sup (f := id) hk
    dsimp [hi]
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf k)
  have h2 := sum_Ico_le_telescope (by dsimp [hi]; omega : lo ≤ hi) hstep
  have h3 := hg hi (by dsimp [hi]; omega)
  linarith

theorem eulerTailOneTerm_nonneg (k : ℕ) : 0 ≤ eulerTailOneTerm k := by
  unfold eulerTailOneTerm
  positivity

theorem eulerTailSqrtTerm_nonneg (k : ℕ) : 0 ≤ eulerTailSqrtTerm k := by
  unfold eulerTailSqrtTerm
  positivity

theorem eulerTailOne_sum_le (s : Finset ℕ) (hmin : ∀ k ∈ s, 1861 ≤ k) :
    (∑ k ∈ s, eulerTailOneTerm k) ≤ (1/3721:ℝ) := by
  have h := finite_sum_le_telescope (f := eulerTailOneTerm)
    (g := fun k => 1/(2*(k:ℝ)-1)) s hmin eulerTailOneTerm_nonneg
    (fun k hk => by
      have hkR : (1861:ℝ) ≤ k := by exact_mod_cast hk
      exact div_nonneg (by norm_num) (by linarith))
    (fun k hk => (eulerTailOneTerm_step (by omega)).le)
  norm_num at h ⊢
  exact h

theorem eulerTailSqrt_sum_le (s : Finset ℕ) (hmin : ∀ k ∈ s, 1861 ≤ k) :
    (∑ k ∈ s, eulerTailSqrtTerm k) ≤ (2/61:ℝ) := by
  have h := finite_sum_le_telescope (f := eulerTailSqrtTerm)
    (g := fun k => 2/Real.sqrt (2*(k:ℝ)-1)) s hmin eulerTailSqrtTerm_nonneg
    (fun k _ => by positivity) (fun k hk => (eulerTailSqrtTerm_step (by omega)).le)
  have hs : Real.sqrt (3721:ℝ) = 61 := by
    rw [show (3721:ℝ)=61^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 61)]
  norm_num only [Nat.cast_ofNat] at h
  norm_num [hs] at h ⊢
  exact h

end Subcubic
