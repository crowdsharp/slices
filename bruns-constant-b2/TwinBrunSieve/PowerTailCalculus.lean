import TwinBrunSieve.NaturalLogTails
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace TwinBrunSieve
open Set
open scoped BigOperators
set_option maxHeartbeats 1000000

noncomputable def natTailAfter (f : ℕ → ℝ) (N n : ℕ) : ℝ :=
  if N < n then f n else 0

theorem natTailAfter_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (N n : ℕ) :
    0 ≤ natTailAfter f N n := by
  unfold natTailAfter
  split_ifs <;> simp_all

theorem natTailAfter_summable {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    Summable (natTailAfter f N) := by
  apply (hf.indicator (Set.Ioi N)).congr
  intro n
  simp [natTailAfter, Set.indicator]

theorem natTailAfter_tsum_eq_shift {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    (∑' n : ℕ, natTailAfter f N n) = ∑' i : ℕ, f (i+(N+1)) := by
  have h := (natTailAfter_summable hf N).sum_add_tsum_nat_add (N+1)
  have hz : (∑ i ∈ Finset.range (N+1), natTailAfter f N i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [natTailAfter, show ¬ N < i by omega]
  have he : (fun i : ℕ => natTailAfter f N (i+(N+1))) =
      (fun i : ℕ => f (i+(N+1))) := by
    funext i
    simp [natTailAfter, show N < i+(N+1) by omega]
  rw [hz,zero_add,he] at h
  exact h.symm

theorem natTailAfter_tsum_add {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (N : ℕ) :
    (∑' n, natTailAfter (fun n => f n+g n) N n) =
      (∑' n, natTailAfter f N n)+(∑' n, natTailAfter g N n) := by
  have he : natTailAfter (fun n => f n+g n) N =
      fun n => natTailAfter f N n+natTailAfter g N n := by
    funext n
    simp only [natTailAfter]
    split_ifs <;> simp
  rw [he, (natTailAfter_summable hf N).tsum_add (natTailAfter_summable hg N)]

theorem natTailAfter_tsum_mul_left (f : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    (∑' n, natTailAfter (fun n => c*f n) N n) = c*∑' n, natTailAfter f N n := by
  have he : natTailAfter (fun n => c*f n) N = fun n => c*natTailAfter f N n := by
    funext n
    simp only [natTailAfter]
    split_ifs <;> simp
  rw [he,tsum_mul_left]

noncomputable def powerTailPrimitive (r x : ℝ) : ℝ := x^(r+1)/(-r-1)

theorem powerTailPrimitive_nonneg {r x : ℝ} (hr : r < -1) (hx : 0 ≤ x) :
    0 ≤ powerTailPrimitive r x := by
  exact div_nonneg (Real.rpow_nonneg hx _) (by linarith)

theorem powerTailPrimitive_hasDerivAt {r x : ℝ} (hr : r < -1) (hx : 0 < x) :
    HasDerivAt (powerTailPrimitive r) (-(x^r)) x := by
  have h := (Real.hasDerivAt_rpow_const (p:=r+1) (Or.inl (ne_of_gt hx))).div_const (-r-1)
  convert h using 1
  rw [show r+1-1=r by ring]
  have hn : -r-1 ≠ 0 := by linarith
  field_simp
  ring

theorem powerTailAfter_bound {r : ℝ} (hr : r < -1) {N : ℕ} (hN : 0 < N) :
    (∑' n : ℕ, natTailAfter (fun n => (n : ℝ)^r) N n) ≤
      powerTailPrimitive r (N : ℝ) := by
  have hs : Summable (fun n : ℕ => (n : ℝ)^r) := Real.summable_nat_rpow.mpr hr
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [natTailAfter_tsum_eq_shift hs]
  apply shifted_tsum_le_primitive (f:=fun x : ℝ => x^r) (Q:=powerTailPrimitive r) (N:=N) hs
  · intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn hx) hxy (by linarith)
  · intro x hx
    exact powerTailPrimitive_nonneg hr (le_trans hn.le hx)
  · intro x hx
    exact powerTailPrimitive_hasDerivAt hr (lt_of_lt_of_le hn hx)

end TwinBrunSieve
