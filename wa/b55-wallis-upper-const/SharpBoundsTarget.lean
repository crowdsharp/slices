import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Wallis–Kazarinoff Central Binomial Upper Bound:
    for all `n ≥ 1`, `C(2n, n) / 4^n ≤ 1 / √(π (n + C))` (exact `C = 1/4`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n ≤ 1 / Real.sqrt (Real.pi * ((n : ℝ) + C))

end SharpBounds

namespace SharpBounds

open Filter
open scoped Topology

private noncomputable def binomialRatio (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / 4^n

private theorem ratioPos (n : ℕ) : 0 < binomialRatio n :=
  div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos n)) (by positivity)

private theorem ratioStep (n : ℕ) :
    binomialRatio (n+1) = binomialRatio n * (2*(n:ℝ)+1)/(2*(n:ℝ)+2) := by
  have h : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) =
      2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : 0 < (n:ℝ)+1 := by positivity
  have h2 : 0 < 2*(n:ℝ)+2 := by positivity
  unfold binomialRatio
  rw [pow_succ]
  field_simp [h2.ne']
  linear_combination 2*h

private theorem ratioWallis (n : ℕ) :
    Real.Wallis.W n * (2*(n:ℝ)+1) * binomialRatio n ^ 2 = 1 := by
  induction n with
  | zero => simp [Real.Wallis.W,binomialRatio]
  | succ n ih =>
    let x : ℝ := n
    have h0 : 0 ≤ x := Nat.cast_nonneg _
    have h1 : 0 < 2*x+1 := by positivity
    have h2 : 0 < 2*x+2 := by positivity
    have h3 : 0 < 2*x+3 := by positivity
    rw [Real.Wallis.W_succ, ratioStep, Nat.cast_succ]
    change Real.Wallis.W n * ((2*x+2)/(2*x+1)*((2*x+2)/(2*x+3))) *
      (2*(x+1)+1) * (binomialRatio n*(2*x+1)/(2*x+2))^2 = 1
    calc
      _ = Real.Wallis.W n * (2*x+1) * binomialRatio n^2 := by
        field_simp [h1.ne', h2.ne', h3.ne'] <;> ring
      _ = _ := ih

private noncomputable def normalized (c : ℝ) (n : ℕ) : ℝ :=
  binomialRatio n^2 * ((n:ℝ)+c)

private theorem normalizedLimit (c : ℝ) :
    Tendsto (normalized c) atTop (𝓝 (1/Real.pi)) := by
  have hden : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop := by
    refine Tendsto.atTop_add ?_ tendsto_const_nhds
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have ht := (tendsto_const_nhds (x := (1/2:ℝ))).add
    ((tendsto_const_nhds (x := c-1/2)).div_atTop hden)
  rw [add_zero] at ht
  have hdiv := ht.div Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  rw [show (1/2:ℝ)/(Real.pi/2) = 1/Real.pi by
    field_simp [Real.pi_ne_zero]] at hdiv
  refine hdiv.congr fun n => ?_
  change ((1/2:ℝ)+(c-1/2)/(2*(n:ℝ)+1))/Real.Wallis.W n = normalized c n
  have h1 : (0:ℝ)<2*(n:ℝ)+1 := by positivity
  have hw := Real.Wallis.W_pos n
  have hratio : binomialRatio n^2 = 1/(Real.Wallis.W n*(2*(n:ℝ)+1)) := by
    apply (eq_div_iff (mul_pos hw h1).ne').2
    simpa only [mul_comm (binomialRatio n^2)] using ratioWallis n
  unfold normalized
  rw [hratio]
  field_simp [h1.ne',hw.ne'] <;> ring

private theorem normalizedStep (c : ℝ) (n : ℕ) :
    normalized c (n+1) - normalized c n =
      binomialRatio n^2 * ((1-4*c)*(n:ℝ)+(1-3*c))/(2*(n:ℝ)+2)^2 := by
  have h2 : 0 < 2*(n:ℝ)+2 := by positivity
  unfold normalized
  rw [ratioStep, Nat.cast_succ]
  field_simp [h2.ne']
  <;> ring

private theorem reciprocalSq {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (1/Real.sqrt (Real.pi*((n:ℝ)+c)))^2 =
      1/(Real.pi*((n:ℝ)+c)) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem target_bound : target_pred (1/4) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  change binomialRatio n ≤ 1/Real.sqrt (Real.pi*((n:ℝ)+1/4))
  apply (sq_le_sq₀ (ratioPos n).le (by positivity)).1
  rw [reciprocalSq (by norm_num : (0:ℝ) ≤ 1/4) hn]
  have hm : Monotone (normalized (1/4)) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [← sub_nonneg, normalizedStep]
    norm_num
    positivity
  have hh := hm.ge_of_tendsto (normalizedLimit (1/4)) n
  have hs := (le_div_iff₀ Real.pi_pos).1 hh
  apply (le_div_iff₀ (by positivity)).2
  unfold normalized at hs
  convert hs using 1 <;> ring

end SharpBounds

#print axioms SharpBounds.target_bound
