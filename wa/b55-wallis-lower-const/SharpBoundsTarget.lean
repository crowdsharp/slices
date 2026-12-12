import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Wallis–Kazarinoff Central Binomial Lower Bound:
    for all `n ≥ 1`, `1 / √(π (n + C)) ≤ C(2n, n) / 4^n` (exact `C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    1 / Real.sqrt (Real.pi * ((n : ℝ) + C)) ≤ (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n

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

theorem target_bound : target_pred (273239545/1000000000) := by
  let c : ℝ := 273239545/1000000000
  refine ⟨by norm_num, ?_⟩
  intro n hn
  change 1/Real.sqrt (Real.pi*((n:ℝ)+c)) ≤ binomialRatio n
  have hc : 0 < c := by norm_num [c]
  have hnc : 0 < (n:ℝ)+c := by positivity
  apply (sq_le_sq₀ (by positivity) (ratioPos n).le).1
  rw [reciprocalSq hc.le hn]
  have hge : 1/Real.pi ≤ normalized c n := by
    by_cases h : n = 1
    · subst n
      simp only [normalized, binomialRatio]
      norm_num [Nat.centralBinom_eq_two_mul_choose, Nat.choose]
      rw [← one_div]
      apply (div_le_iff₀ Real.pi_pos).2
      have hm := mul_le_mul_of_nonneg_left Real.pi_gt_d20.le
        (show 0 ≤ (1/2:ℝ)^2*(1+c) by positivity)
      norm_num [c] at hm ⊢
      linarith only [hm]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j+2 := ⟨n-2, by omega⟩
      have ha : Antitone (fun j : ℕ => normalized c (j+2)) := by
        apply antitone_nat_of_succ_le
        intro k
        have he : k+1+2 = k+2+1 := by omega
        rw [he, ← sub_nonpos, normalizedStep]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) 
        push_cast
        have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
        dsimp [c]
        linarith only [hk]
      exact ha.le_of_tendsto ((normalizedLimit c).comp (tendsto_add_atTop_nat 2)) j
  apply (div_le_iff₀ (mul_pos Real.pi_pos hnc)).2
  have hh := (div_le_iff₀ Real.pi_pos).1 hge
  unfold normalized at hh
  convert hh using 1 <;> ring

end SharpBounds

#print axioms SharpBounds.target_bound
