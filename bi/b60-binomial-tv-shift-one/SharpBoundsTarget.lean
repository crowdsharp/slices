import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Maximum point probability of `Bin(n, 1/2)`: `choose n (n/2) / 2^n ≤ C / √n` for all `n ≥ 1` (`C = √(2/π)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (Nat.choose n (n / 2) : ℝ) / ((2 : ℝ) ^ n) ≤ C / Real.sqrt (n : ℝ)

end SharpBounds

namespace SharpBounds

private noncomputable def central (n : ℕ) : ℝ :=
  (Nat.choose (2*n) n : ℝ) / (4 : ℝ)^n

private theorem central_nonneg (n : ℕ) : 0 ≤ central n := by unfold central; positivity

private theorem wallis_control (n : ℕ) :
    Real.pi * (n:ℝ) * central n ^ 2 ≤ 1 := by
  let A : ℝ := n.factorial
  let B : ℝ := Nat.choose (2*n) n
  let F : ℝ := (2*n).factorial
  let P : ℝ := (4 : ℝ)^n
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B := by dsimp [B]; exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
  have hp : 0 < P := by dsimp [P]; positivity
  have hF : B*A*A = F := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n=n by omega] at hnat
    dsimp [A, B, F]
    exact_mod_cast hnat
  have hpw : (2 : ℝ)^(4*n) = P^2 := by
    rw [show 4*n = (2*n)*2 by omega, pow_mul, pow_mul _ 2 n]
    norm_num [P]
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have h1 : 0 < 2*(n:ℝ)+1 := by positivity
  have h2 : 0 < 2*(n:ℝ)+2 := by positivity
  have hW : Real.Wallis.W n * (central n)^2 * (2*(n:ℝ)+1) = 1 := by
    rw [Real.Wallis.W_eq_factorial_ratio, hpw]
    change P^2 * A^4 / (F^2 * (2*(n:ℝ)+1)) * (B/P)^2 * (2*(n:ℝ)+1) = 1
    rw [← hF]
    field_simp [ha.ne', hb.ne', hp.ne', h1.ne']
  have hw := Real.Wallis.le_W n
  have hscale := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ (central n)^2*(2*(n:ℝ)+1) by positivity)
  have hbound : Real.pi * (central n)^2 * (2*(n:ℝ)+1)^2 ≤ 2*(2*(n:ℝ)+2) := by
    rw [show Real.Wallis.W n * ((central n)^2*(2*(n:ℝ)+1)) = 1 by
      rw [← mul_assoc, hW]] at hscale
    field_simp [h2.ne'] at hscale
    nlinarith only [hscale]
  have hlin : 2*(2*(n:ℝ)+2)*(n:ℝ) ≤ (2*(n:ℝ)+1)^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlin
    (show 0 ≤ Real.pi * (central n)^2 by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(2*(n:ℝ)+2))
  nlinarith only [hmul, hbound]

private theorem from_square {n C R t : ℝ} (hn : 0 < n) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hm : Real.pi * n * R^2 ≤ t) (hc : t ≤ Real.pi * C^2) :
    R ≤ C / Real.sqrt n := by
  apply (le_div_iff₀ (Real.sqrt_pos.2 hn)).2
  apply (sq_le_sq₀ (mul_nonneg hR (Real.sqrt_nonneg _)) hC).1
  rw [mul_pow, Real.sq_sqrt hn.le]
  apply le_of_mul_le_mul_left _ Real.pi_pos
  nlinarith only [hm.trans hc]

private theorem binomial_even (k : ℕ) :
    (Nat.choose (2*k) ((2*k)/2) : ℝ) / (2 : ℝ)^(2*k) = central k := by
  rw [show 2*k/2=k by omega, pow_mul]
  norm_num [central]

private theorem binomial_odd (k : ℕ) :
    (Nat.choose (2*k+1) ((2*k+1)/2) : ℝ) / (2 : ℝ)^(2*k+1) = central (k+1) := by
  have hsym := Nat.choose_symm (show k ≤ 2*k+1 by omega)
  rw [show 2*k+1-k=k+1 by omega] at hsym
  have h := Nat.choose_succ_succ (2*k+1) k
  rw [hsym] at h
  have hc : (Nat.choose (2*(k+1)) (k+1) : ℝ) =
      2*(Nat.choose (2*k+1) k : ℝ) := by
    rw [show 2*(k+1)=2*k+1+1 by omega, h]
    push_cast
    ring
  rw [show (2*k+1)/2=k by omega, central, hc, pow_succ, pow_mul, pow_succ]
  norm_num
  field_simp <;> rw [pow_succ] <;> ring

theorem target_bound : target_pred (797884561/1000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  have hc : 2 ≤ Real.pi * (797884561/1000000000 : ℝ)^2 := by linarith [Real.pi_gt_d20]
  have hm : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨k,hk|hk⟩ : ∃ k : ℕ, n=2*k ∨ n=2*k+1 := ⟨n/2, by omega⟩
  · subst n
    rw [binomial_even]
    apply from_square hm (central_nonneg k) (by norm_num) _ hc
    push_cast
    nlinarith only [wallis_control k]
  · subst n
    rw [binomial_odd]
    apply from_square hm (central_nonneg (k+1)) (by norm_num) _ hc
    have harg : ((2*k+1 : ℕ) : ℝ) ≤ 2*((k+1 : ℕ) : ℝ) := by exact_mod_cast (show 2*k+1≤2*(k+1) by omega)
    have hg := mul_le_mul_of_nonneg_left harg (show 0 ≤ Real.pi * central (k+1)^2 by positivity)
    nlinarith only [hg, wallis_control (k+1)]

end SharpBounds

#print axioms SharpBounds.target_bound
