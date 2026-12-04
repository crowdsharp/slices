import Pass72Weights
import Pass71Counts
import Mathlib.Tactic.FieldSimp

namespace TwinBrunSieve.Certificate72
open Certificate70 Certificate71

theorem sum_step_bound {a b : Nat} (hab : a ≤ b) (F : Nat → ℝ) (cap : ℝ)
    (hstep : ∀ n, a ≤ n → n < b → F (n+1)-F n ≤ if (n+1).Prime then cap else 0) :
    F b - F a ≤ ((countHead b:ℝ)-(countHead a:ℝ))*cap := by
  have aux (k : Nat) (hk : a+k ≤ b) :
      F (a+k)-F a ≤ ((countHead (a+k):ℝ)-(countHead a:ℝ))*cap := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ih (by omega)
      have hs := hstep (a+k) (by omega) (by omega)
      rw [show a+(k+1)=a+k+1 by omega, countHead]
      by_cases hp : (a+k+1).Prime
      · rw [if_pos hp] at hs ⊢
        push_cast
        linarith only [h,hs]
      · rw [if_neg hp] at hs ⊢
        push_cast
        linarith only [h,hs]
  simpa only [Nat.add_sub_of_le hab] using aux (b-a) (by omega)

theorem prime_count_cap {a b C : Nat} (hc : countHead b ≤ countHead a+C) :
    (countHead b:ℝ)-(countHead a:ℝ) ≤ C := by
  have h : (countHead b:ℝ) ≤ countHead a+(C:ℝ) := by exact_mod_cast hc
  linarith

theorem factor_succ {n : Nat} (hn : 3 ≤ n) :
    prefixFactor (n+1) = 1-1/(n:ℝ)^2 := by
  rw [prefixFactor,if_neg (by omega : n+1≠2)]
  have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  push_cast
  rw [show (n:ℝ)+1-1=n by ring]
  field_simp [h.ne'] <;> ring

theorem prefix_three : twinPrefix 3 = (3/4:ℝ) := by
  norm_num [twinPrefix,Finset.prod_range_succ,prefixFactor,Nat.prime_three,Nat.not_prime_zero,Nat.not_prime_one]

theorem product_loss {a b C loss : Nat} (ha : 5 ≤ a) (hab : a ≤ b)
    (hcount : countHead b ≤ countHead a+C) (bound : C*10^15 ≤ loss*(a-1)^2) :
    twinPrefix a-twinPrefix b ≤ (3/4:ℝ)*((loss:ℝ)/10^15) := by
  let A : ℝ := a
  have hA : (5:ℝ)≤A := by dsimp [A]; exact_mod_cast ha
  have hpos : 0<A-1 := by linarith
  have px := sum_step_bound hab (fun n => -twinPrefix n) ((3/4)/(A-1)^2) (by
    intro n hn _
    change -twinPrefix (n+1) - -twinPrefix n ≤ _
    rw [twinPrefix_step]
    by_cases hp : (n+1).Prime
    · simp only [if_pos hp]
      have h3 := twinPrefix_antitone (by omega : 3 ≤ n)
      rw [prefix_three] at h3
      have hAn : A ≤ (n:ℝ) := by dsimp [A]; exact_mod_cast hn
      rw [factor_succ (by omega)]
      calc
        _ = twinPrefix n/(n:ℝ)^2 := by ring
        _ ≤ (3/4)/(n:ℝ)^2 := div_le_div_of_nonneg_right h3 (sq_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hpos)
          (pow_le_pow_left₀ hpos.le (by linarith) 2)
    · simp [hp])
  have hcap := mul_le_mul_of_nonneg_right (prime_count_cap hcount) (by positivity : (0:ℝ) ≤ (3/4)/(A-1)^2)
  have hp : (C:ℝ)*10^15 ≤ (loss:ℝ)*(A-1)^2 := by
    have h : (C:ℝ)*10^15 ≤ (loss:ℝ)*((a-1:Nat):ℝ)^2 := by exact_mod_cast bound
    simpa only [Nat.cast_sub (by omega : 1≤a),Nat.cast_one,A] using h
  have h : (C:ℝ)*((3/4)/(A-1)^2) ≤ (3/4)*((loss:ℝ)/10^15) := by
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hpos)]
    linarith only [hp]
  linarith only [(px.trans hcap).trans h]

end TwinBrunSieve.Certificate72
