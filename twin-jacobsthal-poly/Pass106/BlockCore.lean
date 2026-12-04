import Pass106.Anchor
import Subcubic.RankinEndpointLogs
import Oppermann.GammaEnclosure

namespace Subcubic.Pass106
open Oppermann
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def primePrefix (n : ℕ) := (Finset.range n).filter Nat.Prime

theorem density_nat (n : ℕ) :
    sieveDensity n = ((∏ p ∈ primePrefix n, (1-1/(p:ℚ))) : ℚ) := by
  have h : primeWindow 0 (n:ℝ) = primePrefix n := by
    ext p
    simp only [mem_primeWindow,primePrefix,Finset.mem_filter,Finset.mem_range,
      Nat.cast_lt,Nat.cast_nonneg,true_and]
    exact and_comm
  rw [sieveDensity,h]
  push_cast
  rfl

/-- Downward rounding keeps every intermediate numerator below the scale. -/
def rounded : ℕ → ℕ
  | 0 => 1000000000
  | n+1 => if n.Prime then rounded n * (n-1) / n else rounded n

theorem rounded_le (n : ℕ) :
    (rounded n : ℝ) ≤ 1000000000 * (∏ p ∈ primePrefix n, (1-1/(p:ℝ))) := by
  induction n with
  | zero => simp [rounded,primePrefix]
  | succ n ih =>
    classical
    by_cases hn : n.Prime
    · have h0 : (0:ℝ) < n := by exact_mod_cast hn.pos
      have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne_zero
      have hdiv : rounded n * (n-1) / n * n ≤ rounded n * (n-1) := Nat.div_mul_le_self _ _
      have hd : (↑(rounded n * (n-1) / n) : ℝ) * n ≤ ↑(rounded n) * (↑n-1) := by
        exact_mod_cast hdiv
      have hf : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one h0).mpr (by exact_mod_cast h1))
      have hh := mul_le_mul_of_nonneg_right ih hf
      have hq := (le_div_iff₀ h0).mpr hd
      have he : (↑(rounded n):ℝ)*(↑n-1)/↑n = ↑(rounded n)*(1-1/↑n) := by field_simp <;> ring
      rw [he] at hq
      simpa [rounded, hn, primePrefix,Finset.range_succ,Finset.filter_insert,
        Finset.prod_insert, mul_left_comm,mul_comm,mul_assoc] using hq.trans hh
    · simpa [rounded,hn,primePrefix,Finset.range_succ,Finset.filter_insert] using ih


def runBlock (a : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k+1, r => let v := runBlock a k r
              if (a+k).Prime then v*(a+k-1)/(a+k) else v

theorem joinBlock (a k r v : ℕ) (ha : rounded a = r) (hb : runBlock a k r = v) :
    rounded (a+k) = v := by
  suffices h : rounded (a+k) = runBlock a k (rounded a) by simpa only [h,ha] using hb
  clear ha hb
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if (a+k).Prime then rounded (a+k)*(a+k-1)/(a+k) else rounded (a+k)) = _
    rw [ih]
    rfl

end Subcubic.Pass106
