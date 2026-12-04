import Pass110.PrimeTest
import Pass110.LogBounds

namespace Subcubic.Pass110
open Oppermann

def exactDensity (n : ℕ) : ℚ := ∏ p ∈ Pass106.primePrefix n, (1-1/(p:ℚ))

theorem exact_succ (n : ℕ) : exactDensity (n+1) =
    if n.Prime then (1-1/(n:ℚ))*exactDensity n else exactDensity n := by
  by_cases h : n.Prime <;> simp [exactDensity,Pass106.primePrefix,Finset.range_succ,Finset.filter_insert,h]

def scale : ℚ := 10^12
def whole (q : ℚ) : ℤ := q.num / (q.den:ℤ)
def down (a : ℚ) : ℚ := (whole (a*scale):ℤ)/scale
def up (a : ℚ) : ℚ := ((whole (a*scale):ℤ)+1:ℚ)/scale

theorem rounded_pair (a : ℚ) : down a ≤ a ∧ a ≤ up a := by
  have hs : 0 < scale := by norm_num [scale]
  unfold down up whole
  rw [← Rat.floor_def]
  exact ⟨(div_le_iff₀ hs).mpr (Int.floor_le _),(le_div_iff₀ hs).mpr (Int.lt_floor_add_one _).le⟩

structure Scan where
  lo : ℚ
  hi : ℚ
  ok : Bool
deriving DecidableEq, Repr

def advance (B : ℚ) (n : ℕ) (s : Scan) : Scan :=
  if primeFlag n then
    let r := 1-1/(n:ℚ)
    ⟨down (r*s.lo),up (r*s.hi), s.ok && decide (n < 3 ∨ s.hi*upperLog n ≤ B)⟩
  else s

def run (B : ℚ) (a : ℕ) : ℕ → Scan → Scan
  | 0, s => s
  | k+1,s => advance B (a+k) (run B a k s)

structure Valid (B : ℚ) (n : ℕ) (s : Scan) : Prop where
  low : s.lo ≤ exactDensity n
  high : exactDensity n ≤ s.hi
  history : s.ok = true → ∀ p : ℕ, p.Prime → 3 ≤ p → p < n →
    sieveDensity p*Real.log p ≤ (B:ℝ)

theorem valid_start (B : ℚ) : Valid B 0 ⟨1,1,true⟩ := by
  constructor
  · simp [exactDensity,Pass106.primePrefix]
  · simp [exactDensity,Pass106.primePrefix]
  · intro _ p _ _ h; omega

theorem valid_next {B : ℚ} {n : ℕ} {s : Scan} (hn : n ≤ 20000000) (hs : Valid B n s) :
    Valid B (n+1) (advance B n s) := by
  by_cases h : n.Prime
  · have hflag := (primeFlag_spec hn).mpr h
    have hr : (0:ℚ) ≤ 1-1/(n:ℚ) := by
      have : (1:ℚ) ≤ n := by exact_mod_cast h.one_lt.le
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr this)
    constructor
    · rw [advance,if_pos hflag,exact_succ,if_pos h]
      exact (rounded_pair _).1.trans (mul_le_mul_of_nonneg_left hs.low hr)
    · rw [advance,if_pos hflag,exact_succ,if_pos h]
      exact (mul_le_mul_of_nonneg_left hs.high hr).trans (rounded_pair _).2
    · intro hok p hp hp3 hpn
      simp only [advance,if_pos hflag,Bool.and_eq_true,decide_eq_true_eq] at hok
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hpn) with hlt|rfl
      · exact hs.history hok.1 p hp hp3 hlt
      have hv := hok.2.resolve_left (by omega)
      have hD : sieveDensity p ≤ (s.hi:ℝ) := by
        rw [Pass106.density_nat]
        exact_mod_cast hs.high
      have hh : 0 ≤ (s.hi:ℝ) := (sieveDensity_pos _).le.trans hD
      exact (mul_le_mul hD (log_bounds p hp.pos).2
        (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) hh).trans (by exact_mod_cast hv)
  · have hf : primeFlag n = false := Bool.eq_false_iff.mpr (fun hh => h ((primeFlag_spec hn).mp hh))
    constructor
    · simpa only [advance,hf,Bool.false_eq_true,if_false,exact_succ,if_neg h] using hs.low
    · simpa only [advance,hf,Bool.false_eq_true,if_false,exact_succ,if_neg h] using hs.high
    · intro hok p hp hp3 hpn
      have hpne : p ≠ n := by rintro rfl; exact h hp
      exact hs.history (by simpa [advance,hf] using hok) p hp hp3 (by omega)

theorem valid_run {B : ℚ} {a k : ℕ} {s t : Scan} (hs : Valid B a s)
    (hmax : a+k ≤ 20000000) (ht : run B a k s = t) : Valid B (a+k) t := by
  subst t
  induction k with
  | zero => exact hs
  | succ k ih => exact valid_next (n:=a+k) (by omega) (ih (by omega))

end Subcubic.Pass110
