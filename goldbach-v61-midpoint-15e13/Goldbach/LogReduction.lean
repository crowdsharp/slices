import Goldbach.CertifiedLogTwo
import Mathlib.Data.Nat.Size

/-! Exact bit-length reduction for the positive rational logarithm.
Numerators and denominators are natural numbers; all soundness results
require them to be positive, as does the source routine. -/
namespace Goldbach
namespace Logarithm

structure Reduction where
  num : ℕ
  den : ℕ
  shift : ℤ
  deriving DecidableEq, Repr

/-- Natural size differences express the source's nonnegative shift lengths. -/
def initialReduction (num den : ℕ) : Reduction :=
  let k := (num.size : ℤ)-(den.size : ℤ)
  if den.size ≤ num.size then
    ⟨num, den*2^(num.size-den.size), k⟩
  else ⟨num*2^(den.size-num.size), den, k⟩

def correctReduction (r : Reduction) : Reduction :=
  if 3*r.num < 2*r.den then ⟨2*r.num,r.den,r.shift-1⟩
  else if 4*r.den < 3*r.num then ⟨r.num,2*r.den,r.shift+1⟩
  else r

def reduceRatio (num den : ℕ) : Reduction := correctReduction (initialReduction num den)

theorem size_difference_nonneg {num den : ℕ} (h : den.size ≤ num.size) :
    (num.size : ℤ)-(den.size : ℤ) = ((num.size-den.size : ℕ) : ℤ) := by omega

theorem size_difference_neg {num den : ℕ} (h : ¬den.size ≤ num.size) :
    (num.size : ℤ)-(den.size : ℤ) = -((den.size-num.size : ℕ) : ℤ) := by omega

/-- Identifies the initial model with the signed-index branch and left shifts
used in Python's ln_rat_hi. Nat.size is binary digit length. -/
theorem initialReduction_eq_signed (num den : ℕ) :
    initialReduction num den =
      let k := (num.size : ℤ)-(den.size : ℤ)
      if 0 ≤ k then ⟨num,den <<< k.toNat,k⟩
      else ⟨num <<< (-k).toNat,den,k⟩ := by
  dsimp only [initialReduction]
  by_cases h : den.size ≤ num.size
  · rw [if_pos h, if_pos (by omega), size_difference_nonneg h]
    simp [Nat.shiftLeft_eq]
  · rw [if_neg h, if_neg (by omega), size_difference_neg h]
    simp [Nat.shiftLeft_eq]

theorem pow_size_le_twice {n : ℕ} (hn : 0 < n) : 2^n.size ≤ 2*n := by
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  have hl : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  have he : n.size = (n.size-1)+1 := by omega
  calc
    2^n.size = 2^(n.size-1)*2 := by nth_rw 1 [he]; rw [pow_succ]
    _ ≤ 2*n := by omega

theorem equal_size_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a.size = b.size) :
    a < 2*b ∧ b < 2*a := by
  constructor
  · exact (Nat.lt_size_self a).trans_le (he ▸ pow_size_le_twice hb)
  · have h := Nat.lt_size_self b
    rw [← he] at h
    exact h.trans_le (pow_size_le_twice ha)

theorem initialReduction_positive {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    0 < (initialReduction num den).num ∧ 0 < (initialReduction num den).den := by
  unfold initialReduction
  split_ifs <;> dsimp only <;> constructor <;> positivity

theorem initialReduction_equal_size {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    (initialReduction num den).num.size = (initialReduction num den).den.size := by
  unfold initialReduction
  split_ifs with h
  · simp only
    rw [← Nat.shiftLeft_eq, Nat.size_shiftLeft (ne_of_gt hd)]
    omega
  · simp only
    rw [← Nat.shiftLeft_eq, Nat.size_shiftLeft (ne_of_gt hn)]
    omega

theorem initialReduction_bounds {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    (initialReduction num den).num < 2*(initialReduction num den).den ∧
    (initialReduction num den).den < 2*(initialReduction num den).num :=
  equal_size_bounds (initialReduction_positive hn hd).1 (initialReduction_positive hn hd).2
    (initialReduction_equal_size hn hd)

theorem correctReduction_positive {r : Reduction} (hn : 0 < r.num) (hd : 0 < r.den) :
    0 < (correctReduction r).num ∧ 0 < (correctReduction r).den := by
  unfold correctReduction
  split_ifs
  · exact ⟨by dsimp; omega,hd⟩
  · exact ⟨hn,by dsimp; omega⟩
  · exact ⟨hn,hd⟩

/-- The correction achieves the narrower ratio interval [2/3,4/3]. -/
theorem correctReduction_bounds {r : Reduction}
    (hlo : r.den < 2*r.num) (hhi : r.num < 2*r.den) :
    2*(correctReduction r).den ≤ 3*(correctReduction r).num ∧
    3*(correctReduction r).num ≤ 4*(correctReduction r).den := by
  unfold correctReduction
  split_ifs with hl hh
  · change 2*r.den ≤ 3*(2*r.num) ∧ 3*(2*r.num) ≤ 4*r.den
    omega
  · change 2*(2*r.den) ≤ 3*r.num ∧ 3*r.num ≤ 4*(2*r.den)
    omega
  · exact ⟨by omega,by omega⟩

/-- All reduced positive inputs meet the atanh routine's asserted domain. -/
theorem reduceRatio_domain {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    0 < (reduceRatio num den).num ∧ 0 < (reduceRatio num den).den ∧
    (reduceRatio num den).den ≤ 2*(reduceRatio num den).num ∧
    (reduceRatio num den).num ≤ 2*(reduceRatio num den).den := by
  have hp := correctReduction_positive (initialReduction_positive hn hd).1
    (initialReduction_positive hn hd).2
  have hb := correctReduction_bounds (initialReduction_bounds hn hd).2
    (initialReduction_bounds hn hd).1
  dsimp only [reduceRatio]
  omega

end Logarithm
end Goldbach
