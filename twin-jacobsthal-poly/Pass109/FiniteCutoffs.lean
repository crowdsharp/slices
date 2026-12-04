import Pass109.Splice
import Pass109.Global
import Pass107.Global

namespace Subcubic.Pass109
open Oppermann Pass105

def Finite7080 : Prop :=
  FiniteProducts 7080 (113/100000) 20000000
    ((1+69/1000000)*(sieveDensity 20000000*Real.log 20000000))

def Finite100000 : Prop :=
  FiniteProducts 100000 (7/25000) (10^12)
    ((1+39/1000000)*(sieveDensity (10^12)*Real.log (10^12)))

theorem partial_7080_from_reciprocals (hp : ReciprocalPrimeInput) (hf : Finite7080) :
    PartialMertensInput 7080 (113/100000) := by
  apply partial_of_reciprocal_finite (L:=84/5) (η:=106/100000) hp (by norm_num) (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf
  rw [show (20000000:ℝ) = 2*10^7 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [rankin_log_ten_bounds.1,Oppermann.Window2.log_two_bounds.1]

theorem partial_100000_from_reciprocals (hp : ReciprocalPrimeInput) (hf : Finite100000) :
    PartialMertensInput 100000 (7/25000) := by
  apply partial_of_reciprocal_finite (L:=138/5) (η:=24/100000) hp (by norm_num) (by norm_num) _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [rankin_log_ten_bounds.1]

theorem uniform_count_from_reciprocals {f C₂ : ℝ → ℝ}
    (hs : PublishedPrimeSetLowerInput f C₂) (he : LowerEnvelope Real.eulerMascheroniConstant f)
    (hp : ReciprocalPrimeInput) (hf : Finite100000) (hC : C₂ (7/25000) ≤ 110)
    {x β : ℝ} (hx : 1≤x) (hβ : 9/4≤β) (hX : Pass95.windowStart ≤ x^β) :
    (361244027/10000000000:ℝ)*(9/4)*(x^β)^(5/9:ℝ)/Real.log (x^β) <
      (roughSet β x).ncard :=
  Pass107.uniform_count hs he (partial_100000_from_reciprocals hp hf) hC hx hβ hX

end Subcubic.Pass109
