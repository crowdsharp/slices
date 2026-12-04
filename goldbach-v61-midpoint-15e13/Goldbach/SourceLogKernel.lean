import Goldbach.SourcePowerEvaluation

/-! Supplied bit lengths are proved from powers of two, then used only to
rewrite the unchanged logarithm model. This avoids expensive kernel size reduction. -/
set_option Elab.async false
namespace Goldbach
namespace Logarithm
open FixedPoint

theorem size_eq_of_power_bounds {n k : ℕ} (hk : 0 < k)
    (hl : 2^(k-1) ≤ n) (hu : n < 2^k) : n.size = k := by
  have hlo := Nat.lt_size.mpr hl
  have hhi := Nat.size_le.mpr hu
  omega

def initialWithSizes (num den kn kd : ℕ) : Reduction :=
  let k := (kn : ℤ)-(kd : ℤ)
  if kd ≤ kn then ⟨num,den*2^(kn-kd),k⟩ else ⟨num*2^(kd-kn),den,k⟩

theorem initialWithSizes_eq {num den kn kd : ℕ}
    (hn : num.size = kn) (hd : den.size = kd) :
    initialWithSizes num den kn kd = initialReduction num den := by
  simp only [initialWithSizes,initialReduction,hn,hd]

def rationalLogKernel (num den kn kd : ℕ) : Interval :=
  let r := correctReduction (initialWithSizes num den kn kd)
  rescaleDown (add (scaleInt logTwo r.shift) (atanhEval (10^24) r.num r.den)) (10^9)

theorem rationalLogKernel_eq {num den kn kd : ℕ}
    (hn : num.size = kn) (hd : den.size = kd) :
    rationalLogKernel num den kn kd = lnRat num den := by
  simp only [rationalLogKernel,initialWithSizes_eq hn hd,lnRat,lnRatHi,reduceRatio]

theorem lnInterval_point_eq_lnRat (a : ℤ) :
    lnInterval (point a) = lnRat a.toNat (10^15) := by
  simp only [lnInterval,point,lnRatHiInt,lnRat,rescaleDown]
  rfl

end Logarithm
end Goldbach
