import Pass99.Table
import Pass102.Scales
import Subcubic.RankinWindowBudgets

namespace Subcubic.Pass103
open Pass99
open Pass102 (factor loss)

structure Spec where
  s : ℚ
  B : ℚ
  depth : ℕ
  scale : Fin 3

def charge (v : Spec) : ℚ :=
  ((35*106/64)*(237/1000)^2*(factor v.scale)^2)/((56/25)*2^v.depth)

def netSlope (a : ℚ) (v : Spec) : ℚ :=
  v.s+(100000/99999)*((v.s-a)*(1-7/25000)-v.s*v.B)

def constantTerm (a L : ℚ) (v : Spec) : ℚ :=
  2628/1000-loss v.scale-charge v-(100000/99999)*
    ((273/100-(1-factor v.scale))*(v.B+7/25000)+(227/100)*(min v.B (12/(a*L))+7/25000))

def Fits (t : Table) (j : ℕ) (L H : ℚ) (v : Spec) : Prop :=
  let g := 5/9-t.b (j+1)-2*v.s
  let d := t.den j-netSlope t.a v
  0<t.a ∧ t.a≤v.s ∧ v.s<2*t.a ∧ 0≤g ∧ v.depth*(69315/100000)≤g*L ∧
  0<L ∧ 14≤v.s*L-loss v.scale ∧ 0≤v.B ∧ v.s/t.a≤rankinExpPartialQ v.B 11 ∧
  ((d≤0 ∧ d*L≤constantTerm t.a L v) ∨ (H≠0 ∧ 0≤d ∧ d*H≤constantTerm t.a L v))

instance (t : Table) (j : ℕ) (L H : ℚ) (v : Spec) : Decidable (Fits t j L H v) := by
  unfold Fits; infer_instance

end Subcubic.Pass103
