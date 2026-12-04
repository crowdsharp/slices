import Pass99.Table
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic

namespace Subcubic.Pass104.Numeric
open Pass99
open scoped BigOperators

def factor : Fin 3 → ℚ
  | 0 => 1/2
  | 1 => 2/3
  | 2 => 63/64

def loss : Fin 3 → ℚ
  | 0 => 69315/100000
  | 1 => 41/100
  | 2 => 1/63

def expPartial (t : ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range m, t^j/(j.factorial : ℚ)

def density (n : ℕ) : ℚ :=
  let block : Array ℚ := match n/16 with
    | 0 => #[192/1001, 180525357/1000000000, 171024023/1000000000, 32722803/200000000, 158024681/1000000000, 76504653/500000000, 74487231/500000000, 1454597/10000000, 35554303/250000000, 34836397/250000000, 68438027/500000000, 134718999/1000000000, 66342981/500000000, 130881919/1000000000, 129219833/1000000000, 127640291/1000000000]
    | 1 => #[63106987/500000000, 7805353/62500000, 123672837/1000000000, 12258227/100000000, 15194309/125000000, 120565069/1000000000, 119630057/1000000000, 118728647/1000000000, 58937359/500000000, 117128289/1000000000, 5820809/50000000, 57872973/500000000, 28773857/250000000, 11449783/100000000, 113916673/1000000000, 14170727/125000000]
    | 2 => #[112842731/1000000000, 56169611/500000000, 22371963/200000000, 111402671/1000000000, 110956499/1000000000, 22107847/200000000, 55065749/500000000, 21947417/200000000, 13668941/125000000, 108992467/1000000000, 27164201/250000000, 21666169/200000000, 54005711/500000000, 53850539/500000000, 107401969/1000000000, 107108673/1000000000]
    | 3 => #[106830233/1000000000, 106561267/1000000000, 4252051/40000000, 106049793/1000000000, 52901399/500000000, 26390927/250000000, 52665243/500000000, 26275331/250000000, 104882297/1000000000, 10467539/100000000, 104473153/1000000000, 104274179/1000000000, 104079649/1000000000, 4155807/40000000, 20743141/200000000, 103543047/1000000000]
    | 4 => #[51686481/500000000, 51603181/500000000, 103044059/1000000000, 411547/4000000, 102733373/1000000000, 102583781/1000000000, 102437073/1000000000, 20458783/200000000, 25538721/250000000, 25504611/250000000, 101885843/1000000000, 50878763/500000000, 50815453/500000000, 2537707/25000000, 101387249/1000000000, 101268881/1000000000]
    | 5 => #[12644071/125000000, 50519387/500000000, 50463953/500000000, 100818911/1000000000, 20142257/200000000, 25151367/250000000, 2512579/25000000, 20080671/200000000, 20061033/200000000, 25052333/250000000, 4004601/40000000, 100022579/1000000000, 49966493/500000000, 99844439/1000000000, 24939879/250000000, 99676173/1000000000]
    | 6 => #[24898739/250000000, 6219701/62500000, 19887383/200000000, 99359479/1000000000, 9928343/100000000, 99209243/1000000000, 49568179/500000000, 99064743/1000000000, 98993899/1000000000, 98924281/1000000000, 4942793/50000000, 9878839/100000000, 2468041/25000000, 98656651/1000000000, 1971863/20000000, 12316289/125000000]
    | 7 => #[98468323/1000000000, 49203679/500000000, 98347393/1000000000, 1965761/20000000, 98230197/1000000000, 49086553/500000000, 24529233/250000000, 49030907/500000000, 98007879/1000000000, 48977469/500000000, 9790311/100000000, 97852219/1000000000, 19560421/200000000, 6109547/62500000, 48852007/500000000, 97656139/1000000000]
    | 8 => #[4880449/50000000]
    | _ => #[]
  block.getD (n%16) 0

def err (n : ℕ) : ℚ := (1+(n:ℚ)*(n+1)/2)*(213060/30030)

namespace Low
structure Spec where
  scale : Fin 3
  depth : ℕ
  offset : ℚ
  weight : ℚ

def slope (t : Table) (j : ℕ) := min t.a ((5/9-t.b (j+1))/2)

def charge (v : Spec) : ℚ :=
  ((35*106/64)*v.weight^2*(factor v.scale)^2)/((56/25)*2^v.depth)

/-- A zero upper logarithm permits only a bound valid for arbitrarily large X. -/
def Fits (t : Table) (j : ℕ) (L H : ℚ) (v : Spec) : Prop :=
  let s := slope t j
  let g := 5/9-t.b (j+1)-2*s
  let m := s*L-loss v.scale
  0≤s ∧ 0≤g ∧ v.depth*(69315/100000)≤g*L ∧ 28/10≤m ∧
  (v.weight=3/10 ∨ (14≤m ∧ v.weight=247/1000)) ∧
  (v.offset=117/50 ∨ (49/10≤m ∧ v.offset=249/100) ∨ (14≤m ∧ v.offset=2533/1000)) ∧
  (t.den j≤s ∨ H≠0) ∧ max (t.den j-s) 0*H ≤ v.offset-loss v.scale-charge v

instance (t : Table) (j : ℕ) (L H : ℚ) (v : Spec) : Decidable (Fits t j L H v) := by
  unfold Fits; infer_instance

end Low
namespace High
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
  0<L ∧ 14≤v.s*L-loss v.scale ∧ 0≤v.B ∧ v.s/t.a≤expPartial v.B 11 ∧
  ((d≤0 ∧ d*L≤constantTerm t.a L v) ∨ (H≠0 ∧ 0≤d ∧ d*H≤constantTerm t.a L v))

instance (t : Table) (j : ℕ) (L H : ℚ) (v : Spec) : Decidable (Fits t j L H v) := by
  unfold Fits; infer_instance

end High

inductive Mode where
  | low (v : Low.Spec)
  | high (v : High.Spec)
  | wheel (k : ℕ) (n : Fin 129)

def Fits (t : Table) (j : ℕ) (L H : ℚ) : Mode → Prop
  | .low v => Low.Fits t j L H v
  | .high v => High.Fits t j L H v
  | .wheel k n => 0≤5/9-t.b (j+1) ∧ k*(22315/100000)≤(5/9-t.b (j+1))*L ∧
      (density n+err n/((56/25)*(5/4)^k))*(t.den j*H)≤1

instance (t : Table) (j : ℕ) (L H : ℚ) (v : Mode) : Decidable (Fits t j L H v) := by
  cases v <;> unfold Fits <;> infer_instance

def AllRows (P : ℕ → Prop) (a b : ℕ) := ∀ k : ℕ, a≤k → k<b → P k

theorem of_fin {P : ℕ → Prop} {a b : ℕ} (h : ∀ j : Fin (b-a), P (a+j.val)) :
    AllRows P a b := by
  intro k hl hu
  have ht := h ⟨k-a,by omega⟩
  simpa only [Nat.add_sub_of_le hl] using ht

theorem join {P : ℕ → Prop} {a b c : ℕ} (hl : AllRows P a b) (hr : AllRows P b c) :
    AllRows P a c := by
  intro k hk hu
  by_cases h : k<b
  · exact hl k hk h
  · exact hr k (le_of_not_gt h) hu

end Subcubic.Pass104.Numeric
