import TwinJacobsthal.SixWheelCount
import Mathlib.Data.Real.Sqrt

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

def hyperbolaLeft (x r : ℝ) : Finset (ℕ×ℕ) :=
  ((contourBelow r)×ˢ(contourBelow x)).filter (fun a => (a.1*a.2:ℕ)<x)
def hyperbolaRight (x r : ℝ) : Finset (ℕ×ℕ) :=
  ((contourBelow x)×ˢ(contourBelow r)).filter (fun a => (a.1*a.2:ℕ)<x)

theorem contourBelow_mono {x y : ℝ} (h : x≤y) : contourBelow x⊆contourBelow y := by
  intro n hn
  obtain ⟨hp,hx⟩ := mem_contourBelow.mp hn
  exact mem_contourBelow.mpr ⟨hp,hx.trans_le h⟩

theorem mem_hyperbolaLeft {a : ℕ×ℕ} {x r : ℝ} :
    a∈hyperbolaLeft x r ↔ a.1∈contourBelow r ∧ a.2∈contourBelow x ∧ (a.1*a.2:ℕ)<x := by
  simp only [hyperbolaLeft,Finset.mem_filter,Finset.mem_product,and_assoc]

theorem mem_hyperbolaRight {a : ℕ×ℕ} {x r : ℝ} :
    a∈hyperbolaRight x r ↔ a.1∈contourBelow x ∧ a.2∈contourBelow r ∧ (a.1*a.2:ℕ)<x := by
  simp only [hyperbolaRight,Finset.mem_filter,Finset.mem_product,and_assoc]

/-- Every point under the strict hyperbola has at least one coordinate below r. -/
theorem hyperbola_union {x r : ℝ} (hr : 0≤r) (hsq : r^2=x) :
    hyperbolaLeft x r∪hyperbolaRight x r=contourPairs x := by
  ext a
  rw [Finset.mem_union,mem_hyperbolaLeft,mem_hyperbolaRight,mem_contourPairs]
  constructor
  · rintro (⟨ha,hb,h⟩|⟨ha,hb,h⟩)
    all_goals exact ⟨(mem_contourBelow.mp ha).1,(mem_contourBelow.mp hb).1,h⟩
  · rintro ⟨ha,hb,hprod⟩
    have hab : a.1∈contourBelow x ∧ a.2∈contourBelow x := by
      have hp := mem_contourPairs.mpr ⟨ha,hb,hprod⟩
      exact Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    by_cases hlt : (a.1:ℝ)<r
    · exact Or.inl ⟨mem_contourBelow.mpr ⟨ha,hlt⟩,hab.2,hprod⟩
    · right
      refine ⟨hab.1,mem_contourBelow.mpr ⟨hb,?_⟩,hprod⟩
      by_contra hb'
      have hmul := mul_le_mul (le_of_not_gt hlt) (le_of_not_gt hb') hr
        (Nat.cast_nonneg a.1 : (0:ℝ)≤a.1)
      have hp : (a.1:ℝ)*(a.2:ℝ)<x := by exact_mod_cast hprod
      nlinarith

/-- The overlap is the entire small square; strict cutoffs exclude a boundary diagonal. -/
theorem hyperbola_inter {x r : ℝ} (hr : 0≤r) (hrx : r≤x) (hsq : r^2=x) :
    hyperbolaLeft x r∩hyperbolaRight x r=(contourBelow r)×ˢ(contourBelow r) := by
  ext a
  rw [Finset.mem_inter,mem_hyperbolaLeft,mem_hyperbolaRight,Finset.mem_product]
  constructor
  · rintro ⟨⟨ha,_,_⟩,⟨_,hb,_⟩⟩; exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    have ha' := mem_contourBelow.mp ha
    have hb' := mem_contourBelow.mp hb
    have hbp : (0:ℝ)<a.2 := by exact_mod_cast hb'.1
    have hmul := (mul_lt_mul_of_pos_right ha'.2 hbp).trans_le
      (mul_le_mul_of_nonneg_left hb'.2.le hr)
    have hprod : (a.1*a.2:ℕ)<x := by
      push_cast
      nlinarith
    exact ⟨⟨ha,contourBelow_mono hrx hb,hprod⟩,
      ⟨contourBelow_mono hrx ha,hb,hprod⟩⟩

theorem hyperbolaLeft_sum (f : ArithmeticFunction ℝ) {x r : ℝ} (hrx : r≤x) :
    (∑ a∈hyperbolaLeft x r,f a.1*f a.2)=
      ∑ n∈contourBelow r,f n*contourSum f (x/(n:ℝ)) := by
  rw [hyperbolaLeft,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_filter,contourBelow_div_filter (contourBelow_mono hrx hn)]
  simp only [contourSum,Finset.mul_sum]

theorem hyperbolaRight_sum (f : ArithmeticFunction ℝ) (x r : ℝ) :
    (∑ a∈hyperbolaRight x r,f a.1*f a.2)=∑ a∈hyperbolaLeft x r,f a.1*f a.2 := by
  apply Finset.sum_bij (fun a _ => a.swap)
  · intro a ha
    rcases mem_hyperbolaRight.mp ha with ⟨ha,hb,h⟩
    exact mem_hyperbolaLeft.mpr ⟨hb,ha,by simpa [Nat.mul_comm] using h⟩
  · intro a _ b _ hab
    exact Prod.swap_injective hab
  · intro b hb
    rcases mem_hyperbolaLeft.mp hb with ⟨ha,hb,h⟩
    exact ⟨b.swap,mem_hyperbolaRight.mpr ⟨hb,ha,by simpa [Nat.mul_comm] using h⟩,rfl⟩
  · intro a _
    exact mul_comm _ _

/-- Symmetric Dirichlet hyperbola identity with exact strict boundary conventions. -/
theorem contourSum_hyperbola (f : ArithmeticFunction ℝ) {x r : ℝ}
    (hr : 0≤r) (hrx : r≤x) (hsq : r^2=x) :
    contourSum (f*f) x=
      2*(∑ n∈contourBelow r,f n*contourSum f (x/(n:ℝ)))-(contourSum f r)^2 := by
  have h := Finset.sum_union_inter (s₁:=hyperbolaLeft x r) (s₂:=hyperbolaRight x r)
    (f:=fun a => f a.1*f a.2)
  rw [hyperbola_union hr hsq,hyperbola_inter hr hrx hsq,
    ← contourSum_mul_pairs,hyperbolaRight_sum,hyperbolaLeft_sum f hrx] at h
  have hprod : (∑ a∈(contourBelow r)×ˢ(contourBelow r),f a.1*f a.2)=(contourSum f r)^2 := by
    rw [Finset.sum_product]
    simp only [contourSum,← Finset.mul_sum,← Finset.sum_mul,pow_two]
  rw [hprod] at h
  linarith

theorem contourSum_hyperbola_sqrt (f : ArithmeticFunction ℝ) {x : ℝ} (hx : 1≤x) :
    contourSum (f*f) x=
      2*(∑ n∈contourBelow (Real.sqrt x),f n*contourSum f (x/(n:ℝ)))-
        (contourSum f (Real.sqrt x))^2 := by
  have hs := Real.sq_sqrt (show 0≤x by linarith)
  have hr := Real.sqrt_nonneg x
  apply contourSum_hyperbola f hr _ hs
  nlinarith

end
end TwinJacobsthal
