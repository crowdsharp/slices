import TwinJacobsthal.ContourBoundaryExamples

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

/-- Residues retained by the six-wheel. -/
theorem coprime_six_iff_remainders (n : ℕ) : n.Coprime 6 ↔ n%6=1 ∨ n%6=5 := by
  change Nat.gcd n 6=1 ↔ _
  rw [Nat.gcd_comm n 6,Nat.gcd_rec]
  have h := Nat.mod_lt n (by decide : 0<6)
  interval_cases hmod : n%6 <;> decide

/-- Number of integers in [0,N) coprime to six; zero contributes nothing. -/
def wheelCountNat (N : ℕ) : ℕ := ∑ n∈Finset.range N,if n.Coprime 6 then 1 else 0

theorem wheelCountNat_eq_card (N : ℕ) :
    wheelCountNat N=((Finset.range N).filter (fun n => n.Coprime 6)).card := by
  simp [wheelCountNat]

theorem wheelCountNat_succ (N : ℕ) :
    wheelCountNat (N+1)=wheelCountNat N+if N.Coprime 6 then 1 else 0 := by
  exact Finset.sum_range_succ _ _

theorem wheelCountNat_formula (N : ℕ) :
    wheelCountNat N=2*(N/6)+if 2≤N%6 then 1 else 0 := by
  induction N with
  | zero => norm_num [wheelCountNat]
  | succ N ih =>
    rw [wheelCountNat_succ,ih]
    simp only [coprime_six_iff_remainders]
    split_ifs <;> omega

theorem wheelCountNat_discrepancy (N : ℕ) :
    -(2/3:ℝ)≤(wheelCountNat N:ℝ)-(N:ℝ)/3 ∧
      (wheelCountNat N:ℝ)-(N:ℝ)/3≤(1/3:ℝ) := by
  have hrem := Nat.mod_lt N (by decide : 0<6)
  have hdiv := Nat.mod_add_div N 6
  have hr : ((N%6:ℕ):ℝ)<6 := by exact_mod_cast hrem
  have he : ((N%6:ℕ):ℝ)+6*((N/6:ℕ):ℝ)=N := by exact_mod_cast hdiv
  rw [wheelCountNat_formula]
  split_ifs with h
  · have hl : (2:ℝ)≤((N%6:ℕ):ℝ) := by exact_mod_cast h
    have hu : ((N%6:ℕ):ℝ)≤5 := by exact_mod_cast (show N%6≤5 by omega)
    push_cast
    constructor <;> linarith
  · have hl : (0:ℝ)≤((N%6:ℕ):ℝ) := by positivity
    have hu : ((N%6:ℕ):ℝ)≤1 := by exact_mod_cast (show N%6≤1 by omega)
    push_cast
    constructor <;> linarith

def wheelUnit : ArithmeticFunction ℝ := restrictSix (zeta : ArithmeticFunction ℝ)
def wheelReciprocal : ArithmeticFunction ℝ := arithmeticTwist reciprocalWeight wheelUnit
def wheelCount (x : ℝ) : ℝ := contourSum wheelUnit x
def wheelHarmonic (x : ℝ) : ℝ := contourSum wheelReciprocal x

theorem wheelUnit_apply (n : ℕ) : wheelUnit n=if n.Coprime 6 then 1 else 0 := by
  by_cases hn : n=0
  · subst n; norm_num
  · simp only [wheelUnit,restrictSix_apply,natCoe_apply,zeta_apply_ne hn,Nat.cast_one]

theorem wheelReciprocal_apply (n : ℕ) :
    wheelReciprocal n=if n.Coprime 6 then (n:ℝ)⁻¹ else 0 := by
  simp [wheelReciprocal,arithmeticTwist_apply,reciprocalWeight,wheelUnit_apply]

theorem wheelCount_eq_card (x : ℝ) :
    wheelCount x=(((contourBelow x).filter (fun n => n.Coprime 6)).card:ℝ) := by
  simp [wheelCount,contourSum,wheelUnit_apply]

theorem wheelHarmonic_eq_sum (x : ℝ) :
    wheelHarmonic x=∑ n∈(contourBelow x).filter (fun n => n.Coprime 6),(n:ℝ)⁻¹ := by
  simp only [wheelHarmonic,contourSum,wheelReciprocal_apply,Finset.sum_filter]

theorem wheelCount_eq_nat (x : ℝ) : wheelCount x=(wheelCountNat ⌈x⌉₊:ℝ) := by
  rw [wheelCount_eq_card,wheelCountNat_eq_card]
  apply congrArg (fun s : Finset ℕ => (s.card:ℝ))
  ext n
  simp only [Finset.mem_filter,contourBelow,Finset.mem_range]
  constructor
  · rintro ⟨⟨hn,_⟩,hc⟩; exact ⟨hn,hc⟩
  · rintro ⟨hn,hc⟩
    have hn0 : n≠0 := by intro h; subst n; norm_num at hc
    exact ⟨⟨hn,by omega⟩,hc⟩

/-- Uniform sharp endpoint enclosure for the strict real cutoff count. -/
theorem wheelCount_discrepancy {x : ℝ} (hx : 0≤x) :
    -(2/3:ℝ)≤wheelCount x-x/3 ∧ wheelCount x-x/3<(2/3:ℝ) := by
  rw [wheelCount_eq_nat]
  have h := wheelCountNat_discrepancy ⌈x⌉₊
  have hlo := Nat.le_ceil x
  have hhi := Nat.ceil_lt_add_one hx
  constructor <;> linarith

theorem wheelCount_abs_error {x : ℝ} (hx : 0≤x) :
    |wheelCount x-x/3|≤(2/3:ℝ) := by
  rw [abs_le]
  exact ⟨(wheelCount_discrepancy hx).1,(wheelCount_discrepancy hx).2.le⟩

theorem wheelCount_nonneg (x : ℝ) : 0≤wheelCount x := by
  rw [wheelCount_eq_card]; positivity

theorem wheelCount_le {x : ℝ} (hx : 0≤x) : wheelCount x≤x/3+2/3 := by
  have := (wheelCount_discrepancy hx).2
  linarith

end
end TwinJacobsthal
