import Goldbach.Rung0SourceEndpoints

/-! The exact integer and outward half-integer branches used by all 54
finite DP stages. The Python fallback branch is not modeled here. -/
set_option Elab.async false
set_option maxRecDepth 10000
namespace Goldbach
namespace SourcePower
open FixedPoint

def halfDecade (e : ℕ) : Interval :=
  if e%2=0 then exact (10^15) (10^(e/2)) else
    mulCode (10^15) (exact (10^15) (10^(e/2)))
      (sqrtInterval (10^15) (exact (10^15) 10))

def pow10Fast (e d : ℕ) : Option Interval :=
  if d=1 ∧ e≤120 then some (exact (10^15) (10^e)) else
  if d=2 ∧ e%2=0 ∧ e/2≤120 then some (exact (10^15) (10^(e/2))) else
  if d=2 ∧ 1≤e ∧ e%2=1 ∧ (e-1)/2≤60 then
    some (mulCode (10^15) (exact (10^15) (10^((e-1)/2)))
      (sqrtInterval (10^15) (exact (10^15) 10))) else none

theorem halfDecade_even (k : ℕ) : halfDecade (2*k) = exact (10^15) (10^k) := by
  simp [halfDecade]

theorem halfDecade_odd (k : ℕ) : halfDecade (2*k+1) =
    mulCode (10^15) (exact (10^15) (10^k))
      (sqrtInterval (10^15) (exact (10^15) 10)) := by
  simp [halfDecade,Nat.add_div]

theorem halfDecade_sound (e : ℕ) :
    Contains (10^15) (halfDecade e) ((10 : ℝ)^((e : ℝ)/2)) := by
  have he := Nat.mod_add_div e 2
  by_cases h : e%2=0
  · have hn : e=2*(e/2) := by omega
    have hr : (e : ℝ)/2 = ((e/2 : ℕ) : ℝ) := by
      have hn' : (e : ℝ)=2*((e/2 : ℕ) : ℝ) := by exact_mod_cast hn
      linarith
    rw [halfDecade,if_pos h,hr,Real.rpow_natCast]
    simpa only [Int.cast_pow,Int.cast_ofNat] using exact_sound (10^15) (10^(e/2))
  · have hn : e=2*(e/2)+1 := by omega
    have hr : (e : ℝ)/2 = ((e/2 : ℕ) : ℝ)+1/2 := by
      have hn' : (e : ℝ)=2*((e/2 : ℕ) : ℝ)+1 := by exact_mod_cast hn
      linarith
    rw [halfDecade,if_neg h,hr,Real.rpow_add (by norm_num : (0 : ℝ)<10),
      Real.rpow_natCast,← Real.sqrt_eq_rpow]
    have hv := mulCode_sound (by norm_num : (0 : ℤ)<10^15)
      (exact_sound (10^15) (10^(e/2)))
      (sqrtInterval_sound (by norm_num : (0 : ℤ)<10^15)
        (by norm_num [exact] : 0≤(exact (10^15) 10).lo) (exact_sound (10^15) 10))
    simpa only [Int.cast_pow,Int.cast_ofNat] using hv

theorem pow10Fast_integer (e : ℕ) (he : e≤120) :
    pow10Fast e 1 = some (exact (10^15) (10^e)) := by
  simp [pow10Fast,he]

theorem pow10Fast_half (e : ℕ) (he : e≤121) :
    pow10Fast e 2 = some (halfDecade e) := by
  by_cases h : e%2=0
  · have hq : e/2≤120 := by omega
    simp [pow10Fast,halfDecade,h,hq]
  · have h1 : e%2=1 := by omega
    have hpos : 1≤e := by omega
    have hq : (e-1)/2≤60 := by omega
    have heq : (e-1)/2=e/2 := by omega
    have hq2 : e/2≤60 := by omega
    simp [pow10Fast,halfDecade,h,h1,hpos,hq,heq,hq2]

theorem pow10Fast_sound {e d : ℕ} {I : Interval} (h : pow10Fast e d=some I) :
    Contains (10^15) I ((10 : ℝ)^((e : ℝ)/(d : ℝ))) := by
  unfold pow10Fast at h
  split_ifs at h with h1 h2 h3
  · rcases h1 with ⟨rfl,_⟩
    have hi := Option.some.inj h
    subst I
    simpa only [Nat.cast_one,div_one,Real.rpow_natCast,Int.cast_pow,Int.cast_ofNat] using
      exact_sound (10^15) (10^e)
  · rcases h2 with ⟨rfl,he,_⟩
    have hi := Option.some.inj h
    subst I
    simpa only [halfDecade,he,if_true,Nat.cast_ofNat] using halfDecade_sound e
  · rcases h3 with ⟨rfl,_,he,_⟩
    have hi := Option.some.inj h
    subst I
    have hne : ¬e%2=0 := by omega
    have hq : (e-1)/2=e/2 := by omega
    simpa only [halfDecade,hne,if_false,hq,Nat.cast_ofNat] using halfDecade_sound e

def stageLower (k : ℕ) : Interval := halfDecade (12+k)
def stageUpper (k : ℕ) : Interval := halfDecade (13+k)

theorem dp_boundary_source_branch {k : ℕ} (hk : k<54) :
    pow10Fast (12+k) 2 = some (stageLower k) ∧
    pow10Fast (13+k) 2 = some (stageUpper k) :=
  ⟨pow10Fast_half _ (by omega),pow10Fast_half _ (by omega)⟩

theorem dp_boundary_sound (k : ℕ) :
    Contains (10^15) (stageLower k) ((10 : ℝ)^(((12+k : ℕ) : ℝ)/2)) ∧
    Contains (10^15) (stageUpper k) ((10 : ℝ)^(((13+k : ℕ) : ℝ)/2)) :=
  ⟨halfDecade_sound _,halfDecade_sound _⟩

theorem dp_boundary_adjacent (k : ℕ) : stageUpper k = stageLower (k+1) := by
  simp [stageUpper,stageLower,show 12+(k+1)=13+k by omega]

theorem stage_outward_contains (k : ℕ) {x : ℝ}
    (hl : (10 : ℝ)^(((12+k : ℕ) : ℝ)/2)≤x)
    (hu : x≤(10 : ℝ)^(((13+k : ℕ) : ℝ)/2)) :
    Contains (10^15) ⟨(stageLower k).lo,(stageUpper k).hi⟩ x := by
  have h := dp_boundary_sound k
  have hs : (0 : ℝ)≤(10^15 : ℤ) := by norm_num
  exact ⟨h.1.1.trans (mul_le_mul_of_nonneg_left hl hs),
    (mul_le_mul_of_nonneg_left hu hs).trans h.2.2⟩

end SourcePower
end Goldbach
