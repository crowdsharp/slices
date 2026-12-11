import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FlattoLagariasPollington32FractionalSpreadBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FlattoLagariasPollington32FractionalSpreadBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fl/flatto-lagarias-pollington-32-fractional-spread/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Flatto–Lagarias–Pollington Universal {x · (3/2)ⁿ} Supremum Floor (sup_{n ∈ ℕ} {x(3/2)ⁿ} ≥ C) (`flatto-lagarias-pollington-32-fractional-spread`):
    Universal lower bound C on sup_{n >= 0} {x * (3/2)^n} across all x > 0. -/
def FlattoLagariasPollington32FractionalSpreadBound (C : ℝ) : Prop :=
  ∀ (x ε : ℝ), 0 < x → 0 < ε →
    ∃ n : ℕ, C - ε < Int.fract (x * ((3 / 2 : ℝ) ^ n))

private theorem integralFract (m : ℕ) (hm : 1 ≤ m) :
    ∃ n : ℕ, Int.fract ((m:ℝ)*(3/2:ℝ)^n) = (1/2 : ℝ) := by
  obtain ⟨k,u,hu,h⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
  let n := k+1
  have hcal : (m:ℝ)*(3/2:ℝ)^n = ((u*3^n : ℕ):ℝ)/2 := by
    rw [h,Nat.cast_mul,Nat.cast_pow,div_pow,Nat.cast_mul,Nat.cast_pow,
      show (2:ℝ)^n = (2:ℝ)^k * 2 by simp only [n,pow_succ]]
    field_simp
    ring
  have ho : Odd (u*3^n) := hu.mul ((by decide : Odd (3:ℕ)).pow)
  obtain ⟨v,hv⟩ := ho
  refine ⟨n,?_⟩
  rw [hcal,hv]
  have hf : (((2*v+1 : ℕ):ℝ)/2) = (v:ℝ)+1/2 := by push_cast; ring
  rw [hf,Int.fract_natCast_add]
  exact Int.fract_eq_self.mpr ⟨by norm_num,by norm_num⟩

theorem target_bound : FlattoLagariasPollington32FractionalSpreadBound (1/3) := by
  intro x ε hx hε
  by_contra! h
  let X (n : ℕ) := x*(3/2:ℝ)^n
  let A (n : ℕ) := ⌊X n⌋
  let F (n : ℕ) := Int.fract (X n)
  have hlow (n : ℕ) : 0 ≤ F n := Int.fract_nonneg _
  have hhigh (n : ℕ) : F n < 1/3 := (h n).trans_lt (by linarith)
  have hs (n : ℕ) : X (n+1) = (3/2:ℝ)*X n := by dsimp only [X]; rw [pow_succ]; ring
  have hdec (n : ℕ) : X n = (A n:ℝ)+F n := by dsimp only [F,A,Int.fract]; ring
  have hEven (n : ℕ) : A n % 2 = 0 := by
    by_contra hn
    let q := A n / 2
    have hq : A n = 2*q+1 := by dsimp only [q]; omega
    have ht : X (n+1) = ((3*q+1:ℤ):ℝ) + (1/2+(3/2:ℝ)*F n) := by
      rw [hs,hdec n,hq]
      push_cast
      ring
    have hh : (1/2:ℝ)+(3/2)*F n < 1 := by linarith [hhigh n]
    have hnn : 0 ≤ (1/2:ℝ)+(3/2)*F n := by linarith [hlow n]
    have hf : F (n+1) = 1/2+(3/2)*F n := by
      rw [show F (n+1) = Int.fract (X (n+1)) from rfl,ht,Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨hnn,hh⟩
    linarith [hlow n,hhigh (n+1)]
  have hNext (n : ℕ) : (A (n+1):ℝ) = (3/2:ℝ)*(A n:ℝ) := by
    let q := A n / 2
    have hq : A n = 2*q := by
      have hn := hEven n
      dsimp only [q]
      omega
    have ht : X (n+1) = ((3*q:ℤ):ℝ)+(3/2:ℝ)*F n := by
      rw [hs,hdec n,hq]
      push_cast
      ring
    have hf : A (n+1) = 3*q := Int.floor_eq_iff.mpr (by
      rw [ht]
      exact ⟨by linarith [hlow n],by linarith [hhigh n]⟩)
    rw [hf,hq]
    push_cast
    ring
  have hScale (n : ℕ) : (A n:ℝ) = (A 0:ℝ)*(3/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [hNext n,ih,pow_succ]; ring
  have hA0 : A 0 = 0 := by
    have hx0 : X 0 = x := by simp only [X,pow_zero,mul_one]
    have ha0 : 0 ≤ A 0 := Int.floor_nonneg.mpr (by rw [hx0]; exact hx.le)
    by_contra hn
    let m := (A 0).toNat
    have hm : 1 ≤ m := by dsimp only [m]; omega
    obtain ⟨n,hn'⟩ := integralFract m hm
    have hmcast : (m:ℝ) = (A 0:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg ha0
    rw [hmcast,← hScale n,Int.fract_intCast] at hn'
    norm_num at hn'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1:ℝ)/x) (show (1:ℝ) < 3/2 by norm_num)
  have hxn : (1:ℝ) < X n := by
    exact (div_lt_iff₀ hx).mp hn |>.trans_eq (by dsimp only [X]; ring)
  have ha : (A n:ℝ) = 0 := by rw [hScale,hA0,Int.cast_zero,zero_mul]
  linarith [hdec n,hhigh n]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
