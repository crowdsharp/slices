import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Furstenberg2a3bNonlacunaryRatioCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Furstenberg2a3bNonlacunaryRatioCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fu/furstenberg-2a-3b-nonlacunary-ratio-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Furstenberg Semigroup ⟨2, 3⟩ Non-Lacunarity Infimum Ratio (inf_{2ᵃ > 3ᵇ} 2ᵃ / 3ᵇ = C = 1) (`furstenberg-2a-3b-nonlacunary-ratio-cap`):
    Exact infimum C = 1 of 2^a / 3^b over positive integer exponents satisfying 2^a > 3^b. -/
def Furstenberg2a3bNonlacunaryRatioCapBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      ((3 : ℝ) ^ b) < ((2 : ℝ) ^ a) ∧
      ((2 : ℝ) ^ a) / ((3 : ℝ) ^ b) < C + ε

private theorem powers_two_ne_three (a b : ℕ) (h : 1 ≤ a ∨ 1 ≤ b) : (2 : ℕ)^a ≠ 3^b := by
  intro he
  cases a with
  | zero =>
    have hb : 1 ≤ b := h.resolve_left (by decide)
    have hb' : 3 ≤ (3 : ℕ)^b := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hb
    simp only [pow_zero] at he
    omega
  | succ a =>
    have hd : 2 ∣ (3 : ℕ)^b := he ▸ dvd_pow_self 2 (Nat.succ_ne_zero a)
    exact (by decide : ¬ (2 ∣ 3)) (Nat.prime_two.dvd_of_dvd_pow hd)

theorem target_bound : Furstenberg2a3bNonlacunaryRatioCapBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro ε hε
  let u := Real.log 2
  let v := Real.log 3
  have hu : 0 < u := Real.log_pos (by norm_num)
  have hv : 0 < v := Real.log_pos (by norm_num)
  have hi : Irrational (u / v) := by
    rw [irrational_iff_ne_rational]
    intro a b hb h
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have he := (div_eq_div_iff hv.ne' hb').mp h
    have he' : (b.natAbs : ℝ) * u = (a.natAbs : ℝ) * v := by
      simpa only [abs_mul, abs_of_pos hu, abs_of_pos hv, Nat.cast_natAbs, Int.cast_abs,
        mul_comm u] using congrArg abs he
    have hlog : Real.log ((2 : ℝ)^b.natAbs) = Real.log ((3 : ℝ)^a.natAbs) := by
      rw [Real.log_pow, Real.log_pow]
      exact he'
    have hreal : (2 : ℝ)^b.natAbs = (3 : ℝ)^a.natAbs :=
      Real.log_injOn_pos (show (0 : ℝ) < (2 : ℝ)^b.natAbs by positivity)
        (show (0 : ℝ) < (3 : ℝ)^a.natAbs by positivity) hlog
    have hnat : (2 : ℕ)^b.natAbs = 3^a.natAbs := by
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_pow, Nat.cast_pow]
      exact hreal
    have hb₀ : 1 ≤ b.natAbs := Nat.pos_of_ne_zero (fun h => hb (Int.natAbs_eq_zero.mp h))
    exact powers_two_ne_three b.natAbs a.natAbs (Or.inl hb₀) hnat
  let S : AddSubgroup ℝ :=
    { carrier := {x | ∃ a b : ℤ, (a : ℝ) * u + (b : ℝ) * v = x}
      zero_mem' := ⟨0,0,by simp only [Int.cast_zero, zero_mul, add_zero]⟩
      add_mem' := by
        rintro x y ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
        refine ⟨a+c,b+d,?_⟩
        push_cast
        ring
      neg_mem' := by
        rintro x ⟨a,b,rfl⟩
        refine ⟨-a,-b,?_⟩
        push_cast
        ring }
  have hsub : AddSubgroup.closure ({u,v} : Set ℝ) ≤ S := by
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨1,0,by simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]⟩
    · exact ⟨0,1,by simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add]⟩
  have hdense := (dense_addSubgroupClosure_pair_iff.mpr hi).mono (show (AddSubgroup.closure ({u,v} : Set ℝ) : Set ℝ) ⊆ S from hsub)
  let η := min (Real.log (1+ε)) (min (u/2) (v/2))
  have hη : 0 < η := lt_min (Real.log_pos (by linarith only [hε]))
    (lt_min (by linarith only [hu]) (by linarith only [hv]))
  obtain ⟨z, ⟨a,b,hab⟩, hz₀, hzη⟩ := hdense.exists_between hη
  have hzu : z < u/2 := hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzv : z < v/2 := hzη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hze : z < Real.log (1+ε) := hzη.trans_le (min_le_left _ _)
  have finish (A B : ℤ) (hA : 0 < A) (hB : B < 0)
      (hpos : 0 < (A : ℝ) * u + (B : ℝ) * v)
      (hlt : (A : ℝ) * u + (B : ℝ) * v < Real.log (1+ε)) :
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ (3 : ℝ)^n < (2 : ℝ)^m ∧ ((2 : ℝ)^m) / ((3 : ℝ)^n) < 1+ε := by
    let m := A.toNat
    let n := (-B).toNat
    have hm : (m : ℤ) = A := Int.toNat_of_nonneg hA.le
    have hn : (n : ℤ) = -B := Int.toNat_of_nonneg (by omega)
    have hmR : (m : ℝ) = (A : ℝ) := by exact_mod_cast hm
    have hnR : (n : ℝ) = -(B : ℝ) := by exact_mod_cast hn
    have htwo : 0 < (2 : ℝ)^m := by positivity
    have hthree : 0 < (3 : ℝ)^n := by positivity
    have hlog : Real.log (((2 : ℝ)^m) / ((3 : ℝ)^n)) = (A : ℝ) * u + (B : ℝ) * v := by
      rw [Real.log_div htwo.ne' hthree.ne', Real.log_pow, Real.log_pow, hmR, hnR]
      change (A : ℝ) * u - (-(B : ℝ)) * v = _
      ring
    have hlo : 1 < ((2 : ℝ)^m) / ((3 : ℝ)^n) :=
      (Real.log_pos_iff (div_nonneg htwo.le hthree.le)).mp (hlog ▸ hpos)
    have hhi : ((2 : ℝ)^m) / ((3 : ℝ)^n) < 1+ε := by
      rw [← Real.exp_log (div_pos htwo hthree), ← Real.exp_log (by linarith only [hε] : 0 < 1+ε)]
      exact Real.exp_lt_exp.mpr (hlog ▸ hlt)
    exact ⟨m,n,by omega,by omega,by simpa only [one_mul] using (lt_div_iff₀ hthree).mp hlo,hhi⟩
  by_cases ha : 0 < a
  · have hb : b < 0 := by
      by_contra! hb
      have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
      have hbR : 0 ≤ (b : ℝ) := by exact_mod_cast hb
      have h₁ := mul_le_mul_of_nonneg_right haR hu.le
      have h₂ := mul_nonneg hbR hv.le
      linarith only [h₁, h₂, hab, hzu, hu]
    exact finish a b ha hb (hab ▸ hz₀) (hab ▸ hze)
  · have haR : (a : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt ha)
    have hb : 0 < b := by
      by_contra! hb
      have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast hb
      linarith only [mul_nonpos_of_nonpos_of_nonneg haR hu.le,
        mul_nonpos_of_nonpos_of_nonneg hbR hv.le, hab, hz₀]
    let j : ℤ := ⌈u / z⌉ - 1
    have he : (j : ℝ) = (⌈u/z⌉ : ℤ) - (1 : ℝ) := by dsimp only [j]; push_cast; rfl
    have hlt : (j : ℝ) < u / z := by rw [he]; linarith only [Int.ceil_lt_add_one (u/z)]
    have hle : u / z ≤ (j : ℝ) + 1 := by rw [he]; linarith only [Int.le_ceil (u/z)]
    have hratio : 2 < u / z := (lt_div_iff₀ hz₀).mpr (by linarith only [hzu])
    have hjR : (0 : ℝ) < (j : ℝ) := by linarith only [hratio, hle]
    have hj : 0 < j := by exact_mod_cast hjR
    have hδ₁ : (j : ℝ) * z < u := (lt_div_iff₀ hz₀).mp hlt
    have hδ₂ : u ≤ ((j : ℝ)+1)*z := (div_le_iff₀ hz₀).mp hle
    let A : ℤ := 1-j*a
    let B : ℤ := -j*b
    have hA : 0 < A := by dsimp only [A]; have := mul_nonpos_of_nonneg_of_nonpos hj.le (le_of_not_gt ha); omega
    have hB : B < 0 := by dsimp only [B]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hj) hb
    have hAB : (A : ℝ)*u+(B : ℝ)*v = u - (j : ℝ)*z := by
      rw [← hab]
      dsimp only [A,B]
      push_cast
      ring
    exact finish A B hA hB (by linarith only [hAB,hδ₁]) (by nlinarith only [hAB,hδ₂,hze])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
