/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pi/b31-piltz-d3-trivial-bound-const/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Elementary all-`N` upper bound `D₃(N) ≤ C · N (log N + 1)²` (`C = 1` elementary). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, (d.divisors.card : ℝ))) ≤
      C * (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2

private theorem multiples_eq (N p : ℕ) (hp : 0 < p) :
    (Finset.Icc 1 (N/p)).image (fun a => p*a) =
    (Finset.Icc 1 N).filter (fun n => p ∣ n) := by
  ext n
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
    have hpos : 0 < p*a := Nat.mul_pos hp ha₁
    have hle : p*a ≤ N := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp ha₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hle⟩,⟨a,rfl⟩⟩
  · intro h
    obtain ⟨hn,⟨a,rfl⟩⟩ := Finset.mem_filter.mp h
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have ha₁ : 1 ≤ a := by
      by_contra! ha
      have he : a=0 := by omega
      simp [he] at hn₁
    have ha₂ : a ≤ N/p := (Nat.le_div_iff_mul_le hp).2 (by simpa only [Nat.mul_comm] using hn₂)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨ha₁,ha₂⟩,rfl⟩

private theorem reindex_divisors (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors, g a n) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N/a), g a (a*b) := by
  have dset (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      n.divisors = (Finset.Icc 1 N).filter (fun a => a ∣ n) := by
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have hn' : n ≠ 0 := by omega
    ext a
    constructor
    · intro h
      obtain ⟨hd,_⟩ := Nat.mem_divisors.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hd hn₁, (Nat.le_of_dvd hn₁ hd).trans hn₂⟩,hd⟩
    · intro h
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp h).2,hn'⟩
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 N, if a ∣ n then g a n else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [dset n hn,Finset.sum_filter]
    _ = ∑ a ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if a ∣ n then g a n else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := (Finset.mem_Icc.mp ha).1
      rw [← Finset.sum_filter,← multiples_eq N a ha',Finset.sum_image]
      exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha' he

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num,?_⟩
  intro N _
  let H := ∑ a ∈ Finset.Icc 1 N, (a:ℝ)⁻¹
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => by positivity)
  have hlog : H ≤ Real.log (N:ℝ)+1 := by
    have h := harmonic_le_one_add_log N
    simpa [H,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,add_comm] using h
  have hDiv :
      (∑ a ∈ Finset.Icc 1 N, (a.divisors.card:ℝ)/(a:ℝ)) ≤ H^2 := by
    calc
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors, (n:ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro n _
        simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
      _ = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N/a), ((a*b:ℕ):ℝ)⁻¹ :=
        reindex_divisors N (fun _ n => (n:ℝ)⁻¹)
      _ ≤ ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ((a*b:ℕ):ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb
          obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hb
          exact Finset.mem_Icc.mpr ⟨h₁,h₂.trans (Nat.div_le_self N a)⟩
        · intro b _ _
          positivity
      _ = _ := by
        simp only [Nat.cast_mul,mul_inv,← Finset.mul_sum,← Finset.sum_mul,H,pow_two]
  have hSum :
      (∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors, (a.divisors.card:ℝ)) =
      ∑ a ∈ Finset.Icc 1 N, (a.divisors.card:ℝ)*((N/a:ℕ):ℝ) := by
    have hh := reindex_divisors N (fun a _ => (a.divisors.card:ℝ))
    simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using hh
  calc
    _ = ∑ a ∈ Finset.Icc 1 N, (a.divisors.card:ℝ)*((N/a:ℕ):ℝ) := hSum
    _ ≤ (N:ℝ)*(∑ a ∈ Finset.Icc 1 N, (a.divisors.card:ℝ)/(a:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      calc
        _ ≤ (a.divisors.card:ℝ)*((N:ℝ)/(a:ℝ)) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)
        _ = _ := by simp only [div_eq_mul_inv]; ring
    _ ≤ (N:ℝ)*H^2 := mul_le_mul_of_nonneg_left hDiv (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hlog 2) (Nat.cast_nonneg _)

theorem coefficient_floor (C : ℝ) (h : target_pred C) : 1 ≤ C := by
  simpa [Nat.divisors_one] using h.2 1 le_rfl

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
