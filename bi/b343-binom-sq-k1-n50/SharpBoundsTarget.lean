import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/- @donor: weighted-squared-binomial-first-moment | Exact first moment by Vandermonde and reflection -/
namespace CrowdSharp.WeightedSquaredBinomial

theorem first_moment (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (k : ℝ) * (Nat.choose n k : ℝ)^2) =
      (n : ℝ) * (Nat.choose (2*n) n : ℝ) / 2 := by
  let f (k : ℕ) := (k : ℝ) * (Nat.choose n k : ℝ)^2
  have hreflect :
      (∑ k ∈ Finset.range (n+1), ((n-k : ℕ) : ℝ) * (Nat.choose n k : ℝ)^2) =
        (∑ k ∈ Finset.range (n+1), f k) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), f (n+1-1-k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn := Finset.mem_range_succ_iff.mp hk
        simp only [f,Nat.add_sub_cancel,Nat.choose_symm hkn]
      _ = _ := Finset.sum_range_reflect f (n+1)
  have htotal :
      (∑ k ∈ Finset.range (n+1), (f k + ((n-k : ℕ) : ℝ) * (Nat.choose n k : ℝ)^2)) =
        (n : ℝ) * (Nat.choose (2*n) n : ℝ) := by
    have hsq : (∑ k ∈ Finset.range (n+1), (Nat.choose n k : ℝ)^2) =
        (Nat.choose (2*n) n : ℝ) := by exact_mod_cast Nat.sum_range_choose_sq n
    rw [← hsq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range_succ_iff.mp hk
    dsimp only [f]
    rw [Nat.cast_sub hkn]
    ring
  rw [Finset.sum_add_distrib,hreflect] at htotal
  exact (eq_div_iff (by norm_num)).2 (by simpa only [mul_two] using htotal)

end CrowdSharp.WeightedSquaredBinomial


example : (∑ k ∈ Finset.range (2+1), (k : ℝ) * (Nat.choose 2 k : ℝ)^2) = 6 := by
  rw [CrowdSharp.WeightedSquaredBinomial.first_moment]
  norm_num [Nat.choose_two_right]

/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b343-binom-sq-k1-n50/ (exclude .lake/) -/


namespace SharpBounds

/-- Weighted Squared Binomial Σ k^1 C(50, k)² -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (50 + 1), ((k : ℝ) ^ 1) * (((Nat.choose 50 k) : ℝ) ^ 2))

theorem target_bound : target_pred (2522283613639104833370312431400) := by
  unfold target_pred
  simp only [pow_one]
  rw [CrowdSharp.WeightedSquaredBinomial.first_moment]
  have binom : Nat.choose (2*50) 50 = 100891344545564193334812497256 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl
  rw [binom]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
