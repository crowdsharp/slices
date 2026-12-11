/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bb/b37-bbp-hex-pi-tail-k8-upper/ (exclude .lake/) -/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- BBP Hexadecimal π Digit-Extraction Tail sup_{M≥8} ∑_{k=8}^M 16⁻ᵏ (4/(8k+1) − 2/(8k+4) − 1/(8k+5) − 1/(8k+6)) ≤ C (`sup_{M >= 8} sum_{k=8}^M 16^(-k) * (4/(8k+1) - 2/(8k+4) - 1/(8k+5) - 1/(8k+6)) <= C  (8.2053e-13)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ M : ℕ, 8 ≤ M → ((Finset.Icc 8 M).sum (fun k => ((1 : ℝ) / 16) ^ k * (4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) - 1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6)))) ≤ C

private noncomputable def bbp (k : ℕ) : ℝ :=
  4/(8*(k:ℝ)+1)-2/(8*(k:ℝ)+4)-1/(8*(k:ℝ)+5)-1/(8*(k:ℝ)+6)

private theorem bbp_pos_form (k : ℕ) :
    bbp k = 6/((8*(k:ℝ)+1)*(8*(k:ℝ)+4)) +
      4/((8*(k:ℝ)+1)*(8*(k:ℝ)+5)) + 5/((8*(k:ℝ)+1)*(8*(k:ℝ)+6)) := by
  unfold bbp
  field_simp <;> ring

private theorem bbp_nonneg (k : ℕ) : 0 ≤ bbp k := by
  rw [bbp_pos_form]
  positivity

private theorem bbp_ge (k : ℕ) (hk : 12 ≤ k) : bbp k ≤ bbp 12 := by
  have hx : (12:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have fraction (e a : ℝ) (he : 0 < e) (ha : 0 ≤ a) :
      a/((8*(k:ℝ)+1)*(8*(k:ℝ)+e)) ≤ a/((8*(12:ℝ)+1)*(8*(12:ℝ)+e)) := by
    apply div_le_div_of_nonneg_left ha (by positivity)
    gcongr
  simpa only [bbp_pos_form, Nat.cast_ofNat] using
    add_le_add (add_le_add (fraction 4 6 (by norm_num) (by norm_num))
      (fraction 5 4 (by norm_num) (by norm_num))) (fraction 6 5 (by norm_num) (by norm_num))

theorem target_bound : target_pred (8205336/10000000000000000000) := by
  intro M hM
  let f (k : ℕ) := ((1:ℝ)/16)^k * bbp k
  let L := max M 12
  change (∑ k ∈ Finset.Icc 8 M, f k) ≤ _
  have hs : ∑ k ∈ Finset.Icc 8 M, f k ≤ ∑ k ∈ Finset.Icc 8 L, f k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right (le_max_left _ _)
    · intro k _ _
      exact mul_nonneg (by positivity) (bbp_nonneg k)
  have hL : 12 ≤ L := le_max_right _ _
  have hu : Finset.Icc 8 L = Finset.Icc 8 11 ∪ Finset.Icc 12 L := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Icc (8:ℕ) 11) (Finset.Icc 12 L) := by
    refine Finset.disjoint_left.mpr ?_
    intro n h₁ h₂
    have := (Finset.mem_Icc.mp h₁).2
    have := (Finset.mem_Icc.mp h₂).1
    omega
  have htail : ∑ k ∈ Finset.Icc 12 L, f k ≤
      ((1:ℝ)/16)^12 * bbp 12 * (1-1/16)⁻¹ := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc 12 L, ((1:ℝ)/16)^k * bbp 12 := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (bbp_ge k (Finset.mem_Icc.mp hk).1) (by positivity)
      _ = ∑ k ∈ Finset.range (L+1-12), (((1:ℝ)/16)^12 * bbp 12) * ((1:ℝ)/16)^k := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add]
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (bbp_nonneg 12))
        have h := (summable_geometric_of_lt_one (r:=(1:ℝ)/16) (by norm_num) (by norm_num)).sum_le_tsum
          (Finset.range (L+1-12)) (fun _ _ => by positivity)
        rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  refine hs.trans ?_
  rw [hu,Finset.sum_union hd]
  refine (add_le_add_right htail _).trans ?_
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  norm_num [f,bbp,Finset.sum_range_succ]

#print axioms target_bound

end SharpBounds
