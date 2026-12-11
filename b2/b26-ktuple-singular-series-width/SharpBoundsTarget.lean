import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- @donor: euler-product-telescoping-tail | Finite-prefix enclosures for monotone Euler products from a summable pointwise loss bound, with arbitrary scaling. -/
section CrowdSharpDonor
namespace CrowdSharpEulerProduct

open Filter Topology
open scoped BigOperators

noncomputable def partialProduct (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, f i

private theorem prefix_nonneg (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ partialProduct f n := Finset.prod_nonneg fun i _ => hf i

private theorem prefix_le_one (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (n : ℕ) :
    partialProduct f n ≤ 1 := Finset.prod_le_one₀ (fun i _ => hf i) (fun i _ => h1 i)

private theorem prefix_antitone (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    Antitone (partialProduct f) := by
  intro a b hab
  exact Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono hab)
    (fun i _ => hf i) (fun i _ _ => h1 i)

private theorem segment_lower (f w : ℕ → ℝ) (N : ℕ) (hf : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (hstep : ∀ i, N ≤ i → 1 - f i ≤ w i - w (i + 1)) (k : ℕ) :
    1 - w N + w (N + k) ≤ partialProduct (fun i => f (N + i)) k := by
  induction k with
  | zero => simp only [partialProduct, Nat.add_zero, Finset.range_zero, Finset.prod_empty]; linarith
  | succ k ih =>
    unfold partialProduct at *
    rw [Finset.prod_range_succ]
    rw [← Nat.add_assoc]
    have hle : (∏ i ∈ Finset.range k, f (N + i)) ≤ 1 :=
      prefix_le_one _ (fun i => hf (N+i)) (fun i => h1 (N+i)) k
    have hstep' := hstep (N + k) (Nat.le_add_right _ _)
    have hmul := mul_nonneg (sub_nonneg.mpr (h1 (N+k))) (sub_nonneg.mpr hle)
    nlinarith only [ih, hstep', hmul]

theorem bounds (f w : ℕ → ℝ) (N : ℕ) (hf : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (hw : ∀ i, N ≤ i → 0 ≤ w i)
    (hstep : ∀ i, N ≤ i → 1 - f i ≤ w i - w (i + 1)) :
    ∃ L : ℝ, Tendsto (partialProduct f) atTop (𝓝 L) ∧
      partialProduct f N * (1 - w N) ≤ L ∧ L ≤ partialProduct f N := by
  let L := ⨅ n, partialProduct f n
  have hb : BddBelow (Set.range (partialProduct f)) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact prefix_nonneg f hf n⟩
  have hmono := prefix_antitone f hf h1
  refine ⟨L, tendsto_atTop_ciInf hmono hb, le_ciInf fun n => ?_, ciInf_le hb N⟩
  by_cases hn : N ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have htail : 1 - w N ≤ partialProduct (fun i => f (N+i)) k :=
      (le_add_of_nonneg_right (hw _ (Nat.le_add_right _ _))).trans (segment_lower f w N hf h1 hstep k)
    have hprod : partialProduct f (N+k) = partialProduct f N * partialProduct (fun i => f (N+i)) k :=
      Finset.prod_range_add f N k
    rw [hprod]
    exact mul_le_mul_of_nonneg_left htail (prefix_nonneg f hf N)
  · exact (mul_le_of_le_one_right (prefix_nonneg f hf N)
      (sub_le_self _ (hw N le_rfl))).trans (hmono (Nat.le_of_not_ge hn))

theorem rational_window {a b W : ℝ} (h : b - a < W) :
    ∃ lo hi : ℚ, (lo : ℝ) ≤ a ∧ b ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W := by
  let e := (W - (b - a)) / 2
  have he : 0 < e := by dsimp only [e]; linarith only [h]
  obtain ⟨lo, hlo, hloa⟩ := exists_rat_btwn (show a - e < a by linarith only [he])
  obtain ⟨hi, hbhi, hhi⟩ := exists_rat_btwn (show b < b + e by linarith only [he])
  refine ⟨lo, hi, hloa.le, hbhi.le, ?_⟩
  dsimp only [e] at hlo hhi
  linarith only [hlo, hhi]

/-- Rewrites a filtered inclusive interval as a structural product with neutral values elsewhere. -/
theorem cutoff_eq (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (a n : ℕ) :
    (∏ i ∈ (Finset.Icc a n).filter P, f i) =
      partialProduct (fun i => if P i ∧ a ≤ i then f i else 1) (n + 1) := by
  rw [partialProduct, Finset.prod_filter]
  have hsub : Finset.Icc a n ⊆ Finset.range (n + 1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  calc
    _ = ∏ i ∈ Finset.Icc a n, (if P i ∧ a ≤ i then f i else 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [(Finset.mem_Icc.mp hi).1, and_true]
    _ = _ := by
      apply Finset.prod_subset hsub
      intro i hi hnot
      have ha : ¬ a ≤ i := fun hh =>
        hnot (Finset.mem_Icc.mpr ⟨hh, Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩)
      simp only [ha, and_false, ite_false]

theorem filtered_enclosure (P : ℕ → Prop) [DecidablePred P] (f w : ℕ → ℝ)
    (a N : ℕ) (scale W : ℝ) (hs : 0 ≤ scale)
    (hf : ∀ i, P i → a ≤ i → 0 ≤ f i) (h1 : ∀ i, P i → a ≤ i → f i ≤ 1)
    (hw : ∀ i, N ≤ i → 0 ≤ w i) (hd : ∀ i, N ≤ i → w (i + 1) ≤ w i)
    (hstep : ∀ i, N ≤ i → P i → a ≤ i → 1 - f i ≤ w i - w (i + 1))
    (hwidth : scale * w N < W) :
    ∃ L : ℝ, ∃ lo hi : ℚ,
      Tendsto (fun n : ℕ => scale * (∏ i ∈ (Finset.Icc a n).filter P, f i)) atTop (𝓝 L) ∧
      (lo : ℝ) ≤ L ∧ L ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W := by
  let g (i : ℕ) : ℝ := if P i ∧ a ≤ i then f i else 1
  have hg (i : ℕ) : 0 ≤ g i := by
    unfold g
    split
    · rename_i h
      exact hf i h.1 h.2
    · exact zero_le_one
  have hg1 (i : ℕ) : g i ≤ 1 := by
    unfold g
    split
    · rename_i h
      exact h1 i h.1 h.2
    · exact le_rfl
  have hgstep (i : ℕ) (hi : N ≤ i) : 1 - g i ≤ w i - w (i + 1) := by
    unfold g
    split
    · rename_i h
      exact hstep i hi h.1 h.2
    · rw [sub_self]
      exact sub_nonneg.mpr (hd i hi)
  obtain ⟨L, hL, hlo, hhi⟩ := bounds g w N hg hg1 hw hgstep
  have hprod := prefix_le_one g hg hg1 N
  have hgap : scale * partialProduct g N - scale * (partialProduct g N * (1 - w N)) < W := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (hw N le_rfl)) hs
    rw [one_mul] at hmul
    nlinarith only [hwidth, hmul]
  obtain ⟨lo, hi, hl, hu, hdiff⟩ := rational_window hgap
  refine ⟨scale * L, lo, hi, ?_,
    hl.trans (mul_le_mul_of_nonneg_left hlo hs),
    (mul_le_mul_of_nonneg_left hhi hs).trans hu, hdiff⟩
  have ht : Tendsto (fun n => scale * partialProduct g (n + 1)) atTop (𝓝 (scale * L)) :=
    tendsto_const_nhds.mul (hL.comp (tendsto_add_atTop_nat 1))
  simpa only [cutoff_eq P f a] using ht

/-- The reciprocal-square loss tail is dominated by a telescoping first difference. -/
theorem reciprocal_square_window (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ)
    (a N : ℕ) (hN : 3 ≤ N) (scale C W : ℝ) (hs : 0 ≤ scale) (hc : 0 ≤ C)
    (hf : ∀ i, P i → a ≤ i → 0 ≤ f i) (h1 : ∀ i, P i → a ≤ i → f i ≤ 1)
    (hloss : ∀ i, 3 ≤ i → P i → a ≤ i → 1 - f i ≤ C / ((i : ℝ) - 1) ^ 2)
    (hwidth : scale * (C / ((N : ℝ) - 2)) < W) :
    ∃ L : ℝ, ∃ lo hi : ℚ,
      Tendsto (fun n : ℕ => scale * (∏ i ∈ (Finset.Icc a n).filter P, f i)) atTop (𝓝 L) ∧
      (lo : ℝ) ≤ L ∧ L ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W := by
  let w (i : ℕ) := C / ((i : ℝ) - 2)
  have hd (i : ℕ) (hi : N ≤ i) :
      w i - w (i + 1) = C / (((i : ℝ) - 2) * ((i : ℝ) - 1)) := by
    have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast hN.trans hi
    have ha : 0 < (i : ℝ) - 2 := by linarith only [hi3]
    have hb : 0 < (i : ℝ) - 1 := by linarith only [hi3]
    simp only [w, Nat.cast_add, Nat.cast_one]
    rw [show (i : ℝ) + 1 - 2 = i - 1 by ring]
    field_simp [ha.ne', hb.ne'] <;> ring
  apply filtered_enclosure P f w a N scale W hs hf h1 _ _ _ hwidth
  · intro i hi
    have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast hN.trans hi
    exact div_nonneg hc (by linarith only [hi3])
  · intro i hi
    have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast hN.trans hi
    apply sub_nonneg.mp
    rw [hd i hi]
    exact div_nonneg hc (mul_nonneg (by linarith only [hi3]) (by linarith only [hi3]))
  · intro i hi hp ha
    rw [hd i hi]
    have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast hN.trans hi
    have hp1 : 0 < (i : ℝ) - 1 := by linarith only [hi3]
    refine (hloss i (hN.trans hi) hp ha).trans (div_le_div_of_nonneg_left hc ?_ ?_)
    · exact mul_pos (by linarith only [hi3]) hp1
    · rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith only [hi3]) hp1.le

example : ∃ L : ℝ, Tendsto (partialProduct (fun _ => 1)) atTop (𝓝 L) ∧
    partialProduct (fun _ => 1) 4 * (1 - 0) ≤ L ∧ L ≤ partialProduct (fun _ => 1) 4 :=
  bounds (fun _ => 1) (fun _ => 0) 4 (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => by norm_num)

end CrowdSharpEulerProduct
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/kt/b26-ktuple-singular-series-width/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Certified rational enclosure width W for the prime-triple singular series S({0,2,6}), pinned via Filter.Tendsto. -/
def target_pred (W : ℝ) : Prop :=
  0 < W ∧ ∃ (S3 : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun N : ℕ =>
      (9 / 2 : ℝ) * ∏ p ∈ (Finset.Icc 5 N).filter Nat.Prime,
        ((p : ℝ) ^ 2 * ((p : ℝ) - 3)) / ((p : ℝ) - 1) ^ 3) Filter.atTop (nhds S3) ∧
    (lo : ℝ) ≤ S3 ∧ S3 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : target_pred (1/10000000) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  let f (i : ℕ) : ℝ := (i : ℝ)^2 * ((i : ℝ) - 3) / ((i : ℝ) - 1)^3
  have hsplit (i : ℕ) (hi : 5 ≤ i) :
      f i = 1 - ((3 * (i : ℝ) - 1) / ((i : ℝ) - 1)) / ((i : ℝ) - 1)^2 := by
    have h5 : (5 : ℝ) ≤ i := by exact_mod_cast hi
    have hn : (i : ℝ) - 1 ≠ 0 := by linarith only [h5]
    dsimp only [f]
    field_simp [hn] <;> ring
  apply CrowdSharpEulerProduct.reciprocal_square_window Nat.Prime f
    5 200000000 (by decide) (9/2) 4 (1/10000000) (by norm_num) (by norm_num)
  · intro i _ hi
    have h5 : (5 : ℝ) ≤ i := by exact_mod_cast hi
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [h5]))
      (pow_nonneg (by linarith only [h5]) _)
  · intro i _ hi
    rw [hsplit i hi]
    have h5 : (5 : ℝ) ≤ i := by exact_mod_cast hi
    exact sub_le_self _ (div_nonneg (div_nonneg (by linarith only [h5]) (by linarith only [h5])) (sq_nonneg _))
  · intro i _ _ hi
    rw [hsplit i hi, sub_sub_cancel]
    have h5 : (5 : ℝ) ≤ i := by exact_mod_cast hi
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (div_le_iff₀ (show 0 < (i : ℝ) - 1 by linarith only [h5])).2
    linarith only [h5]
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
