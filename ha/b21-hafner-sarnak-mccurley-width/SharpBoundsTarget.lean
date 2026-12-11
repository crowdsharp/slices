import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- @donor: nested-geometric-euler-tail | Effective rational enclosures for nested Euler products with arbitrary outer index predicate and cutoff. -/
section CrowdSharpDonor
namespace CrowdSharpNestedEuler

open Filter Topology Finset
open scoped BigOperators

private theorem prod_difference {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hgf : ∀ i ∈ s, g i ≤ f i) (hf : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ≤ ∑ i ∈ s, (f i - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty, sub_self, le_refl]
  | @insert i s hi ih =>
    have hg' : ∀ j ∈ s, 0 ≤ g j := fun j hj => hg j (mem_insert_of_mem hj)
    have hgf' : ∀ j ∈ s, g j ≤ f j := fun j hj => hgf j (mem_insert_of_mem hj)
    have hf' : ∀ j ∈ s, f j ≤ 1 := fun j hj => hf j (mem_insert_of_mem hj)
    have h₁ := ih hg' hgf' hf'
    have h₂ := prod_le_prod₀ hg' hgf'
    have h₃ := prod_le_one₀ hg' (fun j hj => (hgf' j hj).trans (hf' j hj))
    have h₄ := hgf i (mem_insert_self _ _)
    have h₅ := hf i (mem_insert_self _ _)
    have hA := mul_nonneg (sub_nonneg.mpr h₅) (sub_nonneg.mpr h₂)
    have hB := mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₃)
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    nlinarith only [h₁, hA, hB]

noncomputable def inner (p N : ℕ) : ℝ :=
    ∏ j ∈ Icc 1 N, (1 - ((p : ℝ)⁻¹)^j)

private theorem inner_nonneg (p N : ℕ) (hp : 2 ≤ p) : 0 ≤ inner p N := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hp'])
  exact prod_nonneg (fun j _ => sub_nonneg.mpr
    (pow_le_one₀ (inv_nonneg.mpr (by linarith only [hp'])) hq))

private theorem inner_le_one (p N : ℕ) (hp : 2 ≤ p) : inner p N ≤ 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by linarith only [hp'])
  have hq1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hp'])
  exact prod_le_one₀ (fun j _ => sub_nonneg.mpr (pow_le_one₀ hq hq1))
    (fun j _ => sub_le_self _ (pow_nonneg hq _))

private theorem geometric_sum_bound (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1 / 2) (N k : ℕ) :
    (∑ j ∈ range k, q^(N+j+1)) ≤ 2*q^(N+1) - 2*q^(N+k+1) := by
  induction k with
  | zero => simp only [range_zero, sum_empty, Nat.add_zero, sub_self, le_refl]
  | succ k ih =>
    rw [sum_range_succ, Nat.add_succ N k, pow_succ q (N+k+1)]
    have h := mul_nonneg (show 0 ≤ 1 - 2*q by linarith only [hq1]) (pow_nonneg hq (N+k+1))
    nlinarith only [ih, h]

private theorem inner_change (p N M : ℕ) (hp : 2 ≤ p) (hNM : N ≤ M) :
    0 ≤ inner p N - inner p M ∧ inner p N - inner p M ≤ 2*((p : ℝ)⁻¹)^(N+1) := by
  let q : ℝ := (p : ℝ)⁻¹
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 ≤ q := inv_nonneg.mpr (by linarith only [hp'])
  have hq1 : q ≤ 1 / 2 := by
    dsimp only [q]
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hp'
  have hqb : q ≤ 1 := by linarith only [hq1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  let f (j : ℕ) : ℝ := 1 - q^(j+1)
  have he (n : ℕ) : inner p n = ∏ j ∈ range n, f j := by
    unfold inner
    refine prod_bij' (fun j _ => j-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro j hj
      have := mem_range.mp hj
      exact mem_Icc.mpr (by omega)
    · intro j hj
      have := mem_Icc.mp hj
      omega
    · intro j _
      omega
    · intro j hj
      have := mem_Icc.mp hj
      simp only [f, q, show j-1+1=j by omega]
  have hf (j : ℕ) : 0 ≤ f j := sub_nonneg.mpr (pow_le_one₀ hq hqb)
  have hf1 (j : ℕ) : f j ≤ 1 := sub_le_self _ (pow_nonneg hq _)
  rw [he, he, prod_range_add]
  let T := ∏ j ∈ range k, f (N+j)
  have hT : T ≤ 1 := prod_le_one₀ (fun j _ => hf _) (fun j _ => hf1 _)
  have hT' : 1 - T ≤ ∑ j ∈ range k, q^(N+j+1) := by
    simpa only [prod_const_one, T, f, sub_sub_cancel] using
      prod_difference (range k) (fun _ => 1) (fun j => f (N+j))
        (fun j _ => hf _) (fun j _ => hf1 _) (fun _ _ => le_rfl)
  have hl := ((hT'.trans (geometric_sum_bound q hq hq1 N k)).trans
    (sub_le_self _ (mul_nonneg (by norm_num) (pow_nonneg hq _))))
  have hA := prod_nonneg (s := range N) (fun j _ => hf j)
  have hB := prod_le_one₀ (s := range N) (fun j _ => hf j) (fun j _ => hf1 j)
  change 0 ≤ _ - _ * T ∧ _ - _ * T ≤ _
  have hsign : 0 ≤ 1 - T := sub_nonneg.mpr hT
  have hmul1 := mul_nonneg hA hsign
  have hmul2 := mul_nonneg (sub_nonneg.mpr hB) hsign
  constructor <;> nlinarith only [hl, hmul1, hmul2]

noncomputable def localFactor (p N : ℕ) : ℝ := 1 - (1 - inner p N)^2

private theorem local_nonneg (p N : ℕ) (hp : 2 ≤ p) : 0 ≤ localFactor p N := by
  unfold localFactor
  nlinarith only [inner_nonneg p N hp, inner_le_one p N hp,
    mul_nonneg (inner_nonneg p N hp) (sub_nonneg.mpr (inner_le_one p N hp))]

private theorem local_le_one (p N : ℕ) : localFactor p N ≤ 1 := sub_le_self _ (sq_nonneg _)

private theorem local_change (p N M : ℕ) (hp : 2 ≤ p) (hNM : N ≤ M) :
    0 ≤ localFactor p N - localFactor p M ∧
      localFactor p N - localFactor p M ≤ 4*(1/2 : ℝ)^(N+1) := by
  have hc := inner_change p N M hp hNM
  have hM := inner_nonneg p M hp
  have hN := inner_nonneg p N hp
  have hmm := inner_le_one p M hp
  have hnn := inner_le_one p N hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (p : ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hp'
  have he := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith only [hp'])) hq (N+1)
  have hmul₁ := mul_nonneg hc.1 (show 0 ≤ 2 - inner p N - inner p M by linarith only [hmm, hnn])
  have hmul₂ := mul_nonneg hc.1 (add_nonneg hN hM)
  unfold localFactor
  constructor <;> nlinarith only [hc.2, he, hmul₁, hmul₂]

private theorem local_tail (p M : ℕ) (hp : 2 ≤ p) :
    1 - localFactor p M ≤ 4 / (p : ℝ)^2 := by
  have hc := (inner_change p 0 M hp (Nat.zero_le _)).2
  have hi0 : inner p 0 = 1 := by simp [inner]
  rw [hi0, Nat.zero_add, pow_one] at hc
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (inner_le_one p M hp)) hc 2
  simp only [localFactor, sub_sub_cancel]
  calc
    _ ≤ (2 * (p : ℝ)⁻¹)^2 := hsq
    _ = _ := by rw [mul_pow, inv_pow, div_eq_mul_inv]; norm_num

noncomputable def diagonal (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  ∏ p ∈ (Icc 2 N).filter P, localFactor p N

private theorem diagonal_monotone (P : ℕ → Prop) [DecidablePred P] : Antitone (diagonal P) := by
  intro N M hNM
  unfold diagonal
  have hsub : (Icc 2 N).filter P ⊆ (Icc 2 M).filter P := by
    intro p hp
    have ⟨hi, hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans hNM⟩, hl⟩
  apply le_trans (prod_le_prod_of_subset_of_le_one₀ hsub _ _)
  · apply prod_le_prod₀
    · intro p hp
      exact local_nonneg p M (mem_Icc.mp (mem_filter.mp hp).1).1
    · intro p hp
      exact sub_nonneg.mp (local_change p N M (mem_Icc.mp (mem_filter.mp hp).1).1 hNM).1
  · intro p hp
    exact local_nonneg p M (mem_Icc.mp (mem_filter.mp hp).1).1
  · exact fun p _ _ => local_le_one p M

private theorem reciprocal_tail (N k : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ range k, 4 / ((N + j + 1 : ℕ) : ℝ)^2) ≤
      4 / (N : ℝ) - 4 / ((N+k : ℕ) : ℝ) := by
  induction k with
  | zero => simp only [range_zero, sum_empty, Nat.add_zero, sub_self, le_refl]
  | succ k ih =>
    rw [sum_range_succ]
    let x : ℝ := ((N+k : ℕ) : ℝ)
    have hx : 0 < x := by
      dsimp only [x]
      exact_mod_cast (show 0 < N+k by omega)
    have hy : 0 < x+1 := by linarith only [hx]
    have h₁ : 4 / (x+1)^2 ≤ 4 / (x*(x+1)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hx hy)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith only [hx]) hy.le
    have h₂ : 4 / (x*(x+1)) = 4 / x - 4 / (x+1) := by
      field_simp [hx.ne', hy.ne']
      <;> ring
    rw [h₂] at h₁
    simp only [Nat.add_succ N, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    dsimp only [x] at h₁
    push_cast at h₁ ih
    linarith only [h₁, ih]

theorem diagonal_error (P : ℕ → Prop) [DecidablePred P] (N M : ℕ)
    (hN : 2 ≤ N) (hNM : N ≤ M) :
    diagonal P N - diagonal P M ≤ ((N : ℝ) + 1) * (4*(1/2 : ℝ)^(N+1)) + 4 / (N : ℝ) := by
  let E := 4*(1/2 : ℝ)^(N+1)
  let F (p : ℕ) := if P p ∧ 2 ≤ p ∧ p ≤ N then localFactor p N else 1
  let G (p : ℕ) := if P p ∧ 2 ≤ p then localFactor p M else 1
  have hF : diagonal P N = ∏ p ∈ range (M+1), F p := by
    unfold diagonal
    rw [prod_filter]
    have hsub : Icc 2 N ⊆ range (M+1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hp).2.trans hNM))
    trans ∏ p ∈ Icc 2 N, F p
    · apply prod_congr rfl
      intro p hp
      simp only [F, (mem_Icc.mp hp).1, (mem_Icc.mp hp).2, and_true]
    · apply prod_subset hsub
      intro p _ hp
      have hf : ¬ (P p ∧ 2 ≤ p ∧ p ≤ N) :=
        fun h => hp (mem_Icc.mpr h.2)
      exact if_neg hf
  have hG : diagonal P M = ∏ p ∈ range (M+1), G p := by
    unfold diagonal
    rw [prod_filter]
    have hsub : Icc 2 M ⊆ range (M+1) := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hp).2)
    trans ∏ p ∈ Icc 2 M, G p
    · apply prod_congr rfl
      intro p hp
      simp only [G, (mem_Icc.mp hp).1, and_true]
    · apply prod_subset hsub
      intro p hp hnot
      have h₂ : ¬2 ≤ p := fun h₂ =>
        hnot (mem_Icc.mpr ⟨h₂, Nat.le_of_lt_succ (mem_range.mp hp)⟩)
      simp only [G, h₂, and_false, if_false]
  have hg (p : ℕ) : 0 ≤ G p := by
    unfold G
    split
    · rename_i h
      exact local_nonneg p M h.2
    · exact zero_le_one
  have hgf (p : ℕ) : G p ≤ F p := by
    by_cases h : P p ∧ 2 ≤ p
    · by_cases hp : p ≤ N
      · simp only [G, F, h, h.1, h.2, hp, true_and, if_true]
        exact sub_nonneg.mp (local_change p N M h.2 hNM).1
      · simp only [G, F, h, hp, and_false, if_true, if_false]
        exact local_le_one p M
    · have hf : ¬ (P p ∧ 2 ≤ p ∧ p ≤ N) := fun hf => h ⟨hf.1, hf.2.1⟩
      simp only [G, F, h, hf, if_false, le_refl]
  have hf (p : ℕ) : F p ≤ 1 := by
    unfold F
    split
    · exact local_le_one p N
    · exact le_rfl
  have step (p : ℕ) :
      F p - G p ≤ if p ≤ N then E else 4/(p : ℝ)^2 := by
    by_cases h : P p ∧ 2 ≤ p
    · by_cases hp : p ≤ N
      · simp only [G, F, h, h.1, h.2, hp, true_and, if_true]
        exact (local_change p N M h.2 hNM).2
      · simp only [G, F, h, hp, and_false, if_true, if_false]
        exact local_tail p M h.2
    · have hf : ¬ (P p ∧ 2 ≤ p ∧ p ≤ N) := fun hf => h ⟨hf.1, hf.2.1⟩
      simp only [G, F, h, hf, if_false, sub_self]
      split <;> positivity
  rw [hF, hG]
  refine (prod_difference _ F G (fun p _ => hg p) (fun p _ => hgf p) (fun p _ => hf p)).trans ?_
  refine (sum_le_sum fun p _ => step p).trans ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [show N+k+1 = (N+1)+k by omega, sum_range_add]
  have hhead : (∑ p ∈ range (N+1), if p ≤ N then E else 4/(p : ℝ)^2) = (N+1 : ℕ) * E := by
    calc
      _ = ∑ _p ∈ range (N+1), E := sum_congr rfl fun p hp => if_pos (Nat.le_of_lt_succ (mem_range.mp hp))
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
  have ht : (∑ p ∈ range k, if N+1+p ≤ N then E else 4/((N+1+p : ℕ) : ℝ)^2) ≤ 4 / (N : ℝ) := by
    calc
      _ = ∑ p ∈ range k, 4/((N+p+1 : ℕ) : ℝ)^2 := by
        apply sum_congr rfl
        intro p _
        rw [if_neg (by omega), show N+1+p=N+p+1 by omega]
      _ ≤ _ := (reciprocal_tail N k (by omega)).trans (sub_le_self _ (by positivity))
  rw [hhead]
  push_cast at ht ⊢
  dsimp only [E] at ht ⊢
  linarith only [ht]

theorem enclose (P : ℕ → Prop) [DecidablePred P] (N : ℕ) (hN : 2 ≤ N) (W : ℝ)
    (hW : ((N : ℝ) + 1) * (4*(1/2 : ℝ)^(N+1)) + 4 / (N : ℝ) < W) :
    ∃ L : ℝ, ∃ lo hi : ℚ, Tendsto (diagonal P) atTop (𝓝 L) ∧
      (lo : ℝ) ≤ L ∧ L ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W := by
  let e := ((N : ℝ) + 1) * (4*(1/2 : ℝ)^(N+1)) + 4 / (N : ℝ)
  let L := ⨅ n, diagonal P n
  have hE : 0 ≤ e := by dsimp only [e]; positivity
  have hb : BddBelow (Set.range (diagonal P)) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact prod_nonneg fun p hp => local_nonneg p n (mem_Icc.mp (mem_filter.mp hp).1).1⟩
  have hmono := diagonal_monotone P
  have hl : diagonal P N - e ≤ L := by
    apply le_ciInf
    intro n
    by_cases hn : N ≤ n
    · have h := diagonal_error P N n hN hn
      dsimp only [e]
      linarith only [h]
    · exact (sub_le_self _ hE).trans (hmono (Nat.le_of_not_ge hn))
  have hu : L ≤ diagonal P N := ciInf_le hb N
  let δ := (W - e) / 2
  have hδ : 0 < δ := by dsimp only [δ, e]; linarith only [hW]
  obtain ⟨lo, hlo, hlow⟩ := exists_rat_btwn
    (show diagonal P N - e - δ < diagonal P N - e by linarith only [hδ])
  obtain ⟨hi, hupp, hhi⟩ := exists_rat_btwn
    (show diagonal P N < diagonal P N + δ by linarith only [hδ])
  refine ⟨L, lo, hi, tendsto_atTop_ciInf hmono hb, hlow.le.trans hl, hu.trans hupp.le, ?_⟩
  dsimp only [δ] at hlo hhi
  linarith only [hlo, hhi]

theorem enclose_of_pos (P : ℕ → Prop) [DecidablePred P] (W : ℝ) (hW : 0 < W) :
    ∃ L : ℝ, ∃ lo hi : ℚ, Tendsto (diagonal P) atTop (𝓝 L) ∧
      (lo : ℝ) ≤ L ∧ L ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W := by
  have hstart := tendsto_self_mul_const_pow_of_abs_lt_one (show |(1/2 : ℝ)| < 1 by norm_num)
  have hgeom : Tendsto
      (fun n : ℕ => ((n : ℝ) + 1) * (4 * (1/2 : ℝ)^(n+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_left_comm (4 : ℝ), mul_zero] using
      (hstart.comp (tendsto_add_atTop_nat 1)).const_mul (4 : ℝ)
  have htail := hgeom.add (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  rw [zero_add] at htail
  obtain ⟨N, hN, h⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (htail.eventually (eventually_lt_nhds hW))).exists
  exact enclose P N hN W h

example : ∃ L : ℝ, ∃ lo hi : ℚ, Tendsto (diagonal Nat.Prime) atTop (𝓝 L) ∧
    (lo : ℝ) ≤ L ∧ L ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ 4 :=
  enclose Nat.Prime 2 (by decide) 4 (by norm_num)

end CrowdSharpNestedEuler
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21HafnerSarnakMccurleyWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21HafnerSarnakMccurleyWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b21-hafner-sarnak-mccurley-width/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Hafner–Sarnak–McCurley constant
    `σ = ∏_p (1 - (1 - ∏_{j ≥ 1} (1 - p^{-j}))²)` lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21HafnerSarnakMccurleyWidthBound (W : ℝ) : Prop :=
  ∃ (σ : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ =>
        ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          (1 - (1 - ∏ j ∈ Finset.Icc 1 N, (1 - ((p : ℝ) ^ j)⁻¹)) ^ 2))
      Filter.atTop (nhds σ) ∧
    (lo : ℝ) ≤ σ ∧ σ ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : B21HafnerSarnakMccurleyWidthBound (1/1000) := by
  unfold B21HafnerSarnakMccurleyWidthBound
  have h := CrowdSharpNestedEuler.enclose_of_pos Nat.Prime (1/1000) (by norm_num)
  simp only [CrowdSharpNestedEuler.diagonal, CrowdSharpNestedEuler.localFactor,
    CrowdSharpNestedEuler.inner, ← inv_pow]
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
