import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Cohen–Lenstra real quadratic `h(p) = 1` predicted proportion
    `P_CL = (2 * η_∞(2))⁻¹ = ∏_{j ≥ 2} (1 - 2^{-j}) ...` (specifically `(∏_{k ≥ 2} ζ(k)⁻¹) * ...`
    via Euler's pentagonal/Cohen–Lenstra product `1 - ∑_{k ≥ 1} ...`) lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B24GaussClassCohenLenstraH1754Bound (W : ℝ) : Prop :=
  ∃ (P : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ =>
        (∏ k ∈ Finset.Icc 2 N, (∑' m : ℕ, ((m + 1 : ℝ) ^ k)⁻¹)⁻¹) /
          (∏ k ∈ Finset.Icc 1 N, (1 - ((2 : ℝ) ^ k)⁻¹)) *
          (∏ k ∈ Finset.Icc 1 N, (1 - ((2 : ℝ) ^ k)⁻¹)))
      Filter.atTop (nhds P) ∧
    (lo : ℝ) ≤ P ∧ P ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

namespace SharpBounds
open MeasureTheory Filter Topology

private noncomputable def q (k : ℕ) : ℝ := ∑' n : ℕ, ((n + 1 : ℝ)^k)⁻¹

private theorem zetaBracket (k M : ℕ) (hk : 2 ≤ k) (hM : 1 ≤ M) :
    let a := ∑ n ∈ Finset.range M, ((n+1 : ℝ)^k)⁻¹
    a + ((M+1 : ℝ)^ (k-1))⁻¹ / ((k : ℝ)-1) ≤ q k ∧
    q k ≤ a + (((M : ℝ)^ (k-1))⁻¹) / ((k : ℝ)-1) := by
  let f : ℝ → ℝ := fun x => x ^ (-(k : ℝ))
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : -(k : ℝ) < -1 := by linarith
  have hs : Summable (fun n : ℕ => f n) := Real.summable_nat_rpow.mpr hr
  have hs₁ : Summable (fun n : ℕ => f ((n+1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hs
  have he (x : ℝ) (hx : 0 ≤ x) : f x = (x ^ k)⁻¹ := by
    unfold f
    rw [Real.rpow_neg hx, Real.rpow_natCast]
  have ha (N : ℕ) (hN : 1 ≤ N) : AntitoneOn f (Set.Ici (N : ℝ)) := by
    intro a ha b hb hab
    have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact Real.rpow_le_rpow_of_nonpos (hN₀.trans_le ha) hab (by linarith)
  have hn (N : ℕ) (t : ℝ) (ht : t ∈ Set.Ioi (N : ℝ)) : 0 ≤ f t :=
    Real.rpow_nonneg ((Nat.cast_nonneg N).trans ht.le) _
  have hi (c : ℝ) (hc : 0 < c) :
      (∫ x in Set.Ioi c, f x) = (c^(k-1))⁻¹ / ((k : ℝ)-1) := by
    change (∫ x in Set.Ioi c, x ^ (-(k : ℝ))) = _
    rw [integral_Ioi_rpow_of_lt hr hc]
    have hc' : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by
      rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    rw [show -(k : ℝ) + 1 = -((k : ℝ)-1) by ring,
        div_neg, neg_div, neg_neg, ← hc', Real.rpow_neg hc.le, Real.rpow_natCast]
  have hl := (ha (M+1) (by omega)).integral_le_tsum_comp_add (M+1) hs (hn _)
  have hu := (ha M hM).tsum_comp_add_le_integral M
    (integrableOn_Ioi_rpow_of_lt hr (by exact_mod_cast (show 0 < M by omega))) (hn _)
  have htail : (∑' n : ℕ, f ((n+M+1 : ℕ) : ℝ)) =
      ∑' n : ℕ, ((n + M + 1 : ℝ)^k)⁻¹ := by
    apply tsum_congr
    intro n
    rw [he _ (by positivity)]
    push_cast
    rfl
  rw [hi _ (by positivity)] at hl
  rw [hi _ (by exact_mod_cast (show 0 < M by omega))] at hu
  have hl' : ((M+1 : ℝ)^(k-1))⁻¹/((k:ℝ)-1) ≤
      ∑' n : ℕ, ((n+M+1 : ℝ)^k)⁻¹ := by
    simpa only [← htail, Nat.cast_add, Nat.cast_one, Nat.add_assoc] using hl
  rw [htail] at hu
  have hq : q k = (∑ n ∈ Finset.range M, ((n+1 : ℝ)^k)⁻¹) +
      ∑' n : ℕ, ((n+M+1 : ℝ)^k)⁻¹ := by
    have hS : Summable (fun n : ℕ => ((n+1 : ℝ)^k)⁻¹) := by
      apply hs₁.congr
      intro n
      rw [he _ (by positivity), Nat.cast_add, Nat.cast_one]
    simpa only [q, Nat.cast_add] using (hS.sum_add_tsum_nat_add M).symm
  dsimp
  rw [hq]
  constructor
  · linarith only [hl']
  · linarith only [hu]

private theorem qGeOne (k : ℕ) (hk : 2 ≤ k) : 1 ≤ q k := by
  have h := (zetaBracket k 1 hk (by decide)).1
  have hpos : 0 ≤ ((2 : ℝ)^(k-1))⁻¹ / ((k : ℝ)-1) := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (by positivity) (by linarith)
  norm_num at h
  linarith only [h,hpos]

private theorem qTail (k : ℕ) (hk : 2 ≤ k) : q k ≤ 1 + 3*(1/2 : ℝ)^k := by
  have h := (zetaBracket k 2 hk (by decide)).2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (1 : ℝ) ≤ (k : ℝ)-1 := by linarith
  have hg : ((2 : ℝ)^(k-1))⁻¹ / ((k : ℝ)-1) ≤ ((2 : ℝ)^(k-1))⁻¹ := by
    exact div_le_self (by positivity) hr
  have hv : ((2 : ℝ)^(k-1))⁻¹ = 2*(1/2 : ℝ)^k := by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
    rw [one_div, inv_pow]
    ring
  rw [hv] at hg
  have ht : ((2 : ℝ)^k)⁻¹ = (1/2 : ℝ)^k := by simp [one_div,inv_pow]
  norm_num [Finset.sum_range_succ] at h
  rw [hv, ht] at h
  nlinarith only [h,hg]

private noncomputable def P (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 2 N, (q k)⁻¹

private theorem pMono : Antitone P := by
  intro m n hmn
  unfold P
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · exact Finset.Icc_subset_Icc le_rfl hmn
  · intro k hk
    exact inv_nonneg.mpr (zero_le_one.trans (qGeOne k (Finset.mem_Icc.mp hk).1))
  · intro k hk _
    have hq := qGeOne k (Finset.mem_Icc.mp hk).1
    exact (inv_le_one₀ (zero_lt_one.trans_le hq)).2 hq

private theorem pNonneg (N : ℕ) : 0 ≤ P N := by
  unfold P
  apply Finset.prod_nonneg
  intro k hk
  exact inv_nonneg.mpr (zero_le_one.trans (qGeOne k (Finset.mem_Icc.mp hk).1))

private theorem oneSubSumLeProd {s : Finset ℕ} (a : ℕ → ℝ)
    (h₀ : ∀ n ∈ s, 0 ≤ a n) (h₁ : ∀ n ∈ s, a n ≤ 1) :
    1 - ∑ n ∈ s, a n ≤ ∏ n ∈ s, (1-a n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn,Finset.prod_insert hn]
    have ha0 := h₀ n (Finset.mem_insert_self _ _)
    have ha1 := h₁ n (Finset.mem_insert_self _ _)
    have hs0 : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have hh := ih (fun j hj => h₀ j (Finset.mem_insert_of_mem hj))
      (fun j hj => h₁ j (Finset.mem_insert_of_mem hj))
    calc
      _ ≤ (1-a n)*(1-∑ j ∈ s, a j) := by nlinarith only [mul_nonneg ha0 hs0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ha1)

private theorem geometricCutoff (M N : ℕ) (hMN : M ≤ N) :
    (∑ k ∈ Finset.Ioc M N, 3*(1/2 : ℝ)^k) = 3*((1/2 : ℝ)^M - (1/2 : ℝ)^N) := by
  induction N,hMN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn, ih, pow_succ]
    ring

private theorem lateFactor (k : ℕ) (hk : 2 ≤ k) :
    1-3*(1/2 : ℝ)^k ≤ (q k)⁻¹ := by
  have hq := qGeOne k hk
  have hb := qTail k hk
  let t := 3*(1/2 : ℝ)^k
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : 0 < 1+t := by linarith
  have hh := (inv_le_inv₀ ht' (by linarith : 0 < q k)).2 hb
  change 1-t ≤ (q k)⁻¹
  apply le_trans _ hh
  rw [← one_div, le_div_iff₀ ht']
  nlinarith only [sq_nonneg t]

private theorem pTail (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    P M * (1-3*(1/2 : ℝ)^M) ≤ P N := by
  let a : ℕ → ℝ := fun k => 3*(1/2 : ℝ)^k
  have hz (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have ha (k : ℕ) (hk : k ∈ Finset.Ioc M N) : a k ≤ 1 := by
    have hle : 2 ≤ k := hM.trans (Finset.mem_Ioc.mp hk).1.le
    have ht := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hle
    dsimp [a]
    norm_num at ht
    linarith
  have h := oneSubSumLeProd a (fun k _ => hz k) ha
  have ht : (∑ k ∈ Finset.Ioc M N, a k) ≤ 3*(1/2 : ℝ)^M := by
    change (∑ k ∈ Finset.Ioc M N, 3*(1/2 : ℝ)^k) ≤ _
    rw [geometricCutoff M N hMN]
    have hh : 0 ≤ (1/2 : ℝ)^N := by positivity
    linarith
  have hp := Finset.prod_le_prod₀ (s := Finset.Ioc M N)
    (fun k hk => sub_nonneg.mpr (ha k hk))
    (fun k hk => lateFactor k (hM.trans (Finset.mem_Ioc.mp hk).1.le))
  have he : P N = P M * ∏ k ∈ Finset.Ioc M N, (q k)⁻¹ := by
    unfold P
    rw [← Finset.prod_union (s₁ := Finset.Icc 2 M) (s₂ := Finset.Ioc M N)]
    · congr 1
      ext k
      simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
      omega
    · refine Finset.disjoint_left.mpr ?_
      intro k hk hk'
      have h₁ := (Finset.mem_Icc.mp hk).2
      have h₂ := (Finset.mem_Ioc.mp hk').1
      omega
  rw [he]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub_left ht _).trans (h.trans hp)) (pNonneg _)

private theorem CLlimit :
    ∃ V : ℝ, Tendsto P atTop (𝓝 V) ∧ ∀ M : ℕ, 2 ≤ M →
      P M * (1-3*(1/2 : ℝ)^M) ≤ V ∧ V ≤ P M := by
  have hb : BddBelow (Set.range P) := by
    refine ⟨0, ?_⟩
    rintro x ⟨n,rfl⟩
    exact pNonneg n
  let V := ⨅ n : ℕ, P n
  have ht : Tendsto P atTop (𝓝 V) := tendsto_atTop_ciInf pMono hb
  refine ⟨V,ht,fun M hM => ⟨?_,?_⟩⟩
  · exact ge_of_tendsto ht (eventually_atTop.mpr ⟨M,fun N hN => pTail M N hM hN⟩)
  · exact le_of_tendsto ht (eventually_atTop.mpr ⟨M,fun N hN => pMono hN⟩)

private def qlo : ℕ → ℚ
  | 2 => 164488489/100000000
  | 3 => 120205641/100000000
  | 4 => 54116161/50000000
  | 5 => 4147711/4000000
  | 6 => 50867153/50000000
  | 7 => 100834927/100000000
  | 8 => 20081547/20000000
  | 9 => 100200839/100000000
  | 10 => 100099457/100000000
  | 11 => 50024709/50000000
  | 12 => 3125769/3125000
  | _ => 1


private def qhi : ℕ → ℚ
  | 2 => 164498391/100000000
  | 3 => 120205741/100000000
  | 4 => 27058081/25000000
  | 5 => 12961597/12500000
  | 6 => 101734307/100000000
  | 7 => 6302183/6250000
  | 8 => 12550967/12500000
  | 9 => 2505021/2500000
  | 10 => 50049729/50000000
  | 11 => 100049419/100000000
  | 12 => 100024609/100000000
  | _ => 1

private theorem checkedZeta2 : ((qlo 2 : ℚ) : ℝ) ≤ q 2 ∧ q 2 ≤ ((qhi 2 : ℚ) : ℝ) := by
  have h := zetaBracket 2 100 (by decide) (by decide)
  have hq₀ : qlo 2 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^2)⁻¹) + 1/101 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^2)⁻¹) + 1/100 ≤ qhi 2 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta3 : ((qlo 3 : ℚ) : ℝ) ≤ q 3 ∧ q 3 ≤ ((qhi 3 : ℚ) : ℝ) := by
  have h := zetaBracket 3 100 (by decide) (by decide)
  have hq₀ : qlo 3 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^3)⁻¹) + 1/20402 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^3)⁻¹) + 1/20000 ≤ qhi 3 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta4 : ((qlo 4 : ℚ) : ℝ) ≤ q 4 ∧ q 4 ≤ ((qhi 4 : ℚ) : ℝ) := by
  have h := zetaBracket 4 100 (by decide) (by decide)
  have hq₀ : qlo 4 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^4)⁻¹) + 1/3090903 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^4)⁻¹) + 1/3000000 ≤ qhi 4 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta5 : ((qlo 5 : ℚ) : ℝ) ≤ q 5 ∧ q 5 ≤ ((qhi 5 : ℚ) : ℝ) := by
  have h := zetaBracket 5 100 (by decide) (by decide)
  have hq₀ : qlo 5 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^5)⁻¹) + 1/416241604 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^5)⁻¹) + 1/400000000 ≤ qhi 5 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta6 : ((qlo 6 : ℚ) : ℝ) ≤ q 6 ∧ q 6 ≤ ((qhi 6 : ℚ) : ℝ) := by
  have h := zetaBracket 6 100 (by decide) (by decide)
  have hq₀ : qlo 6 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^6)⁻¹) + 1/52550502505 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^6)⁻¹) + 1/50000000000 ≤ qhi 6 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta7 : ((qlo 7 : ℚ) : ℝ) ≤ q 7 ∧ q 7 ≤ ((qhi 7 : ℚ) : ℝ) := by
  have h := zetaBracket 7 100 (by decide) (by decide)
  have hq₀ : qlo 7 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^7)⁻¹) + 1/6369120903606 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^7)⁻¹) + 1/6000000000000 ≤ qhi 7 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta8 : ((qlo 8 : ℚ) : ℝ) ≤ q 8 ∧ q 8 ≤ ((qhi 8 : ℚ) : ℝ) := by
  have h := zetaBracket 8 100 (by decide) (by decide)
  have hq₀ : qlo 8 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^8)⁻¹) + 1/750494746474907 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^8)⁻¹) + 1/700000000000000 ≤ qhi 8 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta9 : ((qlo 9 : ℚ) : ℝ) ≤ q 9 ∧ q 9 ≤ ((qhi 9 : ℚ) : ℝ) := by
  have h := zetaBracket 9 100 (by decide) (by decide)
  have hq₀ : qlo 9 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^9)⁻¹) + 1/86628536450246408 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^9)⁻¹) + 1/80000000000000000 ≤ qhi 9 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta10 : ((qlo 10 : ℚ) : ℝ) ≤ q 10 ∧ q 10 ≤ ((qhi 10 : ℚ) : ℝ) := by
  have h := zetaBracket 10 100 (by decide) (by decide)
  have hq₀ : qlo 10 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^10)⁻¹) + 1/9843167454159248109 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^10)⁻¹) + 1/9000000000000000000 ≤ qhi 10 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta11 : ((qlo 11 : ℚ) : ℝ) ≤ q 11 ∧ q 11 ≤ ((qhi 11 : ℚ) : ℝ) := by
  have h := zetaBracket 11 100 (by decide) (by decide)
  have hq₀ : qlo 11 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^11)⁻¹) + 1/1104622125411204510010 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^11)⁻¹) + 1/1000000000000000000000 ≤ qhi 11 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem checkedZeta12 : ((qlo 12 : ℚ) : ℝ) ≤ q 12 ∧ q 12 ≤ ((qhi 12 : ℚ) : ℝ) := by
  have h := zetaBracket 12 100 (by decide) (by decide)
  have hq₀ : qlo 12 ≤ (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^12)⁻¹) + 1/122723518133184821062111 := by decide +kernel
  have hq₁ : (∑ n ∈ Finset.range 100, ((n+1 : ℚ)^12)⁻¹) + 1/110000000000000000000000 ≤ qhi 12 := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hq₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hq₁
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at hc₀ hc₁
  constructor
  · refine hc₀.trans ?_
    norm_num at h ⊢
    exact h.1
  · refine le_trans ?_ hc₁
    norm_num at h ⊢
    exact h.2

private theorem prefixBounds : (544813/1250000 : ℝ) ≤ P 12 ∧ P 12 ≤ (1089693/2500000 : ℝ) := by
  have hb (k : ℕ) (hk : k ∈ Finset.Icc 2 12) :
      ((qlo k : ℚ) : ℝ) ≤ q k ∧ q k ≤ ((qhi k : ℚ) : ℝ) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
    interval_cases k
    · exact checkedZeta2
    · exact checkedZeta3
    · exact checkedZeta4
    · exact checkedZeta5
    · exact checkedZeta6
    · exact checkedZeta7
    · exact checkedZeta8
    · exact checkedZeta9
    · exact checkedZeta10
    · exact checkedZeta11
    · exact checkedZeta12
  have hp (k : ℕ) (hk : k ∈ Finset.Icc 2 12) : 0 < ((qlo k : ℚ) : ℝ) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
    interval_cases k <;> norm_num [qlo]
  have hpos (k : ℕ) (hk : k ∈ Finset.Icc 2 12) : 0 < q k :=
    (hp k hk).trans_le (hb k hk).1
  have hhi (k : ℕ) (hk : k ∈ Finset.Icc 2 12) : 0 < ((qhi k : ℚ) : ℝ) :=
    (hpos k hk).trans_le (hb k hk).2
  have h₀ : (∏ k ∈ Finset.Icc 2 12, (↑(qhi k) : ℝ)⁻¹) ≤ P 12 := by
    unfold P
    exact Finset.prod_le_prod₀ (fun k hk => inv_nonneg.mpr (hhi k hk).le)
      (fun k hk => (inv_le_inv₀ (hhi k hk) (hpos k hk)).2 (hb k hk).2)
  have h₁ : P 12 ≤ ∏ k ∈ Finset.Icc 2 12, (↑(qlo k) : ℝ)⁻¹ := by
    unfold P
    exact Finset.prod_le_prod₀ (fun k hk => inv_nonneg.mpr (hpos k hk).le)
      (fun k hk => (inv_le_inv₀ (hpos k hk) (hp k hk)).2 (hb k hk).1)
  have hr₀ : (544813/1250000 : ℚ) ≤ ∏ k ∈ Finset.Icc 2 12, (qhi k)⁻¹ := by decide +kernel
  have hr₁ : (∏ k ∈ Finset.Icc 2 12, (qlo k)⁻¹) ≤ (1089693/2500000 : ℚ) := by decide +kernel
  have hc₀ := (Rat.cast_le (K := ℝ)).mpr hr₀
  have hc₁ := (Rat.cast_le (K := ℝ)).mpr hr₁
  simp only [Rat.cast_prod,Rat.cast_inv,Rat.cast_div,Rat.cast_ofNat] at hc₀ hc₁
  exact ⟨hc₀.trans h₀, h₁.trans hc₁⟩

theorem target_bound : B24GaussClassCohenLenstraH1754Bound (347/1000000 : ℝ) := by
  obtain ⟨V,hV,hb⟩ := CLlimit
  obtain ⟨hL,hU⟩ := hb 12 (by decide)
  have hl : (435531/1000000 : ℝ) ≤ V := by
    have h := mul_le_mul_of_nonneg_right prefixBounds.1
      (show 0 ≤ 1-3*(1/2 : ℝ)^12 by norm_num)
    exact (by norm_num : (435531/1000000 : ℝ) ≤ (544813/1250000 : ℝ)*(1-3*(1/2 : ℝ)^12)).trans (h.trans hL)
  have hu : V ≤ (217939/500000 : ℝ) :=
    hU.trans (prefixBounds.2.trans (by norm_num))
  let Q := fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, (1 - ((2 : ℝ)^k)⁻¹)
  have hQ (N : ℕ) : Q N ≠ 0 := by
    unfold Q
    refine Finset.prod_ne_zero_iff.mpr (fun k hk => ?_)
    have hk₀ : k ≠ 0 := by have h := (Finset.mem_Icc.mp hk).1; omega
    have hp : 1 < (2 : ℝ)^k := one_lt_pow₀ (by norm_num) hk₀
    have hn : 0 < (2 : ℝ)^k := by positivity
    exact (sub_pos.mpr ((inv_lt_one₀ hn).2 hp)).ne'
  refine ⟨V,(435531/1000000 : ℚ),(217939/500000 : ℚ),?_,?_,?_,by norm_num⟩
  · change Tendsto (fun N => P N / Q N * Q N) atTop (𝓝 V)
    refine hV.congr (fun N => ?_)
    exact (div_mul_cancel₀ _ (hQ N)).symm
  · simpa using hl
  · simpa using hu

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
