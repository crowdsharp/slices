import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b57-partition-distinct-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Distinct-Partition Upper Constant:
    for all `n ≥ 1`, `q(n) ≤ exp(C √n)` (exact asymptotic `C = π / √3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup)).card : ℝ) ≤
      Real.exp (C * Real.sqrt (n : ℝ))

private def partSize {n : ℕ} (m : ℕ) (i : Fin n) : ℕ := m*i.val+1

private theorem partSize_inj {n m : ℕ} (hm : 0<m) :
    Function.Injective (partSize (n:=n) m) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left hm
  unfold partSize at h
  omega

private theorem partCount_le {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    p.parts.count k ≤ n := by
  have hcard : p.parts.card ≤ p.parts.sum := by
    have h := Multiset.card_nsmul_le_sum (s:=p.parts) (a:=1) (fun i hi => p.parts_pos hi)
    simpa only [Nat.nsmul_eq_mul,mul_one] using h
  rw [p.parts_sum] at hcard
  exact (Multiset.count_le_card _ _).trans hcard

private def partCode {n : ℕ} (m : ℕ) (p : Nat.Partition n) (i : Fin n) : Fin (n+1) :=
  ⟨p.parts.count (partSize m i),Nat.lt_succ_of_le (partCount_le p _)⟩

private theorem part_weight {n m : ℕ} (hm : 0<m) (p : Nat.Partition n)
    (hp : ∀ j ∈ p.parts, ∃ i : Fin n, partSize m i=j) :
    (∑ i : Fin n, partSize m i * (partCode m p i).val)=n := by
  let S := (Finset.univ : Finset (Fin n)).image (partSize m)
  have hS : p.parts.toFinset ⊆ S := by
    intro j hj
    obtain ⟨i,hi⟩ := hp j (Multiset.mem_toFinset.mp hj)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  calc
    _ = ∑ j ∈ S, j*p.parts.count j := by
      rw [Finset.sum_image (partSize_inj hm).injOn]
      rfl
    _ = ∑ j ∈ p.parts.toFinset,j*p.parts.count j := by
      symm
      apply Finset.sum_subset hS
      intro j _ hj
      rw [Multiset.count_eq_zero.mpr (by simpa only [Multiset.mem_toFinset] using hj),mul_zero]
    _ = n := by
      simp_rw [mul_comm _ (p.parts.count _)]
      have h := Finset.sum_multiset_count (s:=p.parts)
      simpa only [Nat.nsmul_eq_mul,p.parts_sum] using h.symm

private theorem part_code_inj {n m : ℕ} (T : Finset (Nat.Partition n))
    (hT : ∀ p∈T, ∀ j ∈ p.parts, ∃ i : Fin n, partSize m i=j) :
    Set.InjOn (partCode m) (T : Set (Nat.Partition n)) := by
  intro p hp q hq h
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro j
  by_cases hj : j∈p.parts
  · obtain ⟨i,rfl⟩ := hT p hp j hj
    exact congrArg Fin.val (congrFun h i)
  · by_cases hqj : j∈q.parts
    · obtain ⟨i,rfl⟩ := hT q hq j hqj
      exact congrArg Fin.val (congrFun h i)
    · rw [Multiset.count_eq_zero.mpr hj,Multiset.count_eq_zero.mpr hqj]

private theorem geom_step_le (m : ℕ) (hm : m=1∨m=2) {y : ℝ} (hy : 0<y) :
    Real.exp (-y)/(1-Real.exp (-(m:ℝ)*y)) ≤ 1/((m:ℝ)*y) := by
  have hm₀ : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have h₀ : Real.exp (-(m:ℝ)*y) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos hm₀ hy])
  have hdiff : (m:ℝ)*y ≤ Real.exp y-Real.exp ((1-(m:ℝ))*y) := by
    rcases hm with rfl|rfl
    · simpa only [Nat.cast_one,one_mul,sub_self,zero_mul,Real.exp_zero] using
        (le_sub_iff_add_le.mpr (Real.add_one_le_exp y))
    · have h := Real.self_le_sinh_iff.mpr hy.le
      simp only [Real.sinh,Complex.sinh,Complex.div_ofNat_re,Complex.sub_re,
        ← Complex.ofReal_neg,Complex.exp_ofReal_re] at h
      norm_num
      linarith only [h]
  have h := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (-y)).le
  rw [mul_sub,← Real.exp_add,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    show -y+(1-(m:ℝ))*y=-(m:ℝ)*y by ring] at h
  exact (div_le_div_iff₀ (by linarith) (mul_pos hm₀ hy)).2 (by simpa only [one_mul] using h)

private theorem row_geometric {n m : ℕ} (hm : m=1∨m=2) {t : ℝ} (ht : 0<t) (k : ℕ) :
    (∑ i : Fin n, (Real.exp (-t*(partSize m i:ℝ)))^(k+1)) ≤
      1/((m:ℝ)*(t*((k:ℝ)+1))) := by
  let y := t*((k:ℝ)+1)
  have hy : 0<y := by dsimp [y]; positivity
  have hm₀ : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have he₀ := (Real.exp_pos (-(m:ℝ)*y)).le
  have he₁ : Real.exp (-(m:ℝ)*y)<1 := Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos hm₀ hy])
  have hterm (i : Fin n) : (Real.exp (-t*(partSize m i:ℝ)))^(k+1) =
      Real.exp (-y)*(Real.exp (-(m:ℝ)*y))^i.val := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    unfold partSize y
    push_cast
    ring
  simp_rw [hterm,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range]
  have hs := summable_geometric_of_lt_one he₀ he₁
  have hsum := hs.sum_le_tsum (Finset.range n) (fun j _ => pow_nonneg he₀ j)
  rw [tsum_geometric_of_lt_one he₀ he₁] at hsum
  have h := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-y)).le
  rw [← div_eq_mul_inv] at h
  exact h.trans (geom_step_le m hm hy)

private theorem prod_partition_bound {n m : ℕ} (hm : m=1∨m=2) {t : ℝ} (ht : 0<t) :
    (∏ i : Fin n, (1-Real.exp (-t*(partSize m i:ℝ)))⁻¹) ≤
      Real.exp (Real.pi^2/(6*((m:ℝ)*t))) := by
  let q (i : Fin n) := Real.exp (-t*(partSize m i:ℝ))
  have hq₀ (i : Fin n) : 0≤q i := (Real.exp_pos _).le
  have hq₁ (i : Fin n) : q i<1 := by
    apply Real.exp_lt_one_iff.mpr
    change -t*(partSize m i:ℝ)<0
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by unfold partSize; positivity)
  let f (i : Fin n) (k : ℕ) := q i ^ (k+1)/((k:ℝ)+1)
  have hf (i : Fin n) : HasSum (f i) (-Real.log (1-q i)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg (hq₀ i)]; exact hq₁ i)
  have hs : Summable (fun k => ∑ i : Fin n, f i k) :=
    summable_sum (s:=Finset.univ) (fun i _ => (hf i).summable)
  have hsum : ∑ i : Fin n, -Real.log (1-q i) = ∑' k, ∑ i : Fin n, f i k := by
    rw [Summable.tsum_finsetSum (fun i _ => (hf i).summable)]
    simp only [(hf _).tsum_eq]
  have hrt (k : ℕ) : (∑ i : Fin n, f i k) ≤ (1/((k:ℝ)+1)^2)/((m:ℝ)*t) := by
    have h := row_geometric (n:=n) hm ht k
    unfold f q
    rw [← Finset.sum_div]
    refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
    have hm₀ : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    field_simp
    rfl
  have hz : HasSum (fun k : ℕ => 1/((k:ℝ)+1)^2) (Real.pi^2/6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by decide : 2≠0),div_zero,sub_zero,
      Nat.cast_add,Nat.cast_one] using h
  have hbound := hs.tsum_le_tsum hrt (hz.div_const ((m:ℝ)*t)).summable
  rw [← hsum,(hz.div_const _).tsum_eq,div_div] at hbound
  change (∏ i : Fin n, (1-q i)⁻¹) ≤ _
  have hpos (i : Fin n) : 0<(1-q i)⁻¹ := inv_pos.mpr (sub_pos.mpr (hq₁ i))
  have hp : 0 < ∏ i : Fin n, (1-q i)⁻¹ := Finset.prod_pos (fun i _ => hpos i)
  apply (Real.log_le_iff_le_exp hp).mp
  rw [Real.log_prod (fun i _ => (hpos i).ne')]
  simp_rw [Real.log_inv]
  exact hbound

private theorem partition_mid {n m : ℕ} (hm : m=1∨m=2) {t : ℝ} (ht : 0<t)
    (T : Finset (Nat.Partition n))
    (hT : ∀ p∈T, ∀ j ∈ p.parts, ∃ i : Fin n, partSize m i=j) :
    (T.card:ℝ) ≤ Real.exp (Real.pi^2/(6*((m:ℝ)*t))+t*(n:ℝ)) := by
  classical
  let q (i : Fin n) := Real.exp (-t*(partSize m i:ℝ))
  let w (u : Fin n → Fin (n+1)) : ℝ := ∏ i : Fin n, q i ^ (u i).val
  have hW (u : Fin n → Fin (n+1)) : 0≤w u := by unfold w q; positivity
  have hw (p : Nat.Partition n) (hp : p∈T) : w (partCode m p) = Real.exp (-t*(n:ℝ)) := by
    unfold w q
    simp_rw [← Real.exp_nat_mul,← Real.exp_sum]
    congr 1
    have hWeight := congrArg (fun x : ℕ => (x:ℝ)) (part_weight (show 0<m by omega) p (hT p hp))
    push_cast at hWeight
    calc
      _ = (-t)*∑ i : Fin n, (partSize m i:ℝ)*((partCode m p i).val:ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hWeight]
  have h₁ : (T.card:ℝ)*Real.exp (-t*(n:ℝ)) ≤ ∑ u : Fin n → Fin (n+1), w u := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) (Finset.subset_univ (T.image (partCode m)))
      (fun i _ _ => hW i)
    rw [Finset.sum_image (part_code_inj T hT)] at h
    rw [Finset.sum_congr rfl (fun p hp => hw p hp),Finset.sum_const,nsmul_eq_mul] at h
    exact h
  have h₂ : (∑ u : Fin n → Fin (n+1), w u) ≤ ∏ i : Fin n, (1-q i)⁻¹ := by
    unfold w
    rw [← Fintype.prod_sum (fun i (j : Fin (n+1)) => q i ^ j.val)]
    apply Finset.prod_le_prod₀
    · intro i _
      unfold q
      positivity
    · intro i _
      have hq₀ : 0≤q i := (Real.exp_pos _).le
      have hq₁ : q i<1 := by
        apply Real.exp_lt_one_iff.mpr
        change -t*(partSize m i:ℝ)<0
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by unfold partSize; positivity)
      rw [Fin.sum_univ_eq_sum_range]
      have h := (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum (Finset.range (n+1))
        (fun j _ => pow_nonneg hq₀ j)
      rwa [tsum_geometric_of_lt_one hq₀ hq₁] at h
  have hb := h₁.trans (h₂.trans (prod_partition_bound (n:=n) hm ht))
  have hh := (le_div_iff₀ (Real.exp_pos (-t*(n:ℝ)))).mpr hb
  rwa [← Real.exp_sub,neg_mul,sub_neg_eq_add] at hh

private theorem partition_upper {n m : ℕ} (hn : 1≤n) (hm : m=1∨m=2)
    {C : ℝ} (hC : 0<C) (hc : Real.pi^2 ≤ 3*(m:ℝ)*C^2/2)
    (T : Finset (Nat.Partition n))
    (hT : ∀ p∈T, ∀ j ∈ p.parts, ∃ i : Fin n, partSize m i=j) :
    (T.card:ℝ) ≤ Real.exp (C * Real.sqrt (n:ℝ)) := by
  let r := Real.sqrt (n:ℝ)
  let t := C/(2*r)
  have hr : 0<r := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hr2 : r^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have ht : 0<t := div_pos hC (by positivity)
  have hm₀ : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  refine (partition_mid hm ht T hT).trans (Real.exp_le_exp.mpr ?_)
  have hsum : t*(n:ℝ)=C*r/2 := by
    rw [← hr2]
    dsimp [t]
    field_simp
  rw [hsum]
  have hh : Real.pi^2/(6*((m:ℝ)*t)) ≤ C*r/2 := by
    apply (div_le_iff₀ (by positivity)).2
    suffices hh : (C*r/2)*(6*((m:ℝ)*t)) = 3*(m:ℝ)*C^2/2 by rw [hh]; exact hc
    dsimp [t]
    field_simp
    ring
  linarith only [hh]

theorem target_bound : target_pred (1813799364235/1000000000000) := by
  intro n hn
  have hc : Real.pi^2 ≤ (3:ℝ)*2*(1813799364235/1000000000000)^2/2 := by
    refine (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2).trans ?_
    norm_num
  change ((Nat.Partition.distincts n).card:ℝ) ≤ _
  rw [← Nat.Partition.card_odds_eq_card_distincts]
  apply partition_upper (m:=2) hn (Or.inr rfl) (by norm_num) hc
  intro p hp j hj
  have hh := (Finset.mem_filter.mp hp).2 j hj
  have h₀ := p.parts_pos hj
  have h₁ := p.le_of_mem_parts hj
  change ¬Even j at hh
  rw [Nat.even_iff] at hh
  exact ⟨⟨j/2,by omega⟩,by change 2*(j/2)+1=j; omega⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
