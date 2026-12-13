/- CrowdSharp Constructive Sub-DAG Building Block: `VanDerWaerdenDag.GurvitsCapacityStepWitness`
   Role: Gurvits–Laurent–Schrijver H-stable derivative drop scaling capacity by (m / (m + 1))^m
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Locked Target Type: `VanDerWaerdenDag.Specs.GurvitsCapacityStepWitnessSpec`
   Required Export: `theorem gurvits_capacity_step_ok : VanDerWaerdenDag.Specs.GurvitsCapacityStepWitnessSpec := ...` inside `namespace VanDerWaerdenDag.GurvitsCapacityStepWitness` -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Complex.Convex
import VanDerWaerdenDag.Specs

open scoped Classical

/- Based on Leonid Gurvits (2008), https://arxiv.org/abs/0711.3496.
   For specialization, a factor (1+epsilon*t) avoids degree loss before differentiation. -/

namespace Mode5Gurvits
open Finset

private theorem product_le_average_power {n : ℕ} (hn : n ≠ 0) (z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) :
    (∏ i, z i) ≤ ((∑ i, z i)/(n : ℝ))^n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ham := Real.geom_mean_le_arith_mean (univ : Finset (Fin n)) (fun _ => (1:ℝ)) z
      (fun _ _ => zero_le_one) (by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using hp)
      (fun i _ => hz i)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ham
  have hi : 0 ≤ (∏ i, z i) ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg (prod_nonneg fun i _ => hz i) _
  have h := pow_le_pow_left₀ hi ham n
  simpa only [Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => hz i) hn] using h

theorem factored_slice_capacity (m : ℕ) (hm : 1 ≤ m) (a C : ℝ)
    (ha : 0 ≤ a) (hC : 0 < C) (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ t : ℝ, 0 < t → C*t ≤ a * ∏ i, (1+r i*t)) :
    C * ((m : ℝ) / ((m+1 : ℕ) : ℝ))^m ≤ a * ∑ i, r i := by
  let z := ∑ i, r i
  have hz : 0 ≤ z := sum_nonneg fun i _ => hr i
  have hz₀ : z ≠ 0 := by
    intro he
    have each (i : Fin (m+1)) : r i = 0 := by
      apply le_antisymm _ (hr i)
      have hh := single_le_sum (fun j _ => hr j) (mem_univ i)
      exact hh.trans_eq he
    have ht : 0 < (a+1)/C := by positivity
    have hh := h ((a+1)/C) ht
    simp only [each,zero_mul,add_zero,prod_const_one,mul_one] at hh
    rw [mul_comm C, div_mul_cancel₀ _ hC.ne'] at hh
    linarith
  have hzpos : 0 < z := lt_of_le_of_ne hz hz₀.symm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnpos : 0 < ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  let b := ((m+1 : ℕ) : ℝ)/(m : ℝ)
  let c := (m : ℝ)/((m+1 : ℕ) : ℝ)
  let t := b/z
  have hb : 0 < b := div_pos hnpos hmpos
  have hc : 0 < c := div_pos hmpos hnpos
  have ht : 0 < t := div_pos hb hzpos
  have hbc : b*c = 1 := by dsimp [b,c]; field_simp
  have hAvg : (∑ i : Fin (m+1), (1+r i*t))/((m+1 : ℕ):ℝ) = b := by
    rw [sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change (((m+1 : ℕ):ℝ)+z*t)/((m+1 : ℕ):ℝ)=b
    dsimp [t,b]
    push_cast
    field_simp
    <;> ring
  have hprod := product_le_average_power (Nat.succ_ne_zero m) (fun i => 1+r i*t)
    (fun i => by have := hr i; positivity)
  rw [hAvg] at hprod
  have hu := (h t ht).trans (mul_le_mul_of_nonneg_left hprod ha)
  change C * c^m ≤ a*z
  calc
    C*c^m = (C*t)*c^m/t := by field_simp
    _ ≤ (a*b^(m+1))*c^m/t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (pow_nonneg hc.le _)) ht.le
    _ = (a*b)*(b*c)^m/t := by rw [pow_succ,mul_pow]; ring
    _ = a*z := by rw [hbc,one_pow,mul_one]; dsimp [t]; field_simp

end Mode5Gurvits




namespace Mode5Gurvits
open Polynomial Filter
open scoped Topology

theorem eval_bounded_by_center (p : ℂ[X]) (N : ℕ) (hd : p.natDegree ≤ N)
    (z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ w : ℂ, ‖w-z‖ < δ → p.eval w ≠ 0)
    (w : ℂ) (hw : ‖w-z‖ ≤ δ) :
    ‖p.eval w‖ ≤ (2:ℝ)^N * ‖p.eval z‖ := by
  have hp : p ≠ 0 := by
    intro he
    exact h z (by simpa only [sub_self,norm_zero] using hδ) (by rw [he,eval_zero])
  have hroot (r : ℂ) (hr : r ∈ p.roots) : δ ≤ ‖z-r‖ := by
    by_contra hh
    have hrlt := lt_of_not_ge hh
    rw [norm_sub_rev] at hrlt
    exact h r hrlt ((mem_roots hp).mp hr)
  have hrbound (r : ℂ) (hr : r ∈ p.roots) : ‖w-r‖ ≤ 2 * ‖z-r‖ := by
    calc
      ‖w-r‖ = ‖(w-z)+(z-r)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w-z‖+‖z-r‖ := norm_add_le _ _
      _ ≤ 2*‖z-r‖ := by linarith [hroot r hr]
  have hx := Multiset.prod_map_le_prod_map₀ (fun r => ‖w-r‖) (fun r => 2*‖z-r‖)
    (fun r _ => norm_nonneg _) hrbound
  have hf := IsAlgClosed.splits p
  rw [Multiset.prod_map_mul] at hx
  simp only [Multiset.map_const',Multiset.prod_replicate,← hf.natDegree_eq_card_roots,
    ← Multiset.norm_prod_map] at hx
  rw [hf.eval_eq_prod_roots,hf.eval_eq_prod_roots,norm_mul,norm_mul]
  calc
    _ ≤ ‖p.leadingCoeff‖ * ((2:ℝ)^p.natDegree * ‖(p.roots.map (fun r => z-r)).prod‖) :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ (2:ℝ)^N * (‖p.leadingCoeff‖ * ‖(p.roots.map (fun r => z-r)).prod‖) := by
      rw [mul_left_comm ‖p.leadingCoeff‖]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem polynomial_limit_zero_of_center_zero (p : ℕ → ℂ[X]) (q : ℂ[X]) (N : ℕ)
    (hd : ∀ n, (p n).natDegree ≤ N) (z : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hn : ∀ n w, ‖w-z‖ < δ → (p n).eval w ≠ 0)
    (hlim : ∀ w, Tendsto (fun n => (p n).eval w) atTop (𝓝 (q.eval w)))
    (hz : q.eval z=0) :
    q=0 := by
  have hLocal (w : ℂ) (hw : ‖w-z‖≤δ) : q.eval w = 0 := by
    have h1 : Tendsto (fun n => ‖(p n).eval z‖) atTop (𝓝 (0:ℝ)) := by
      simpa only [hz,norm_zero] using (hlim z).norm
    have h2 := h1.const_mul ((2:ℝ)^N)
    rw [mul_zero] at h2
    have hbound (n : ℕ) := eval_bounded_by_center (p n) N (hd n) z δ hδ (hn n) w hw
    have hnormlim : Tendsto (fun n => ‖(p n).eval w‖) atTop (𝓝 (0:ℝ)) :=
      squeeze_zero (fun n => norm_nonneg _) hbound h2
    exact norm_eq_zero.mp (tendsto_nhds_unique (hlim w).norm hnormlim)
  let sample (k : ℕ) := z + Complex.ofReal ((δ / 2) / ((k : ℝ)+1))
  have hsample (k : ℕ) : ‖sample k-z‖ ≤ δ := by
    dsimp only [sample]
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hk : 1 ≤ ((k:ℝ)+1) := le_add_of_nonneg_left (by positivity)
    exact (div_le_self (by positivity) hk).trans (by linarith)
  have hinj : Function.Injective sample := by
    intro i j hij
    change z + Complex.ofReal ((δ/2)/((i:ℝ)+1)) = z + Complex.ofReal ((δ/2)/((j:ℝ)+1)) at hij
    have hr := Complex.ofReal_injective (add_left_cancel hij)
    have hd' : δ/2 ≠ 0 := by positivity
    have hi : ((i:ℝ)+1) ≠ 0 := by positivity
    have hj : ((j:ℝ)+1) ≠ 0 := by positivity
    have he : (δ/2) * ((j:ℝ)+1) = (δ/2) * ((i:ℝ)+1) :=
      (div_eq_div_iff hi hj).mp hr
    exact_mod_cast (add_right_cancel (mul_left_cancel₀ hd' he).symm)
  apply eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨k,rfl⟩
  exact hLocal _ (hsample k)

end Mode5Gurvits




namespace Mode5Gurvits
open VanDerWaerdenDag.Specs Finset Polynomial

private theorem mem_slice {m d : ℕ} {a : Fin m → ℕ} :
    a ∈ monomialSlice m d ↔ (∑ i, a i) = d := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr ?_,h⟩
    intro i
    have hh := single_le_sum (f:=a) (fun j _ => Nat.zero_le _) (mem_univ i)
    rw [h] at hh
    exact mem_range.mpr (Nat.lt_succ_of_le hh)

noncomputable def slicePoly (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ) (z : Fin m → ℂ) : ℂ[X] :=
  ∑ a ∈ monomialSlice (m+1) (m+1),
    Polynomial.C ((c a : ℂ) * ∏ i : Fin m, (z i)^a i.castSucc) * X^a (Fin.last m)

theorem slicePoly_eval (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ) (z : Fin m → ℂ) (t : ℂ) :
    (slicePoly m c z).eval t = evalHomogC (m+1) c (Fin.snoc z t) := by
  classical
  simp only [slicePoly,evalHomogC,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply sum_congr rfl
  intro a ha
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,mul_assoc]

theorem slicePoly_natDegree_le (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ) (z : Fin m → ℂ) :
    (slicePoly m c z).natDegree ≤ m+1 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hb := single_le_sum (f:=a) (fun i _ => Nat.zero_le _) (mem_univ (Fin.last m))
  rw [mem_slice.mp ha] at hb
  exact (natDegree_C_mul_X_pow_le _ _).trans hb

private theorem derivAtZeroSlice_snoc (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ) (a : Fin m → ℕ) :
    derivAtZeroSlice m c a = c (Fin.snoc a 1) := by
  unfold derivAtZeroSlice
  rfl

theorem slicePoly_coeff_one (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ) (z : Fin m → ℂ) :
    (slicePoly m c z).coeff 1 = evalHomogC m (derivAtZeroSlice m c) z := by
  classical
  simp only [slicePoly,evalHomogC,finsetSum_coeff,coeff_C_mul,coeff_X_pow, mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  symm
  apply sum_bij (fun (a : Fin m → ℕ) _ => (Fin.snoc a (1 : ℕ) : Fin (m+1) → ℕ))
  · intro a ha
    refine mem_filter.mpr ⟨mem_slice.mpr ?_,?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last,mem_slice.mp ha]
    · simp only [Fin.snoc_last]
  · intro a ha b hb h
    funext i
    simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc
  · intro a ha
    obtain ⟨hm,hl⟩ := mem_filter.mp ha
    let b : Fin m → ℕ := fun i => a i.castSucc
    refine ⟨b,mem_slice.mpr ?_,?_⟩
    · have h := mem_slice.mp hm
      rw [Fin.sum_univ_castSucc,← hl] at h
      exact Nat.add_right_cancel h
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hl
      · simp only [Fin.snoc_castSucc,b]
  · intro a ha
    simp only [derivAtZeroSlice_snoc,Fin.snoc_castSucc]

end Mode5Gurvits




namespace Mode5Gurvits
open VanDerWaerdenDag.Specs Finset Polynomial Filter
open scoped Topology

theorem real_slice_no_upper_root (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ)
    (hstable : IsHStableHomog (m+1) c) (x : Fin m → ℝ)
    (hnonzero : slicePoly m c (fun i => (x i : ℂ)) ≠ 0)
    (w : ℂ) (hw : 0 < w.im) :
    (slicePoly m c (fun i => (x i : ℂ))).eval w ≠ 0 := by
  intro hroot
  let Z (n : ℕ) (i : Fin m) := (x i : ℂ) + Complex.ofReal (1/((n:ℝ)+1))*Complex.I
  let p (n : ℕ) := slicePoly m c (Z n)
  let q := slicePoly m c (fun i => (x i : ℂ))
  have hlim (v : ℂ) : Tendsto (fun n => (p n).eval v) atTop (𝓝 (q.eval v)) := by
    let F (r : ℝ) := (slicePoly m c (fun i => (x i : ℂ) + Complex.ofReal r * Complex.I)).eval v
    have hcont : Continuous F := by
      unfold F slicePoly
      simp only [eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
      fun_prop
    have he : F 0 = q.eval v := by simp only [F,q,Complex.ofReal_zero,zero_mul,add_zero]
    rw [← he]
    exact hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have δpos : 0 < w.im/2 := by positivity
  have hnon (n : ℕ) (v : ℂ) (hv : ‖v-w‖ < w.im/2) : (p n).eval v ≠ 0 := by
    have hv' := (Complex.abs_im_le_norm (v-w)).trans_lt hv
    rw [Complex.sub_im,abs_lt] at hv'
    have hvpos : 0 < v.im := by linarith [hv'.1]
    change (slicePoly m c (Z n)).eval v ≠ 0
    rw [slicePoly_eval]
    apply hstable.2
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hvpos
    · rw [Fin.snoc_castSucc]
      simp only [Z,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,
        Complex.I_re,mul_one,mul_zero,add_zero,zero_add,Complex.ofReal_re]
      positivity
  exact hnonzero (polynomial_limit_zero_of_center_zero p q (m+1)
    (fun n => slicePoly_natDegree_le m c (Z n)) w (w.im/2) δpos hnon hlim hroot)

theorem slicePoly_eval_conj (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ) (x : Fin m → ℝ) (w : ℂ) :
    (slicePoly m c (fun i => (x i : ℂ))).eval (starRingEnd ℂ w) =
      starRingEnd ℂ ((slicePoly m c (fun i => (x i : ℂ))).eval w) := by
  classical
  simp only [slicePoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    map_sum,map_mul,map_prod,map_pow,Complex.conj_ofReal]
  simp only [eval_prod,eval_pow,eval_C,map_prod,map_pow,Complex.conj_ofReal]

theorem real_slice_roots_are_real (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ)
    (hstable : IsHStableHomog (m+1) c) (x : Fin m → ℝ)
    (hnonzero : slicePoly m c (fun i => (x i : ℂ)) ≠ 0)
    (w : ℂ) (hw : (slicePoly m c (fun i => (x i : ℂ))).IsRoot w) : w.im = 0 := by
  apply le_antisymm
  · exact le_of_not_gt (fun hpos => real_slice_no_upper_root m c hstable x hnonzero w hpos hw)
  · by_contra h
    have hpos : 0 < (starRingEnd ℂ w).im := by
      change 0 < -w.im
      exact neg_pos.mpr (lt_of_not_ge h)
    apply real_slice_no_upper_root m c hstable x hnonzero _ hpos
    rw [slicePoly_eval_conj]
    exact (map_eq_zero _).mpr hw

end Mode5Gurvits




namespace Mode5Gurvits
open Polynomial Filter Finset
open scoped Topology

private theorem positive_eval_of_positive_capacity (p : ℝ[X]) (C : ℝ) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → C*t ≤ p.eval t) : p ≠ 0 := by
  intro hp
  simpa only [hp,eval_zero,mul_one,not_le.mpr hC] using h 1 zero_lt_one

theorem capacity_of_real_rooted_polynomial (m : ℕ) (hm : 1 ≤ m) (p : ℝ[X]) (C : ℝ)
    (hC : 0 < C) (hdegree : p.natDegree ≤ m+1) (hsplit : p.Splits)
    (h0 : 0 ≤ p.eval 0) (h : ∀ t : ℝ, 0 < t → C*t ≤ p.eval t) :
    C * ((m : ℝ) / ((m+1 : ℕ) : ℝ))^m ≤ p.coeff 1 := by
  classical
  let a := p.eval 0
  have hp := positive_eval_of_positive_capacity p C hC h
  have hfac : ((m : ℝ) / ((m+1 : ℕ) : ℝ))^m ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith
  by_cases ha : a=0
  · have hdiv : ∀ t : ℝ, 0 < t → C ≤ p.divX.eval t := by
      intro t ht
      have he : p.eval t = p.divX.eval t * t := by
        have hh := congrArg (eval t) (divX_mul_X_add p)
        have h0' : p.coeff 0 = 0 := (coeff_zero_eq_eval_zero p).trans ha
        simpa only [eval_add,eval_mul,eval_X,eval_C,h0',add_zero] using hh.symm
      exact le_of_mul_le_mul_right (by rw [← he]; exact h t ht) ht
    have hc : C ≤ p.divX.eval 0 := by
      have hlim : Tendsto (fun n : ℕ => p.divX.eval (1/((n:ℝ)+1))) atTop (𝓝 (p.divX.eval 0)) :=
        p.divX.continuous.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto' hlim (fun n => hdiv _ (by positivity))
    rw [← coeff_zero_eq_eval_zero,coeff_divX,zero_add] at hc
    exact (mul_le_of_le_one_right hC.le hfac).trans hc
  · have hroot (u : ℝ) (hu : u ∈ p.roots) : u < 0 := by
      have hz := (mem_roots hp).mp hu
      rcases lt_trichotomy u 0 with hlt|heq|hgt
      · exact hlt
      · subst u
        exact (ha hz).elim
      · have hh := h u hgt
        rw [hz] at hh
        exact ((not_le_of_gt (mul_pos hC hgt)) hh).elim
    let L := p.roots.toList
    have hL : L.length ≤ m+1 := by simpa only [L,Multiset.length_toList,← hsplit.natDegree_eq_card_roots] using hdegree
    let R := (L.map (fun r => 1/(-r))) ++ List.replicate (m+1-L.length) 0
    have hR : R.length=m+1 := by simp only [R,List.length_append,List.length_map,List.length_replicate]; omega
    let r (i : Fin (m+1)) : ℝ := R.get (Fin.cast hR.symm i)
    have hOf : List.ofFn r = R := by
      apply List.ext_get
      · simp only [List.length_ofFn,hR]
      · intro k hk hk'
        simp only [List.get_eq_getElem,List.getElem_ofFn,r,Fin.cast_mk]
    have hr (i : Fin (m+1)) : 0 ≤ r i := by
      have hm : r i ∈ R := List.get_mem _ _
      simp only [R,List.mem_append,List.mem_map,Multiset.mem_toList] at hm
      rcases hm with ⟨u,hu,he⟩ | hm
      · rw [← he]
        exact div_nonneg zero_le_one (neg_nonneg.mpr (hroot u (Multiset.mem_toList.mp hu)).le)
      · rw [List.eq_of_mem_replicate hm]
    have hsum : (∑ i, r i) = (p.roots.map (fun u => 1/(-u))).sum := by
      rw [← List.sum_ofFn,hOf]
      simp only [R,List.sum_append,List.sum_replicate,nsmul_zero,add_zero,L]
      rw [← Multiset.sum_coe,← Multiset.map_coe,Multiset.coe_toList]
    have hprod (t : ℝ) : (∏ i, (1+r i*t)) = (p.roots.map (fun u => 1+(1/(-u))*t)).prod := by
      rw [← List.prod_ofFn]
      have hh := congrArg (List.map (fun u : ℝ => 1+u*t)) hOf
      rw [List.map_ofFn] at hh
      dsimp only [Function.comp_def] at hh
      rw [hh]
      simp only [R,List.map_append,List.prod_append,List.map_map,Function.comp_apply,List.map_replicate,
        zero_mul,add_zero,List.prod_replicate,one_pow,mul_one,L]
      rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]
      rfl
    have hpEval (t : ℝ) : p.eval t = a*(∏ i, (1+r i*t)) := by
      rw [hprod,show a = p.eval 0 by rfl,hsplit.eval_eq_prod_roots 0,hsplit.eval_eq_prod_roots t,mul_assoc,
        ← Multiset.prod_map_mul]
      congr 1
      congr 1
      apply Multiset.map_congr rfl
      intro u hu
      have hne : -u ≠ 0 := ne_of_gt (neg_pos.mpr (hroot u hu))
      field_simp [neg_ne_zero.mp hne]
      <;> ring
    have hcoef : p.coeff 1 = a*(∑ i, r i) := by
      have e : p.derivative.eval 0 = p.coeff 1 := by
        rw [← coeff_zero_eq_eval_zero,coeff_derivative]
        simp only [Nat.cast_zero,zero_add,mul_one]
      rw [hsum,← e,hsplit.eval_derivative_eq_eval_mul_sum ha]
      simp only [zero_sub,a]
    rw [hcoef]
    exact factored_slice_capacity m hm a C h0 hC r hr (fun t ht => (h t ht).trans_eq (hpEval t))

end Mode5Gurvits


namespace Mode5Gurvits
open VanDerWaerdenDag.Specs Finset Polynomial

noncomputable def realSlicePoly (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ) (x : Fin m → ℝ) : ℝ[X] :=
  ∑ a ∈ monomialSlice (m+1) (m+1),
    Polynomial.C (c a * ∏ i : Fin m, (x i)^a i.castSucc) * X^a (Fin.last m)

theorem realSlicePoly_map (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ) (x : Fin m → ℝ) :
    (realSlicePoly m c x).map Complex.ofRealHom = slicePoly m c (fun i => (x i:ℂ)) := by
  classical
  unfold realSlicePoly slicePoly
  rw [Polynomial.map_sum]
  apply sum_congr rfl
  intro a ha
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
  congr 2
  simp only [map_mul,map_prod,map_pow]
  rfl

private theorem evalHomog_real_coe (m : ℕ) (c : (Fin m → ℕ) → ℝ) (x : Fin m → ℝ) :
    (evalHomogR m c x : ℂ) = evalHomogC m c (fun i => (x i : ℂ)) := by
  classical
  simp only [evalHomogR,evalHomogC,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,
    Complex.ofReal_pow]

theorem capacity_drop_on_locked_slice (m : ℕ) (C : ℝ) (c : (Fin (m+1) → ℕ) → ℝ)
    (hm : 1 ≤ m) (hC : 0 < C) (hs : IsHStableHomog (m+1) c)
    (hCap : ∀ x : Fin (m + 1) → ℝ, (∀ i, 0 < x i) → C * (∏ i, x i) ≤ evalHomogR (m+1) c x)
    (y : Fin m → ℝ) (hy : ∀ i, 0 < y i) :
    (C * ((m : ℝ) / ((m+1 : ℕ) : ℝ))^m) * (∏ i, y i) ≤ evalHomogR m (derivAtZeroSlice m c) y := by
  classical
  let p := realSlicePoly m c y
  let cp := slicePoly m c (fun i => (y i : ℂ))
  have heq : p.map Complex.ofRealHom=cp := realSlicePoly_map m c y
  have heval (t : ℝ) : p.eval t = evalHomogR (m+1) c (Fin.snoc y t) := by
    apply Complex.ofReal_injective
    rw [evalHomog_real_coe]
    have hsnoc : (fun i => Complex.ofReal (Fin.snoc (α:=fun _ => ℝ) y t i)) =
        Fin.snoc (α:=fun _ => ℂ) (fun i => (y i : ℂ)) (t : ℂ) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    rw [hsnoc,← slicePoly_eval]
    change Complex.ofReal (p.eval t) = cp.eval (t : ℂ)
    rw [← heq,eval_map]
    exact (Polynomial.eval₂_at_apply (p:=p) Complex.ofRealHom t).symm
  have hcap' (t : ℝ) (ht : 0 < t) : (C * ∏ i, y i)*t ≤ p.eval t := by
    rw [heval]
    have hpos (i : Fin (m+1)) : 0 < ((Fin.snoc (α:=fun _ => ℝ) y t) i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using ht
      · simpa only [Fin.snoc_castSucc] using hy j
    have h := hCap _ hpos
    rw [Fin.prod_univ_castSucc] at h
    simpa only [Fin.snoc_castSucc,Fin.snoc_last,mul_assoc] using h
  have hcpos : 0 < C * ∏ i, y i := mul_pos hC (prod_pos fun i _ => hy i)
  have hp : p ≠ 0 := positive_eval_of_positive_capacity _ _ hcpos hcap'
  have hcp : cp ≠ 0 := by rw [← heq]; exact map_ne_zero hp
  have hdegree : p.natDegree ≤ m+1 := by
    rw [← natDegree_map_eq_of_injective (f:=Complex.ofRealHom) Complex.ofReal_injective,heq]
    exact slicePoly_natDegree_le m c _
  have hsplit : p.Splits := by
    apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
    intro z hz
    rw [heq] at hz
    have hr := real_slice_roots_are_real m c hs y hcp z ((mem_roots hcp).mp hz)
    exact ⟨z.re,Complex.ext (Complex.ofReal_re _) (by change (Complex.ofReal z.re).im = z.im; rw [Complex.ofReal_im,hr])⟩
  have hzero : 0 ≤ p.eval 0 := by
    rw [heval]
    apply sum_nonneg
    intro a ha
    apply mul_nonneg (hs.1 a ha)
    apply prod_nonneg
    intro i hi
    apply pow_nonneg
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last,le_refl]
    · simpa only [Fin.snoc_castSucc] using (hy j).le
  have hcoef : p.coeff 1 = evalHomogR m (derivAtZeroSlice m c) y := by
    apply Complex.ofReal_injective
    rw [evalHomog_real_coe,← slicePoly_coeff_one]
    change (p.coeff 1 : ℂ) = cp.coeff 1
    rw [← heq,coeff_map]
    rfl
  have hn := capacity_of_real_rooted_polynomial m hm p _ hcpos hdegree hsplit hzero hcap'
  rw [hcoef] at hn
  convert hn using 1 <;> ring

end Mode5Gurvits




namespace Mode5Gurvits
open VanDerWaerdenDag.Specs Finset Polynomial Filter
open scoped Topology

private theorem derivative_no_upper_root (p : ℂ[X]) (hd : 0 < p.degree)
    (hp : ∀ x : ℂ, 0 < x.im → p.eval x ≠ 0) (x : ℂ) (hx : 0 < x.im) :
    p.derivative.eval x ≠ 0 := by
  intro hz
  have hn : p.derivative ≠ 0 := by
    intro h
    have hconst := eq_C_of_derivative_eq_zero h
    have hdeg : p.degree ≤ 0 := hconst ▸ degree_C_le
    exact not_le_of_gt hd hdeg
  have hxR : x ∈ p.derivative.rootSet ℂ := (mem_rootSet.mpr ⟨hn,hz⟩)
  have hs : p.rootSet ℂ ⊆ {v : ℂ | v.im ≤ 0} := by
    intro v hv
    change v.im ≤ 0
    by_contra! hvpos
    exact hp v hvpos (mem_rootSet.mp hv).2
  have hc := convexHull_min hs (convex_halfSpace_im_le 0)
  exact not_le_of_gt hx (hc (rootSet_derivative_subset_convexHull_rootSet hd hxR))

private noncomputable def regularizedWeight (ε u : ℂ) (k : ℕ) : ℂ :=
  (((X : ℂ[X])^k)*(1 + Polynomial.C ε * X)).derivative.eval u

private noncomputable def regEval (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ)
    (z : Fin m → ℂ) (ε u : ℂ) : ℂ :=
  ∑ a ∈ monomialSlice (m+1) (m+1),
    ((c a : ℂ) * ∏ i : Fin m, z i ^ a i.castSucc) * regularizedWeight ε u (a (Fin.last m))

private theorem regEval_eq (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ)
    (z : Fin m → ℂ) (ε u : ℂ) :
    regEval m c z ε u =
      (slicePoly m c z * (1 + Polynomial.C ε * X)).derivative.eval u := by
  classical
  simp only [regEval,regularizedWeight,slicePoly,Finset.sum_mul,derivative_sum,eval_finsetSum]
  apply sum_congr rfl
  intro a ha
  simp only [mul_assoc,derivative_C_mul,eval_mul,eval_C]

private theorem regEval_ne_zero (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ)
    (hs : IsHStableHomog (m+1) c) (z : Fin m → ℂ) (hz : ∀ i, 0 < (z i).im)
    (ε : ℝ) (hε : 0 < ε) (u : ℂ) (hu : 0 < u.im) :
    regEval m c z ε u ≠ 0 := by
  rw [regEval_eq]
  let P := slicePoly m c z
  let L : ℂ[X] := 1+Polynomial.C (ε:ℂ)*X
  have hP (t : ℂ) (ht : 0 < t.im) : P.eval t ≠ 0 := by
    change (slicePoly m c z).eval t ≠ 0
    rw [slicePoly_eval]
    apply hs.2
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using ht
    · simpa only [Fin.snoc_castSucc] using hz j
  have hp : P ≠ 0 := fun h => hP Complex.I (by simp only [Complex.I_im,zero_lt_one]) (by rw [h,eval_zero])
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hL : L.natDegree=1 := by
    dsimp only [L]
    rw [add_comm,natDegree_add_one,natDegree_C_mul_X _ hεC]
  have hLn : L ≠ 0 := by intro h; rw [h,natDegree_zero] at hL; omega
  have hd : 0 < (P*L).degree := by
    rw [degree_eq_natDegree (mul_ne_zero hp hLn),natDegree_mul hp hLn,hL]
    exact_mod_cast Nat.succ_pos P.natDegree
  apply derivative_no_upper_root (P*L) hd _ u hu
  intro t ht
  rw [eval_mul]
  refine mul_ne_zero (hP t ht) (fun h0 => ?_)
  have eq : (1 : ℂ)+(ε : ℂ)*t=0 := by
    simpa only [L,eval_add,eval_one,eval_mul,eval_C,eval_X] using h0
  have him : ε*t.im=0 := by
    simpa only [Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,zero_add,Complex.zero_im] using congrArg Complex.im eq
  exact (mul_pos hε ht).ne' him

private noncomputable def regLine (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ)
    (z v : Fin m → ℂ) (ε u : ℂ) : ℂ[X] :=
  ∑ a ∈ monomialSlice (m+1) (m+1), Polynomial.C ((c a : ℂ)*regularizedWeight ε u (a (Fin.last m))) *
    ∏ i : Fin m, (Polynomial.C (z i) + Polynomial.C (v i)*X) ^ a i.castSucc

private theorem regLine_eval (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ)
    (z v : Fin m → ℂ) (ε u t : ℂ) :
    (regLine m c z v ε u).eval t = regEval m c (fun j => z j+v j*t) ε u := by
  classical
  simp only [regLine,regEval,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,eval_add,eval_X]
  apply sum_congr rfl
  intro a ha
  ring

private theorem regLine_natDegree (m : ℕ) (c : (Fin (m+1) → ℕ) → ℝ)
    (z v : Fin m → ℂ) (ε u : ℂ) :
    (regLine m c z v ε u).natDegree ≤ m+1 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro a ha
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  have hline (i : Fin m) : (Polynomial.C (z i) + Polynomial.C (v i)*X : ℂ[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact Nat.zero_le _) (by simpa only [pow_one] using natDegree_C_mul_X_pow_le (v i) 1)
  have hpow (i : Fin m) :
      ((Polynomial.C (z i) + Polynomial.C (v i)*X : ℂ[X]) ^ a i.castSucc).natDegree ≤ a i.castSucc :=
    natDegree_pow_le_of_le _ (hline i) |>.trans_eq (Nat.mul_one _)
  apply (sum_le_sum fun i _ => hpow i).trans
  have hsum := mem_slice.mp ha
  rw [Fin.sum_univ_castSucc] at hsum
  omega

theorem derivative_slice_hstable (m : ℕ) (C : ℝ) (c : (Fin (m+1) → ℕ) → ℝ)
    (hm : 1 ≤ m) (hC : 0 < C) (hs : IsHStableHomog (m+1) c)
    (hCap : ∀ x : Fin (m + 1) → ℝ, (∀ i, 0 < x i) → C * (∏ i, x i) ≤ evalHomogR (m+1) c x) :
    IsHStableHomog m (derivAtZeroSlice m c) := by
  classical
  refine ⟨?_,?_⟩
  · intro a ha
    rw [derivAtZeroSlice_snoc]
    apply hs.1
    rw [mem_slice,Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,mem_slice.mp ha]
  · intro z hz hzZero
    let v (j : Fin m) := (1 : ℂ) - z j
    let eps (n : ℕ) : ℝ := 1/((n : ℝ)+1)
    have epspos (n : ℕ) : 0 < eps n := by dsimp only [eps]; positivity
    have epsTo : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let p (n : ℕ) := regLine m c z v (eps n : ℂ) ((eps n : ℂ)*Complex.I)
    let q := regLine m c z v 0 0
    have hlim (t : ℂ) : Tendsto (fun n => (p n).eval t) atTop (𝓝 (q.eval t)) := by
      let F (r : ℝ) := regEval m c (fun j => z j + v j*t) (r : ℂ) ((r : ℂ)*Complex.I)
      have hcont : Continuous F := by
        simp only [F,regEval,regularizedWeight,derivative_mul,derivative_add,derivative_one,
          derivative_C_mul,derivative_X,derivative_pow,derivative_C,eval_add,eval_mul,eval_one,eval_pow,eval_C,eval_X,eval_zero]
        fun_prop
      have e₁ (n : ℕ) : (p n).eval t = F (eps n) := regLine_eval .. 
      have e₂ : q.eval t = F 0 := by simpa only [F,q,Complex.ofReal_zero,zero_mul] using regLine_eval m c z v 0 0 t
      simp only [e₁,e₂]
      exact hcont.continuousAt.tendsto.comp epsTo
    have hzero (w : Fin m → ℂ) : regEval m c w 0 0 = evalHomogC m (derivAtZeroSlice m c) w := by
      rw [regEval_eq,Polynomial.C_0,zero_mul,add_zero,mul_one,← slicePoly_coeff_one]
      rw [← coeff_zero_eq_eval_zero,coeff_derivative]
      simp only [zero_add,Nat.cast_zero,mul_one]
    have hone : q.eval 1 = (evalHomogR m (derivAtZeroSlice m c) (fun _ => 1) : ℂ) := by
      change (regLine m c z v 0 0).eval 1 = _
      rw [regLine_eval,hzero,evalHomog_real_coe]
      congr
      funext i
      change z i + ((1 : ℂ)-z i)*1 = (1:ℂ)
      ring
    have hq : q ≠ 0 := by
      intro h
      have hpos := capacity_drop_on_locked_slice m C c hm hC hs hCap (fun _ => 1) (fun _ => zero_lt_one)
      simp only [prod_const_one,mul_one] at hpos
      have hh := (Complex.ofReal_eq_zero.mp (hone.symm.trans (show q.eval 1 = 0 by rw [h,eval_zero])))
      rw [hh] at hpos
      exact (not_le_of_gt (by positivity) hpos)
    have hqZero : q.eval 0 = 0 := by
      change (regLine m c z v 0 0).eval 0 = 0
      simpa only [regLine_eval,mul_zero,add_zero,hzero] using hzZero
    have hloc : ∀ᶠ t : ℂ in 𝓝 0, ∀ i, 0 < (z i + v i*t).im := by
      have he : ∀ i ∈ (Set.univ : Set (Fin m)), ∀ᶠ t : ℂ in 𝓝 0, 0 < (z i + v i*t).im := by
        intro i _
        have hc : Continuous (fun t : ℂ => (z i+v i*t).im) := by fun_prop
        have h0 : 0 < (z i+v i*(0:ℂ)).im := by simpa only [mul_zero,add_zero] using hz i
        exact hc.continuousAt.eventually (Ioi_mem_nhds h0)
      simpa only [Set.mem_univ,true_implies] using (Filter.eventually_all_finite Set.finite_univ).mpr he
    obtain ⟨δ,hδ,hsubset⟩ := Metric.mem_nhds_iff.mp hloc
    have hN (n : ℕ) (t : ℂ) (ht : ‖t-0‖<δ) : (p n).eval t ≠ 0 := by
      change (regLine m c z v (eps n : ℂ) ((eps n : ℂ)*Complex.I)).eval t ≠ 0
      rw [regLine_eval]
      apply regEval_ne_zero m c hs _ (hsubset (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using ht)))
        _ (epspos n)
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,
        mul_zero,add_zero]
      exact epspos n
    exact hq (polynomial_limit_zero_of_center_zero p q (m+1)
      (fun n => regLine_natDegree ..) 0 δ hδ hN hlim hqZero)

theorem exact_gurvits_capacity_step : GurvitsCapacityStepWitnessSpec := by
  intro m C c hm hC hs hCap
  exact ⟨derivative_slice_hstable _ _ _ hm hC hs hCap,capacity_drop_on_locked_slice _ _ _ hm hC hs hCap⟩

end Mode5Gurvits


namespace VanDerWaerdenDag.GurvitsCapacityStepWitness

-- Replace this comment with a complete, 0-sorry Lean v4.36.0 proof:
-- theorem gurvits_capacity_step_ok : VanDerWaerdenDag.Specs.GurvitsCapacityStepWitnessSpec := by
--   ...

theorem gurvits_capacity_step_ok : VanDerWaerdenDag.Specs.GurvitsCapacityStepWitnessSpec :=
  Mode5Gurvits.exact_gurvits_capacity_step

end VanDerWaerdenDag.GurvitsCapacityStepWitness

#print axioms VanDerWaerdenDag.GurvitsCapacityStepWitness.gurvits_capacity_step_ok
