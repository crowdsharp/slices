import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option maxHeartbeats 400000

open Finset MvPolynomial

namespace CrowdSharpEGZ

private noncomputable def moment {ι : Type*} {p : ℕ} (s : Finset ι)
    (weight : ι → ZMod p) : MvPolynomial s (ZMod p) :=
  ∑ i : s, weight i • X i ^ (p - 1)

private theorem degree_moment {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (weight : ι → ZMod p) :
    (moment s weight).totalDegree ≤ p - 1 := by
  unfold moment
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le

section Support

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pointSupport {p : ℕ} (x : ι → ZMod p) : Finset ι :=
  Finset.univ.filter fun i => x i ≠ 0

omit [DecidableEq ι] in
theorem mem_pointSupport {p : ℕ} {x : ι → ZMod p} {i : ι} :
    i ∈ pointSupport x ↔ x i ≠ 0 := by simp only [pointSupport, Finset.mem_filter, Finset.mem_univ, true_and]

private def fixedSupportEquiv {p : ℕ} (T : Finset ι) :
    {x : ι → ZMod p // pointSupport x = T} ≃ (T → {z : ZMod p // z ≠ 0}) where
  toFun x i := ⟨x.val i, mem_pointSupport.mp (by rw [x.property]; exact i.property)⟩
  invFun y := ⟨fun i => if h : i ∈ T then (y ⟨i,h⟩).val else 0, by
    ext i
    rw [mem_pointSupport]
    by_cases h : i ∈ T
    · rw [dite_eq_left h]
      exact iff_of_true (y ⟨i,h⟩).property h
    · rw [dite_eq_right h]
      exact iff_of_false (not_not_intro rfl) h⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    change (if h : i ∈ T then x.val i else 0) = x.val i
    by_cases h : i ∈ T
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      by_contra he
      exact h (x.property ▸ mem_pointSupport.mpr (Ne.symm he))
  right_inv := by
    intro y
    funext i
    apply Subtype.ext
    change (if h : (i : ι) ∈ T then (y ⟨i,h⟩).val else 0) = (y i).val
    rw [dite_eq_left i.property]

theorem card_fixed_support {p : ℕ} [NeZero p] (T : Finset ι) :
    Fintype.card {x : ι → ZMod p // pointSupport x = T} = (p - 1) ^ T.card := by
  rw [Fintype.card_congr (fixedSupportEquiv T), Fintype.card_fun, Fintype.card_coe]
  rw [Fintype.card_subtype_compl (fun z : ZMod p => z = 0), Fintype.card_subtype_eq, ZMod.card]

private def supportFibers {p : ℕ} (P : Finset ι → Prop) :
    {x : ι → ZMod p // P (pointSupport x)} ≃
      Σ T : {T : Finset ι // P T}, {x : ι → ZMod p // pointSupport x = T.val} where
  toFun x := ⟨⟨pointSupport x.val,x.property⟩,⟨x.val,rfl⟩⟩
  invFun item := ⟨item.2.val, item.2.property.symm ▸ item.1.property⟩
  left_inv x := rfl
  right_inv item := by
    obtain ⟨⟨T,hT⟩,x,hx⟩ := item
    dsimp at hx
    subst T
    rfl

theorem card_support_fibers {p : ℕ} [NeZero p]
    (P : Finset ι → Prop) [DecidablePred P] :
    Fintype.card {x : ι → ZMod p // P (pointSupport x)} =
      ∑ T : {T : Finset ι // P T}, (p - 1) ^ T.val.card := by
  rw [Fintype.card_congr (supportFibers P), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun T _ => card_fixed_support T.val

end Support


private theorem eval_moment_eq_sum {ι : Type*} {p : ℕ} [Fact p.Prime] [DecidableEq ι]
    {s : Finset ι} (x : s → ZMod p) (weight : ι → ZMod p) :
    eval x (moment s weight) = ∑ i ∈ pointSupport x, weight i.val := by
  simp [moment, pointSupport, Finset.sum_filter, ZMod.pow_card_sub_one]

theorem signed_zero_sum_supports {ι : Type*} {s : Finset ι} {p d : ℕ}
    (hp : p.Prime) (hsize : (d + 1) * (p - 1) < s.card)
    (a : ι → Fin d → ZMod p) :
    (∑ T : {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0},
      (-1 : ZMod p) ^ T.val.card) = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let weight : Option (Fin d) → ι → ZMod p
    | none => fun _ => 1
    | some j => fun i => a i j
  let family := fun j => moment s (weight j)
  let P (T : Finset s) := (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0
  let Solutions := {x : s → ZMod p // ∀ j, eval x (family j) = 0}
  have hpred (x : s → ZMod p) : (∀ j, eval x (family j) = 0) ↔ P (pointSupport x) := by
    constructor
    · intro hx
      constructor
      · have hz := hx none
        change eval x (moment s (fun _ => 1)) = 0 at hz
        rw [eval_moment_eq_sum] at hz
        simpa only [Finset.sum_const, nsmul_one] using hz
      · ext j
        have hz := hx (some j)
        change eval x (moment s (fun i => a i j)) = 0 at hz
        rw [eval_moment_eq_sum] at hz
        simpa only [Finset.sum_apply, Pi.zero_apply] using hz
    · rintro ⟨hc,hs⟩ (_ | j)
      · change eval x (moment s (fun _ => 1)) = 0
        rw [eval_moment_eq_sum]
        simpa only [Finset.sum_const, nsmul_one] using hc
      · change eval x (moment s (fun i => a i j)) = 0
        rw [eval_moment_eq_sum]
        simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hs j
  have hd : (∑ j, (family j).totalDegree) < Fintype.card s := by
    calc
      _ ≤ ∑ _j : Option (Fin d), (p - 1) :=
        Finset.sum_le_sum fun j _ => degree_moment _ _
      _ = (d + 1) * (p - 1) := by simp
      _ < _ := by simpa using hsize
  have hdiv : p ∣ Fintype.card Solutions := char_dvd_card_solutions_of_fintype_sum_lt p hd
  have hcast : (Fintype.card Solutions : ZMod p) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdiv
  have hsupp : Solutions ≃ {x : s → ZMod p // P (pointSupport x)} :=
    Equiv.subtypeEquivRight hpred
  rw [Fintype.card_congr hsupp, card_support_fibers (p := p) P, Nat.cast_sum] at hcast
  simpa only [P, Nat.cast_pow, Nat.cast_sub (show 1 ≤ p from hp.pos), ZMod.natCast_self,
    Nat.cast_one, zero_sub] using hcast


noncomputable def zeroCount {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) (k : ℕ) : ℕ :=
  ((s.powersetCard k).filter fun t => ∑ i ∈ t, a i = 0).card

theorem zeroCount_zero {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) : zeroCount s a 0 = 1 := by
  classical
  unfold zeroCount
  rw [show ((s.powersetCard 0).filter fun t => ∑ i ∈ t, a i = 0) = {∅} by ext t; simp; rintro rfl; exact Finset.sum_empty]
  exact Finset.card_singleton _

theorem zeroCount_eq_zero_iff {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) (k : ℕ) :
    zeroCount s a k = 0 ↔ ¬ ∃ t ⊆ s, t.card = k ∧ ∑ i ∈ t, a i = 0 := by
  classical
  simp only [zeroCount, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, Finset.Nonempty,
    Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

private theorem count_support_by_size {ι : Type*} {s : Finset ι} {p d : ℕ}
    [NeZero p] (a : ι → Fin d → ZMod p) (k : ℕ) :
    (∑ T ∈ (Finset.univ : Finset {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0}).filter
        (fun T => T.val.card = k), (-1 : ZMod p) ^ T.val.card) =
      if p ∣ k then (-1 : ZMod p)^k * (zeroCount s a k : ZMod p) else 0 := by
  classical
  let Fs := (Finset.univ : Finset {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0}).filter
    (fun T => T.val.card = k)
  change (∑ T ∈ Fs, (-1 : ZMod p)^T.val.card) = _
  have hval : ∀ T ∈ Fs, T.val.card = k := fun T hT => (Finset.mem_filter.mp hT).2
  by_cases hk : p ∣ k
  · rw [ite_eq_left hk]
    have hc : Fs.card = zeroCount s a k := by
      unfold zeroCount
      apply Finset.card_bij (fun T _ => T.val.map ⟨Subtype.val, Subtype.val_injective⟩)
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_map, hval T hT]
        refine ⟨⟨?_,rfl⟩,?_⟩
        · intro i hi
          obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
          exact j.property
        · rw [Finset.sum_map]
          exact T.property.2
      · intro T _ U _ h
        exact Subtype.ext (Finset.map_injective _ h)
      · intro T hT
        obtain ⟨hmem,hz⟩ := Finset.mem_filter.mp hT
        obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hmem
        have hr : ∃ U : Finset s, U.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
          refine ⟨s.attach.filter (fun i => i.val ∈ T), ?_⟩
          ext i
          constructor
          · intro hi
            obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
            exact (Finset.mem_filter.mp hj).2
          · intro hi
            exact Finset.mem_map.mpr ⟨⟨i,hsub hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hi⟩,rfl⟩
        obtain ⟨U,hU⟩ := hr
        have hUk : U.card = k := by rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,hU,hcard]
        have hUz : ∑ i ∈ U, a i.val = 0 := by
          have he := Finset.sum_map U (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ ι) a
          rw [hU] at he
          exact he.symm.trans hz
        let val : {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0} :=
          ⟨U, ⟨by rw [hUk]; exact (CharP.cast_eq_zero_iff (ZMod p) p k).mpr hk, hUz⟩⟩
        exact ⟨val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUk⟩,hU⟩
    rw [← hc, Finset.sum_congr rfl (g := fun _ => (-1 : ZMod p)^k)
        (fun T hT => by rw [hval T hT]), Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [ite_eq_right hk]
    have hFs : Fs = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun T hT =>
      hk ((CharP.cast_eq_zero_iff (ZMod p) p k).mp (hval T hT ▸ T.property.1))
    rw [hFs, Finset.sum_empty]

/-- Chevalley–Warning grouped by the cardinalities of the zero-sum subsets. -/
theorem signed_zero_counts {ι : Type*} {s : Finset ι} {p d : ℕ}
    (hp : p.Prime) (hsize : (d + 1) * (p - 1) < s.card) (a : ι → Fin d → ZMod p) :
    (∑ k ∈ Finset.range (s.card+1),
      if p ∣ k then (-1 : ZMod p) ^ k * (zeroCount s a k : ZMod p) else 0) = 0 := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  have hsv := signed_zero_sum_supports hp hsize a
  have hmap : ∀ T ∈ (Finset.univ : Finset {T : Finset s // (T.card : ZMod p) = 0 ∧ ∑ i ∈ T, a i.val = 0}),
      T.val.card ∈ Finset.range (s.card+1) := by
    intro T _
    have hT := Finset.card_le_univ T.val
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa only [Fintype.card_coe] using hT))
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun T => (-1 : ZMod p)^T.val.card)] at hsv
  refine Eq.trans ?_ hsv
  apply Finset.sum_congr rfl
  intro k _
  exact (count_support_by_size (s := s) a k).symm


theorem signed_zero_count_multiples {ι : Type*} {s : Finset ι} {p d : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hsize : (d + 1) * (p - 1) < s.card) (a : ι → Fin d → ZMod p) :
    (∑ j ∈ Finset.range (s.card / p + 1), (-1 : ZMod p) ^ j * (zeroCount s a (j*p) : ZMod p)) = 0 := by
  classical
  let multiply : ℕ ↪ ℕ := ⟨fun j => j*p, fun i j h => Nat.eq_of_mul_eq_mul_right hp.pos h⟩
  have hset : ((Finset.range (s.card / p + 1)).map multiply) =
      (Finset.range (s.card + 1)).filter (fun n => p ∣ n) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(Nat.le_div_iff_mul_le hp.pos).mp hj, ⟨j, Nat.mul_comm j p⟩⟩
    · rintro ⟨hk,j,rfl⟩
      exact ⟨j, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [Nat.mul_comm j p] using hk),
        Nat.mul_comm j p⟩
  have h := signed_zero_counts hp hsize a
  rw [← Finset.sum_filter, ← hset, Finset.sum_map] at h
  change (∑ j ∈ Finset.range (s.card / p + 1),
    (-1 : ZMod p) ^ (j*p) * (zeroCount s a (j*p) : ZMod p)) = 0 at h
  simpa only [Nat.mul_comm _ p, pow_mul, hodd.neg_one_pow] using h

theorem count_relation_near_three {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hlow : 3*p-2 ≤ s.card) (hhigh : s.card < 3*p)
    (a : ι → Fin 2 → ZMod p) :
    (1 : ZMod p) - (zeroCount s a p : ZMod p) + (zeroCount s a (2*p) : ZMod p) = 0 := by
  have hp2 := hp.two_le
  have h := signed_zero_count_multiples hp ho (show (2+1)*(p-1) < s.card by omega) a
  have hd : s.card / p = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hd] at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul,
    zeroCount_zero, Nat.cast_one, pow_zero, pow_one, neg_one_sq, zero_add, neg_mul, sub_eq_add_neg] using h

theorem count_relation_four {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3)
    (a : ι → Fin 2 → ZMod p) :
    (1 : ZMod p) - (zeroCount s a p : ZMod p) + (zeroCount s a (2*p) : ZMod p)
      - (zeroCount s a (3*p) : ZMod p) = 0 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases ho with ⟨k,hk⟩; omega
  have h := signed_zero_count_multiples hp ho (show (2+1)*(p-1) < s.card by omega) a
  have hd : s.card / p = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hd] at h
  have hneg : (-1 : ZMod p)^3 = -1 := (show Odd (3 : ℕ) by decide).neg_one_pow
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul,
    zeroCount_zero, Nat.cast_one, pow_zero, pow_one, neg_one_sq, hneg, zero_add, neg_mul, sub_eq_add_neg] using h


theorem zeroCount_map {ι κ G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (e : ι ↪ κ) (a : κ → G) (k : ℕ) :
    zeroCount (s.map e) a k = zeroCount s (fun i => a (e i)) k := by
  classical
  unfold zeroCount
  rw [Finset.powersetCard_map]
  have hmap : (((s.powersetCard k).map (Finset.mapEmbedding e).toEmbedding).filter fun T => ∑ i ∈ T, a i = 0) =
      (((s.powersetCard k).filter fun T => ∑ i ∈ T, a (e i) = 0).map (Finset.mapEmbedding e).toEmbedding) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨U,hU,rfl⟩,h⟩
      exact ⟨U,⟨hU,(Finset.sum_map U e a).symm.trans h⟩,rfl⟩
    · rintro ⟨U,⟨hU,h⟩,rfl⟩
      exact ⟨⟨U,hU,rfl⟩,(Finset.sum_map U e a).trans h⟩
  rw [hmap, Finset.card_map]

theorem zeroCount_insert_zero {ι G : Type*} [AddCommMonoid G] [DecidableEq G] [DecidableEq ι]
    {s : Finset ι} {x : ι} (hx : x ∉ s) (a : ι → G) (ha : a x = 0) (k : ℕ) :
    zeroCount (insert x s) a (k+1) = zeroCount s a (k+1) + zeroCount s a k := by
  classical
  unfold zeroCount
  let U := (s.powersetCard (k+1)).filter fun t => ∑ i ∈ t, a i = 0
  let V := (s.powersetCard k).filter fun t => ∑ i ∈ t, a i = 0
  have hfresh : ∀ t ∈ s.powersetCard k, x ∉ t :=
    fun t ht hxt => hx ((Finset.mem_powersetCard.mp ht).1 hxt)
  have he : ((insert x s).powersetCard (k+1)).filter (fun t => ∑ i ∈ t, a i = 0) =
      U ∪ V.image (insert x) := by
    rw [Finset.powersetCard_succ_insert hx, Finset.filter_union]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_image, V]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,h⟩
      exact ⟨v,⟨hv,by simpa only [Finset.sum_insert (hfresh v hv),ha,zero_add] using h⟩,rfl⟩
    · rintro ⟨v, ⟨hv,h⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,by simpa only [Finset.sum_insert (hfresh v hv),ha,zero_add] using h⟩
  have hdis : Disjoint U (V.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro t ht hvt
    have htx : x ∉ t := fun hxt => hx ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1 hxt)
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hvt
    exact htx (Finset.mem_insert_self _ _)
  rw [he, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn]
  intro t ht u hu h
  have hxt := hfresh t (Finset.mem_filter.mp ht).1
  have hxu := hfresh u (Finset.mem_filter.mp hu).1
  simpa only [Finset.erase_insert hxt, Finset.erase_insert hxu] using congrArg (fun v => v.erase x) h


private def optionPoint {ι G : Type*} [Zero G] (a : ι → G) : Option ι → G
  | none => 0
  | some i => a i

private theorem zeroCount_pad {ι G : Type*} [AddCommMonoid G] [DecidableEq G] [DecidableEq ι]
    (s : Finset ι) (a : ι → G) (k : ℕ) (hk : 0 < k) :
    zeroCount (insert none (s.map Function.Embedding.some)) (optionPoint a) k =
      zeroCount s a k + zeroCount s a (k-1) := by
  classical
  have hn : none ∉ s.map Function.Embedding.some := by simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [zeroCount_insert_zero hn _ rfl, zeroCount_map, zeroCount_map]
  rfl

theorem count_relation_at_three_sub_three {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 3*p-3)
    (a : ι → Fin 2 → ZMod p) :
    (1 : ZMod p) - (zeroCount s a (p-1) : ZMod p) - (zeroCount s a p : ZMod p) +
      (zeroCount s a (2*p-1) : ZMod p) + (zeroCount s a (2*p) : ZMod p) = 0 := by
  classical
  let S := insert none (s.map Function.Embedding.some)
  have hS : S.card = 3*p-2 := by
    rw [Finset.card_insert_of_notMem (by simp : none ∉ s.map Function.Embedding.some),
      Finset.card_map, hs]
    have := hp.two_le
    omega
  have hp2 := hp.two_le
  have h := count_relation_near_three hp ho (show 3*p-2 ≤ S.card by omega)
    (show S.card < 3*p by omega) (optionPoint a)
  dsimp only [S] at h
  rw [zeroCount_pad _ _ p hp.pos, zeroCount_pad _ _ (2*p) (Nat.mul_pos (by decide) hp.pos),
    Nat.cast_add, Nat.cast_add] at h
  linear_combination h

theorem count_relation_shifted_four {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3)
    (a : ι → Fin 2 → ZMod p) :
    (zeroCount s a (p-1) : ZMod p) - (zeroCount s a (2*p-1) : ZMod p) +
      (zeroCount s a (3*p-1) : ZMod p) = 0 := by
  classical
  let S := insert none (s.map Function.Embedding.some)
  have hS : S.card = 4*p-2 := by
    rw [Finset.card_insert_of_notMem (by simp : none ∉ s.map Function.Embedding.some),
      Finset.card_map, hs]
    have := hp.two_le
    omega
  have hn : 3 ≤ p := by have := hp.two_le; obtain ⟨k,hk⟩ := ho; omega
  have h := signed_zero_count_multiples hp ho (show (2+1)*(p-1) < S.card by omega) (optionPoint a)
  have hd : S.card / p = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hd] at h
  have hneg : (-1 : ZMod p)^3 = -1 := (show Odd (3 : ℕ) by decide).neg_one_pow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_mul, one_mul, zeroCount_zero,
    Nat.cast_one, pow_zero, pow_one, neg_one_sq, hneg, zero_add, neg_mul] at h
  dsimp only [S] at h
  rw [zeroCount_pad _ _ p hp.pos, zeroCount_pad _ _ (2*p) (by omega),
    zeroCount_pad _ _ (3*p) (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_add] at h
  have h0 := count_relation_four hp ho hs a
  linear_combination h0 - h


theorem sum_zero_counts_over_subsets {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Finset ι) (a : ι → G) {k m : ℕ} (hkm : k ≤ m) :
    (∑ u ∈ s.powersetCard m, zeroCount u a k) =
      zeroCount s a k * (s.card-k).choose (m-k) := by
  classical
  let Z := (s.powersetCard k).filter fun t => ∑ i ∈ t, a i = 0
  have hcard (u : Finset ι) (hu : u ⊆ s) : zeroCount u a k = (Z.filter (· ⊆ u)).card := by
    unfold zeroCount
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Z]
    exact ⟨fun ⟨⟨htu,htk⟩,hzero⟩ => ⟨⟨⟨htu.trans hu,htk⟩,hzero⟩,htu⟩,
      fun ⟨⟨⟨_,htk⟩,hzero⟩,htu⟩ => ⟨⟨htu,htk⟩,hzero⟩⟩
  calc
    _ = ∑ u ∈ s.powersetCard m, ∑ t ∈ Z, if t ⊆ u then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hcard u (Finset.mem_powersetCard.mp hu).1, Finset.sum_boole]
      rfl
    _ = ∑ t ∈ Z, ∑ u ∈ s.powersetCard m, if t ⊆ u then 1 else 0 := Finset.sum_comm
    _ = _ := by
      change _ = Z.card * _
      apply Finset.sum_const_nat
      intro t ht
      obtain ⟨hts,htk⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
      rw [Finset.sum_boole, Finset.card_filter_powersetCard_subset t s m hts (by omega), htk]
      rfl


private theorem choose_two_digits {p r t : ℕ} (hp : p.Prime) (hr : r < p) (ht : t < p) (a b : ℕ) :
    ((p*a+r).choose (p*b+t) : ZMod p) = (r.choose t : ZMod p) * (a.choose b : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*a+r) (k:=p*b+t))
  simpa only [Nat.mul_add_mod, Nat.mul_add_div hp.pos, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht,
    Nat.div_eq_of_lt hr, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.cast_mul] using h

theorem averaged_count_relation {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3) (a : ι → Fin 2 → ZMod p) :
    (3 : ZMod p) - 2 * (zeroCount s a (p-1) : ZMod p) - 2 * (zeroCount s a p : ZMod p) +
      (zeroCount s a (2*p-1) : ZMod p) + (zeroCount s a (2*p) : ZMod p) = 0 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases ho with ⟨c,hc⟩; omega
  let m := 3*p-3
  have hsum : (∑ u ∈ s.powersetCard m,
      ((1 : ZMod p) - (zeroCount u a (p-1) : ZMod p) - (zeroCount u a p : ZMod p) +
      (zeroCount u a (2*p-1) : ZMod p) + (zeroCount u a (2*p) : ZMod p))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    exact count_relation_at_three_sub_three hp ho (Finset.mem_powersetCard.mp hu).2 a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Finset.card_powersetCard] at hsum
  simp only [← Nat.cast_sum] at hsum
  rw [sum_zero_counts_over_subsets s a (k := p-1) (by dsimp [m]; omega),
    sum_zero_counts_over_subsets s a (k := p) (by dsimp [m]; omega),
    sum_zero_counts_over_subsets s a (k := 2*p-1) (by dsimp [m]; omega),
    sum_zero_counts_over_subsets s a (k := 2*p) (by dsimp [m]; omega)] at hsum
  have hr2 : p - 2 < p := by omega
  have hr3 : p - 3 < p := by omega
  have ha0 : (s.card.choose m : ZMod p) = 3 := by
    have h := choose_two_digits hp hr3 hr3 3 2
    have h1 : p*3+(p-3) = s.card := by omega
    have h2 : p*2+(p-3) = m := by dsimp [m]; omega
    rw [h1,h2,Nat.choose_self,Nat.cast_one,one_mul] at h
    simpa only [show (3 : ℕ).choose 2 = 3 by decide, Nat.cast_ofNat] using h
  have ha1 : ((s.card-(p-1)).choose (m-(p-1)) : ZMod p) = 2 := by
    have h := choose_two_digits hp hr2 hr2 2 1
    have h1 : p*2+(p-2) = s.card-(p-1) := by omega
    have h2 : p+(p-2) = m-(p-1) := by dsimp [m]; omega
    rw [h1,mul_one,h2,Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_one_right,Nat.cast_ofNat] at h
    exact h
  have ha2 : ((s.card-p).choose (m-p) : ZMod p) = 2 := by
    have h := choose_two_digits hp hr3 hr3 2 1
    have h1 : p*2+(p-3) = s.card-p := by omega
    have h2 : p+(p-3) = m-p := by dsimp [m]; omega
    rw [h1,mul_one,h2,Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_one_right,Nat.cast_ofNat] at h
    exact h
  have ha3 : ((s.card-(2*p-1)).choose (m-(2*p-1)) : ZMod p) = 1 := by
    have h := choose_two_digits hp hr2 hr2 1 0
    have h1 : p+(p-2) = s.card-(2*p-1) := by omega
    have h2 : p-2 = m-(2*p-1) := by dsimp [m]; omega
    rw [mul_one,mul_zero,zero_add,h1,h2,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,mul_one] at h
    exact h
  have ha4 : ((s.card-2*p).choose (m-2*p) : ZMod p) = 1 := by
    have h := choose_two_digits hp hr3 hr3 1 0
    have h1 : p+(p-3) = s.card-2*p := by omega
    have h2 : p-3 = m-2*p := by dsimp [m]; omega
    rw [mul_one,mul_zero,zero_add,h1,h2,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,mul_one] at h
    exact h
  simp only [Nat.cast_mul,ha0,ha1,ha2,ha3,ha4,mul_one] at hsum
  linear_combination hsum


private theorem count_partitions {ι G : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
    (s : Finset ι) (a : ι → G) (k l : ℕ) :
    (∑ A ∈ (s.powersetCard k).filter (fun t => ∑ i ∈ t, a i = 0),
      zeroCount (s \ A) a l) =
    ∑ D ∈ (s.powersetCard (k+l)).filter (fun t => ∑ i ∈ t, a i = 0),
      zeroCount D a l := by
  classical
  let Z := fun (U : Finset ι) (m : ℕ) => (U.powersetCard m).filter (fun t => ∑ i ∈ t, a i = 0)
  have hZ {U t : Finset ι} {m : ℕ} : t ∈ Z U m ↔ t ⊆ U ∧ t.card = m ∧ ∑ i ∈ t, a i = 0 := by
    simp only [Z, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]
  change (∑ A ∈ Z s k, (Z (s \ A) l).card) = ∑ D ∈ Z s (k+l), (Z D l).card
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  apply Finset.card_bij (fun item _ => ⟨item.1 ∪ item.2, item.2⟩)
  · intro item hi
    obtain ⟨hA,hC⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hAs,hAk,hA0⟩ := hZ.mp hA
    obtain ⟨hCs,hCl,hC0⟩ := hZ.mp hC
    have hd : Disjoint item.1 item.2 :=
      Finset.disjoint_left.mpr fun _ ha hc => (Finset.mem_sdiff.mp (hCs hc)).2 ha
    refine Finset.mem_sigma.mpr ⟨hZ.mpr ⟨Finset.union_subset hAs (hCs.trans Finset.sdiff_subset), ?_, ?_⟩,
      hZ.mpr ⟨Finset.subset_union_right,hCl,hC0⟩⟩
    · rw [Finset.card_union_of_disjoint hd,hAk,hCl]
    · rw [Finset.sum_union hd,hA0,hC0,add_zero]
  · intro i hi j hj h
    have hProjection := congrArg (fun t : Σ _ : Finset ι, Finset ι => t.2) h
    have hC : i.2 = j.2 := hProjection
    have hD : i.1 ∪ i.2 = j.1 ∪ j.2 := congrArg Sigma.fst h
    have hiC := (hZ.mp (Finset.mem_sigma.mp hi).2).1
    have hjC := (hZ.mp (Finset.mem_sigma.mp hj).2).1
    have hiDis : Disjoint i.1 i.2 :=
      Finset.disjoint_left.mpr fun _ ha hc => (Finset.mem_sdiff.mp (hiC hc)).2 ha
    have hjDis : Disjoint j.1 j.2 :=
      Finset.disjoint_left.mpr fun _ ha hc => (Finset.mem_sdiff.mp (hjC hc)).2 ha
    have hA : i.1 = j.1 := calc
      _ = (i.1 ∪ i.2) \ i.2 := (Finset.union_sdiff_cancel_right hiDis).symm
      _ = (j.1 ∪ j.2) \ j.2 := by rw [hD,hC]
      _ = _ := Finset.union_sdiff_cancel_right hjDis
    exact Sigma.ext hA (heq_of_eq hC)
  · intro item hi
    obtain ⟨hD,hC⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hDs,hDm,hD0⟩ := hZ.mp hD
    obtain ⟨hCd,hCl,hC0⟩ := hZ.mp hC
    refine ⟨⟨item.1 \ item.2,item.2⟩, Finset.mem_sigma.mpr ⟨hZ.mpr ⟨Finset.sdiff_subset.trans hDs,?_,?_⟩,
      hZ.mpr ⟨?_,hCl,hC0⟩⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hCd,hDm,hCl]
      omega
    · simpa only [hD0,hC0,add_zero] using Finset.sum_sdiff (f := a) hCd
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hDs (hCd hx),fun hn => (Finset.mem_sdiff.mp hn).2 hx⟩
    · exact Sigma.ext (Finset.sdiff_union_of_subset hCd) (heq_of_eq rfl)

theorem equal_counts_of_no_p {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3) (a : ι → Fin 2 → ZMod p)
    (hnos : ¬ ∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, a i = 0) :
    (zeroCount s a (p-1) : ZMod p) = (zeroCount s a (3*p-1) : ZMod p) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨m,hm⟩ := ho; omega
  have hsmall (U : Finset ι) (hU : U ⊆ s) (hlo : 3*p-2 ≤ U.card) (hhi : U.card < 3*p) :
      (zeroCount U a (2*p) : ZMod p) = -1 := by
    have h := count_relation_near_three hp ho hlo hhi a
    have hz : zeroCount U a p = 0 := (zeroCount_eq_zero_iff ..).mpr fun ⟨T,hT,ht,hz⟩ =>
      hnos ⟨T,hT.trans hU,ht,hz⟩
    rw [hz,Nat.cast_zero,sub_zero] at h
    linear_combination h
  have hcast := congrArg (fun n : ℕ => (n : ZMod p)) (count_partitions s a (p-1) (2*p))
  have harith : p-1+2*p = 3*p-1 := by omega
  rw [harith,Nat.cast_sum,Nat.cast_sum] at hcast
  have hleft : (∑ A ∈ (s.powersetCard (p-1)).filter (fun t => ∑ i ∈ t, a i = 0),
      (zeroCount (s \ A) a (2*p) : ZMod p)) = -(zeroCount s a (p-1) : ZMod p) := by
    trans ∑ _A ∈ (s.powersetCard (p-1)).filter (fun t => ∑ i ∈ t, a i = 0), (-1 : ZMod p)
    · apply Finset.sum_congr rfl
      intro A hA
      obtain ⟨hAs,hAc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
      apply hsmall _ Finset.sdiff_subset
      · rw [Finset.card_sdiff_of_subset hAs,hs,hAc]; omega
      · rw [Finset.card_sdiff_of_subset hAs,hs,hAc]; omega
    · rw [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
      rfl
  have hright : (∑ D ∈ (s.powersetCard (3*p-1)).filter (fun t => ∑ i ∈ t, a i = 0),
      (zeroCount D a (2*p) : ZMod p)) = -(zeroCount s a (3*p-1) : ZMod p) := by
    trans ∑ _D ∈ (s.powersetCard (3*p-1)).filter (fun t => ∑ i ∈ t, a i = 0), (-1 : ZMod p)
    · apply Finset.sum_congr rfl
      intro D hD
      obtain ⟨hDs,hDc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1
      exact hsmall _ hDs (by omega) (by omega)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
      rfl
  exact neg_injective (hleft.symm.trans (hcast.trans hright))

theorem zero_sum_card_dvd {ι : Type*} {s : Finset ι} {p d : ℕ}
    (hp : p.Prime) (short : (d + 1) * (p - 1) < s.card)
    (a : ι → Fin d → ZMod p) :
    ∃ t ⊆ s, t.Nonempty ∧ p ∣ t.card ∧ ∑ i ∈ t, a i = 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let weight : Option (Fin d) → ι → ZMod p
    | none => fun _ => 1
    | some j => fun i => a i j
  let family := fun j => moment s (weight j)
  let Solutions := {x : s → ZMod p // ∀ j, eval x (family j) = 0}
  let zero : Solutions := ⟨0, fun j => by
    simp [family, moment, map_sum, hp.one_lt, tsub_eq_zero_iff_le]⟩
  have hd : (∑ j, (family j).totalDegree) < Fintype.card s := by
    calc
      _ ≤ ∑ _j : Option (Fin d), (p - 1) :=
        Finset.sum_le_sum fun j _ => degree_moment _ _
      _ = (d + 1) * (p - 1) := by simp
      _ < _ := by simpa using short
  have hc : p ∣ Fintype.card Solutions :=
    char_dvd_card_solutions_of_fintype_sum_lt p hd
  have hpos : 0 < Fintype.card Solutions :=
    Fintype.card_pos_iff.mpr ⟨zero⟩
  obtain ⟨x,hx⟩ := Fintype.exists_ne_of_one_lt_card (hp.one_lt.trans_le (Nat.le_of_dvd hpos hc)) zero
  let T : Finset s := univ.filter (fun j => x.val j ≠ 0)
  let t := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have ht : t ⊆ s := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hT : T.Nonempty := by
    have hf : x.val ≠ 0 := by
      intro he
      exact hx (Subtype.ext he)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  refine ⟨t, ht, hT.map, ?_, ?_⟩
  · have hz := x.property none
    change eval x.val (moment s (fun _ => 1)) = 0 at hz
    rw [Finset.card_map, ← CharP.cast_eq_zero_iff (ZMod p), ← Finset.sum_boole]
    simpa only [moment, map_sum, map_smul, one_smul, map_pow, ZMod.pow_card_sub_one, eval_X] using hz
  · ext j
    have hz := x.property (some j)
    change eval x.val (moment s (fun i => a i j)) = 0 at hz
    change (∑ i ∈ t, a i) j = 0
    rw [Finset.sum_apply, Finset.sum_map]
    simpa [T, moment, ZMod.pow_card_sub_one, Finset.sum_filter] using hz

theorem two_dimensional_subset_of_zero_sum_3p {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (hs : s.card = 3 * p) (a : ι → Fin 2 → ZMod p)
    (hzero : ∑ i ∈ s, a i = 0) :
    ∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have hsnon : s.Nonempty := Finset.card_pos.mp (by have := hp.pos; omega)
  obtain ⟨j,hj⟩ := hsnon
  have hsize : (s.erase j).card = 3 * p - 1 := by rw [Finset.card_erase_of_mem hj, hs]
  have hshort : (2 + 1) * (p - 1) < (s.erase j).card := by
    have := hp.pos
    omega
  obtain ⟨t,ht,htnon,⟨k,hk⟩,hzero'⟩ := zero_sum_card_dvd hp hshort a
  have hts : t ⊆ s := ht.trans (Finset.erase_subset _ _)
  have hlt : t.card < 3 * p := (Finset.card_le_card ht).trans_lt (by have := hp.pos; omega)
  have hkp : 0 < k := by
    by_contra! h
    have := Finset.card_pos.mpr htnon
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at hk
    omega
  have hk3 : k < 3 := by
    by_contra! hn
    have := Nat.mul_le_mul_left p hn
    rw [Nat.mul_comm p 3] at this
    omega
  by_cases h1 : k = 1
  · exact ⟨t, hts, by simpa [h1] using hk, hzero'⟩
  · have h2 : k = 2 := by omega
    refine ⟨s \ t, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hts, hs, hk, h2]
      omega
    · simpa only [hzero',add_zero,hzero] using Finset.sum_sdiff (f := a) hts

universe u

/-- Linear EGZ estimate for integer vectors, tested by divisibility in each coordinate. -/
def VectorEGZ (d coefficient n : ℕ) : Prop :=
  ∀ {ι : Type u} (s : Finset ι) (a : ι → Fin d → ℤ),
    coefficient * (n - 1) + 1 ≤ s.card →
    ∃ t ⊆ s, t.card = n ∧ ∀ j, (n : ℤ) ∣ ∑ i ∈ t, a i j

/-- The same coefficient works at a product of two positive moduli. -/
theorem vectorEGZ_mul {d coefficient m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmEGZ : VectorEGZ.{u} d coefficient m) (hnEGZ : VectorEGZ.{u} d coefficient n) :
    VectorEGZ.{u} d coefficient (m * n) := by
  classical
  intro ι s a hs
  have hsplit : m * n - 1 = (m - 1) * n + (n - 1) := by
    have h : (m - 1) * n + (n - 1) + 1 = m * n := calc
      _ = (m - 1) * n + n := by omega
      _ = ((m - 1) + 1) * n := by rw [Nat.add_mul, one_mul]
      _ = m * n := by rw [Nat.sub_add_cancel hm]
    omega
  rw [hsplit, Nat.mul_add, ← Nat.mul_assoc] at hs
  suffices ∀ k ≤ coefficient * (m - 1) + 1, ∃ A : Finset (Finset ι), A.card = k ∧
      (A : Set (Finset ι)).Pairwise _root_.Disjoint ∧
        ∀ t ∈ A, t ⊆ s ∧ t.card = n ∧ ∀ j, (n : ℤ) ∣ ∑ i ∈ t, a i j by
    obtain ⟨A,hA,hdis,hsub⟩ := this _ le_rfl
    let a' (t : Finset ι) (j : Fin d) : ℤ := (∑ i ∈ t, a i j) / n
    obtain ⟨B,hBA,hB,hzero⟩ := hmEGZ A a' hA.ge
    refine ⟨B.biUnion id, Finset.biUnion_subset.mpr (fun t ht => (hsub t (hBA ht)).1), ?_, ?_⟩
    · change (B.biUnion fun t => t).card = m * n
      rw [Finset.card_biUnion (hdis.mono hBA),
        Finset.sum_const_nat (fun t ht => (hsub t (hBA ht)).2.1), hB]
    · intro j
      change (↑(m * n) : ℤ) ∣ ∑ i ∈ (B.biUnion fun t => t), a i j
      rw [Finset.sum_biUnion (hdis.mono hBA), Int.natCast_mul, mul_comm,
        ← Int.dvd_div_iff_mul_dvd, Int.sum_div]
      · exact hzero j
      · exact fun t ht => (hsub t (hBA ht)).2.2 j
      · exact dvd_sum fun t ht => (hsub t (hBA ht)).2.2 j
  intro k hk
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨A,hA,hdis,hsub⟩ := ih (Nat.le_of_succ_le hk)
    have hused : (A.biUnion id).card ≤ k * n :=
      Finset.card_biUnion_le.trans_eq (by
        change (∑ t ∈ A, t.card) = k * n
        rw [Finset.sum_const_nat (fun t ht => (hsub t ht).2.1), hA])
    have hkN : k * n ≤ (coefficient * (m - 1)) * n :=
      Nat.mul_le_mul_right n (by omega)
    have hremain : coefficient * (n - 1) + 1 ≤ (s \ A.biUnion id).card :=
      (show coefficient * (n - 1) + 1 ≤ s.card - (A.biUnion id).card by omega).trans
        (Finset.le_card_sdiff ..)
    obtain ⟨t,ht,htn,htzero⟩ := hnEGZ (s \ A.biUnion id) a hremain
    have htA : t ∉ A := by
      intro htA
      have hempty := Finset.sdiff_disjoint.mono ht (Finset.subset_biUnion_of_mem id htA)
      have : t.card = 0 := Finset.card_eq_zero.mpr (disjoint_self.mp hempty)
      omega
    refine ⟨A.cons t htA, by rw [Finset.card_cons,hA], ?_, ?_⟩
    · simp only [Finset.cons_eq_insert, Finset.coe_insert, Set.pairwise_insert_of_symm, Finset.mem_coe, ne_eq]
      exact ⟨hdis, fun b hb _ => Finset.sdiff_disjoint.mono ht (Finset.subset_biUnion_of_mem id hb)⟩
    · simp only [Finset.cons_eq_insert, Finset.mem_insert, forall_eq_or_imp, and_assoc]
      exact ⟨ht.trans Finset.sdiff_subset, htn, htzero, hsub⟩

theorem vectorEGZ_of_prime {d coefficient : ℕ}
    (prime_case : ∀ p, p.Prime → VectorEGZ.{u} d coefficient p) :
    ∀ n, 1 ≤ n → VectorEGZ.{u} d coefficient n := by
  intro n
  induction n using Nat.prime_composite_induction with
  | zero => omega
  | one =>
    intro _ ι s a hs
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by simpa using hs)
    exact ⟨{i}, Finset.singleton_subset_iff.mpr hi, Finset.card_singleton _, fun j => by simp⟩
  | prime p hp => exact fun _ => prime_case p hp
  | composite m hm ihm n hn ihn =>
    exact fun _ => vectorEGZ_mul (by omega) (by omega) (ihm (by omega)) (ihn (by omega))


theorem vectorEGZ_of_zmod {d coefficient n : ℕ}
    (h : ∀ {ι : Type u} (s : Finset ι) (a : ι → Fin d → ZMod n),
      coefficient * (n - 1) + 1 ≤ s.card →
      ∃ t ⊆ s, t.card = n ∧ ∑ i ∈ t, a i = 0) :
    VectorEGZ.{u} d coefficient n := by
  intro ι s a hs
  obtain ⟨t,ht,hcard,hzero⟩ := h s (fun i j => (a i j : ZMod n)) hs
  refine ⟨t, ht, hcard, fun j => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hj := congrFun hzero j
  simpa only [Finset.sum_apply, Int.cast_sum, Pi.zero_apply] using hj

theorem vectorEGZ_to_zmod {d coefficient n : ℕ}
    (h : VectorEGZ.{u} d coefficient n) {ι : Type u}
    (s : Finset ι) (a : ι → Fin d → ZMod n) (hs : coefficient * (n - 1) + 1 ≤ s.card) :
    ∃ t ⊆ s, t.card = n ∧ ∑ i ∈ t, a i = 0 := by
  obtain ⟨t,ht,hcard,hzero⟩ := h s (fun i j => (a i j).cast) hs
  refine ⟨t, ht, hcard, ?_⟩
  ext j
  have hj := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i ∈ t, (a i j).cast) n).mpr (hzero j)
  simpa only [Finset.sum_apply, Int.cast_sum, ZMod.intCast_cast, ZMod.cast_id, Pi.zero_apply] using hj


/-- Reiher's odd-prime argument, using counts of indexed zero-sum subsets.
    Reference: https://arxiv.org/abs/1603.06161 -/
theorem kemnitz_odd_prime {ι : Type*} {s : Finset ι} {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (hs : s.card = 4*p-3) (a : ι → Fin 2 → ZMod p) :
    ∃ t ⊆ s, t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  by_contra hn
  have h0 := count_relation_four hp ho hs a
  have h1 := count_relation_shifted_four hp ho hs a
  have h2 := averaged_count_relation hp ho hs a
  have he := equal_counts_of_no_p hp ho hs a hn
  have hlast : (2 : ZMod p) - (zeroCount s a p : ZMod p) + (zeroCount s a (3*p) : ZMod p) = 0 := by
    linear_combination h2 + h1 - h0 + he
  have hNp : zeroCount s a p = 0 := (zeroCount_eq_zero_iff ..).mpr hn
  have hN3p : zeroCount s a (3*p) = 0 := (zeroCount_eq_zero_iff ..).mpr fun ⟨t,ht,hc,hz⟩ => by
    obtain ⟨u,hu,hcard,hu0⟩ := two_dimensional_subset_of_zero_sum_3p hp hc a hz
    exact hn ⟨u,hu.trans ht,hcard,hu0⟩
  rw [hNp,hN3p,Nat.cast_zero,sub_zero,add_zero] at hlast
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨m,hm⟩ := ho; omega
  have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hlast
  have := Nat.le_of_dvd (show 0 < 2 by decide) hdiv
  omega

private theorem kemnitz_two {ι : Type*} {s : Finset ι}
    (hs : 5 ≤ s.card) (a : ι → Fin 2 → ZMod 2) :
    ∃ t ⊆ s, t.card = 2 ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have hi : ¬ Function.Injective (fun i : s => a i.val) := by
    intro he
    have h := Fintype.card_le_of_injective (fun i : s => a i.val) he
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
    omega
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hi
  have huv : u.val ≠ v.val := fun h => hne (Subtype.ext h)
  have hu : u.val ∉ ({v.val} : Finset ι) := by simpa only [Finset.mem_singleton] using huv
  refine ⟨{u.val,v.val}, Finset.insert_subset_iff.mpr ⟨u.property,Finset.singleton_subset_iff.mpr v.property⟩,
    by rw [Finset.card_insert_of_notMem hu, Finset.card_singleton], ?_⟩
  rw [Finset.sum_insert hu, Finset.sum_singleton, he]
  ext j
  change a v.val j + a v.val j = 0
  have hzero : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul,hzero,zero_mul]

theorem kemnitz_vector_prime (p : ℕ) (hp : p.Prime) : VectorEGZ.{u} 2 4 p := by
  apply vectorEGZ_of_zmod
  intro ι s a hs
  rcases hp.eq_two_or_odd with (rfl | ho)
  · exact kemnitz_two hs a
  · have hle : 4*p-3 ≤ s.card := by have := hp.two_le; omega
    obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq hle
    obtain ⟨t,ht,htc,hz⟩ := kemnitz_odd_prime hp (Nat.odd_iff.mpr ho) hc a
    exact ⟨t,ht.trans hU,htc,hz⟩

theorem kemnitz {n : ℕ} (hn : 1 ≤ n) {ι : Type*} {s : Finset ι}
    (hs : 4*(n-1)+1 ≤ s.card) (a : ι → Fin 2 → ZMod n) :
    ∃ t ⊆ s, t.card = n ∧ ∑ i ∈ t, a i = 0 :=
  vectorEGZ_to_zmod (vectorEGZ_of_prime kemnitz_vector_prime n hn) s a hs


theorem kemnitz_pair {n m : ℕ} (hn : 1 ≤ n) (hm : 4*(n-1)+1 ≤ m)
    (a : Fin m → ZMod n × ZMod n) :
    ∃ t : Finset (Fin m), t.card = n ∧ ∑ i ∈ t, a i = 0 := by
  let v (i : Fin m) (j : Fin 2) := if j = 0 then (a i).1 else (a i).2
  obtain ⟨t,_,ht,hv⟩ := kemnitz (s := Finset.univ) hn (by simpa only [Finset.card_univ,Fintype.card_fin] using hm) v
  refine ⟨t,ht,?_⟩
  apply Prod.ext
  · change AddMonoidHom.fst (ZMod n) (ZMod n) (∑ i ∈ t, a i) = 0
    rw [map_sum]
    simpa [v, Finset.sum_apply] using congrFun hv (0 : Fin 2)
  · change AddMonoidHom.snd (ZMod n) (ZMod n) (∑ i ∈ t, a i) = 0
    rw [map_sum]
    simpa [v, Finset.sum_apply] using congrFun hv (1 : Fin 2)

end CrowdSharpEGZ

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23Egz2dReiher4nMinus3Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23Egz2dReiher4nMinus3Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eg/b23-egz-2d-reiher-4n-minus-3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Reiher's (2007) theorem proving Kemnitz's conjecture `s(ℤ_n²) = 4n - 3`.
    For every `n ≥ 1`, every sequence of `⌈C * n⌉ - 3` (at `C = 4`, `4n - 3`) elements in `(ZMod n)²`
    contains an `n`-element subsequence summing to `(0, 0)`. -/
def B23Egz2dReiher4nMinus3Bound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ n : ℕ, 1 ≤ n →
    let m : ℕ := Nat.ceil (C * (n : ℝ)) - 3
    ∀ s : Fin m → (ZMod n × ZMod n),
      ∃ I : Finset (Fin m), I.card = n ∧ (∑ i ∈ I, s i) = 0

theorem target_bound : B23Egz2dReiher4nMinus3Bound (4.0) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn m s
  have h4 : (4.0 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have hlen : 4*(n-1)+1 ≤ Nat.ceil (4.0 * (n : ℝ)) - 3 := by
    rw [h4, ← Nat.cast_mul, Nat.ceil_natCast]
    omega
  exact CrowdSharpEGZ.kemnitz_pair hn hlen s

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
