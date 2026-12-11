import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Borel's 1909 Normal Number Theorem.
    The Lebesgue measure of real numbers `x ∈ [0, 1]` that are simply normal in every integer base `b ≥ 2`
    is at least `c` (exact sharp value `c = 1`). -/
def B24NormalBorelMeasure1Bound (c : ℝ) : Prop :=
  let isSimplyNormal (b : ℕ) (x : ℝ) : Prop :=
    ∀ d : ℕ, d < b →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter (fun k => Nat.floor (x * (b : ℝ) ^ (k + 1)) % b = d)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds ((b : ℝ)⁻¹))
  ENNReal.ofReal c ≤
    MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ b : ℕ, 2 ≤ b → isSimplyNormal b x}

end SharpBounds

namespace SharpBounds

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private noncomputable def μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

private theorem μ_probability : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  simp [μ, Real.volume_Ico]

private noncomputable def digit (b k : ℕ) (x : ℝ) : ℕ := Nat.floor (x*(b:ℝ)^(k+1)) % b
private def event (b d k : ℕ) : Set ℝ := {x | digit b k x = d}

private theorem event_measurable (b d k : ℕ) : MeasurableSet (event b d k) := by
  show MeasurableSet ((fun x => digit b k x) ⁻¹' {d})
  unfold digit
  exact ((measurable_of_countable (fun n : ℕ => n%b)).comp (measurable_id.mul_const _).nat_floor)
    (measurableSet_singleton _)

private theorem grid_measure (q : ℕ) (hq : 0 < q) (P : ℕ → Prop) [DecidablePred P] :
    μ {x | P (Nat.floor (x*(q:ℝ)))} =
      ENNReal.ofReal ((((Finset.range q).filter P).card : ℝ) / q) := by
  classical
  let s := (Finset.range q).filter P
  let cell (r : ℕ) := Ico ((r:ℝ)/q) (((r:ℝ)+1)/q)
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hm r : MeasurableSet (cell r) := measurableSet_Ico
  have hsub (r : ℕ) (hr : r < q) : cell r ⊆ Ico (0 : ℝ) 1 := by
    intro x hx
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hqr.le).trans hx.1, hx.2.trans_le ?_⟩
    apply (div_le_iff₀ hqr).mpr
    have hi : r+1 ≤ q := by omega
    exact_mod_cast (show r+1 ≤ 1*q by simpa using hi)
  have hf (x : ℝ) (hx : 0 ≤ x) (r : ℕ) : Nat.floor (x*(q:ℝ)) = r ↔ x ∈ cell r := by
    rw [Nat.floor_eq_iff (mul_nonneg hx hqr.le)]
    exact ⟨fun h => ⟨(div_le_iff₀ hqr).mpr h.1, (lt_div_iff₀ hqr).mpr h.2⟩,
      fun h => ⟨(div_le_iff₀ hqr).mp h.1, (lt_div_iff₀ hqr).mp h.2⟩⟩
  have hset : {x | P (Nat.floor (x*(q:ℝ)))} ∩ Ico (0 : ℝ) 1 = ⋃ r ∈ s, cell r := by
    ext x
    constructor
    · rintro ⟨hp, hx⟩
      have ht : Nat.floor (x*(q:ℝ)) < q := by
        apply (Nat.floor_lt (mul_nonneg hx.1 hqr.le)).mpr
        simpa only [one_mul] using mul_lt_mul_of_pos_right hx.2 hqr
      exact mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hp⟩,
        (hf x hx.1 _).mp rfl⟩
    · intro hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx
      obtain ⟨hrr, hrP⟩ := Finset.mem_filter.mp hr
      have hxu := hsub r (Finset.mem_range.mp hrr) hxr
      refine ⟨?_, hxu⟩
      change P (Nat.floor (x*(q:ℝ)))
      rwa [(hf x hxu.1 r).mpr hxr]
  have hdis : (s : Set ℕ).PairwiseDisjoint cell := by
    intro r hr t ht hrt
    change Disjoint (cell r) (cell t)
    rw [Set.disjoint_left]
    intro x hxr hxt
    have hx := hsub r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hxr
    exact hrt (((hf x hx.1 r).mpr hxr).symm.trans ((hf x hx.1 t).mpr hxt))
  have hmeas : MeasurableSet {x : ℝ | P (Nat.floor (x*(q:ℝ)))} := by
    have h := ((measurable_of_countable (fun r : ℕ => decide (P r))).comp
      (measurable_id.mul_const (q:ℝ)).nat_floor) (measurableSet_singleton true)
    convert h using 1
    ext x
    simp
  unfold μ
  rw [Measure.restrict_apply hmeas, hset, measure_biUnion_finset hdis (fun r _ => hm r)]
  have hcell (r : ℕ) : volume (cell r) = ENNReal.ofReal (1/(q:ℝ)) := by
    rw [show cell r = Ico ((r:ℝ)/q) (((r:ℝ)+1)/q) by rfl, Real.volume_Ico]
    congr 1
    ring
  simp_rw [hcell]
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

private theorem last_digit_count (b d q : ℕ) (hd : d < b) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (q*b)).filter (fun n => n%b = d ∧ P (n/b))).card =
      ((Finset.range q).filter P).card := by
  have hb : 0 < b := by omega
  let f (r : ℕ) := r*b+d
  have hq' (r : ℕ) : f r / b = r := by
    dsimp [f]
    rw [Nat.mul_comm r b, Nat.mul_add_div hb, Nat.div_eq_of_lt hd, add_zero]
  have hr' (r : ℕ) : f r % b = d := by
    dsimp [f]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hd]
  have hset :
      (Finset.range (q*b)).filter (fun n => n%b = d ∧ P (n/b)) =
        ((Finset.range q).filter P).image f := by
    ext n
    constructor
    · intro hn
      obtain ⟨hbound, hmod, hP⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_image.mpr ⟨n/b, Finset.mem_filter.mpr ⟨?_, hP⟩, ?_⟩
      · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr (Finset.mem_range.mp hbound))
      · unfold f
        rw [← hmod]
        simpa [Nat.mul_comm] using Nat.div_add_mod n b
    · intro hn
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hbound, hP⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mp
        (by simpa only [hq' r] using Finset.mem_range.mp hbound)), hr' r, by simpa only [hq' r] using hP⟩
  rw [hset]
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  simpa only [hq' x, hq' y] using congrArg (fun r => r/b) h

private theorem quotient_count (b q : ℕ) (hb : 0 < b) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (q*b)).filter (fun n => P (n/b))).card =
      ((Finset.range q).filter P).card * b := by
  let f (xy : ℕ × ℕ) := xy.1*b+xy.2
  have hq' (x y : ℕ) (hy : y < b) : f (x,y) / b = x := by
    dsimp [f]
    rw [Nat.mul_comm x b, Nat.mul_add_div hb, Nat.div_eq_of_lt hy, add_zero]
  have hr' (x y : ℕ) (hy : y < b) : f (x,y) % b = y := by
    dsimp [f]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hy]
  let S := (Finset.range q).filter P ×ˢ Finset.range b
  have hset : (Finset.range (q*b)).filter (fun n => P (n/b)) = S.image f := by
    ext n
    constructor
    · intro hn
      obtain ⟨hbound, hP⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_image.mpr ⟨(n/b,n%b), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr
          (Finset.mem_range.mp hbound)), hP⟩, Finset.mem_range.mpr (Nat.mod_lt n hb)⟩,
        by simpa [f, Nat.mul_comm] using Nat.div_add_mod n b⟩
    · intro hn
      obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨hxq,hP⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_range] at hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mp
        (by simpa only [hq' x y hy] using Finset.mem_range.mp hxq)),
        by simpa only [hq' x y hy] using hP⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨x,y⟩ hx ⟨z,w⟩ hy h
  have hyb := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have hwb := Finset.mem_range.mp (Finset.mem_product.mp hy).2
  have h₁ : x = z := by simpa only [hq' x y hyb, hq' z w hwb] using congrArg (fun n => n/b) h
  have h₂ : y = w := by simpa only [hr' x y hyb, hr' z w hwb] using congrArg (fun n => n%b) h
  exact Prod.ext h₁ h₂

private theorem marginal {b d k : ℕ} (hb : 0 < b) (hd : d < b) :
    μ (event b d k) = ENNReal.ofReal (1/(b:ℝ)) := by
  unfold event digit
  rw [← Nat.cast_pow, grid_measure (b^(k+1)) (pow_pos hb _) (fun r => r%b=d)]
  rw [pow_succ]
  have h := last_digit_count b d (b^k) hd (fun _ => True)
  simp only [and_true, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_range] at h
  rw [h, Nat.cast_mul]
  congr 1
  have hbr : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hk : (↑(b^k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hb.ne')
  field_simp

private theorem digit_shift (b i j : ℕ) (hb : 0 < b) (hij : i < j) (x : ℝ) :
    digit b i x = (Nat.floor (x*(b:ℝ)^(j+1)) / b^(j-i)) % b := by
  have hh : j+1 = (i+1)+(j-i) := by omega
  have hbr : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hx : x*(b:ℝ)^(i+1) = x*(b:ℝ)^(j+1) / ((b^(j-i) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    calc
      _ = x*(b:ℝ)^(i+1)*(b:ℝ)^(j-i) / (b:ℝ)^(j-i) :=
        (mul_div_cancel_right₀ _ (pow_ne_zero _ hbr)).symm
      _ = _ := by rw [mul_assoc, ← pow_add, ← hh]
  unfold digit
  rw [hx, Nat.floor_div_natCast]

private theorem joint {b d i j : ℕ} (hb : 0 < b) (hd : d < b) (hij : i < j) :
    μ (event b d i ∩ event b d j) = (ENNReal.ofReal (1/(b:ℝ)))^2 := by
  let M := b^(j-i-1)
  have hM : 0 < M := pow_pos hb _
  have hs : b^(j-i) = M*b := by rw [show j-i = (j-i-1)+1 by omega, pow_succ]
  have hq : b^(j+1) = (b^i*b)*M*b := by
    dsimp [M]
    rw [← pow_succ b i, ← pow_add, ← pow_succ]
    congr 1
    omega
  have hset : event b d i ∩ event b d j =
      {x : ℝ | Nat.floor (x*((b^(j+1) : ℕ) : ℝ)) % b = d ∧
          (Nat.floor (x*((b^(j+1) : ℕ) : ℝ)) / b / M) % b = d} := by
    ext x
    change digit b i x = d ∧ digit b j x = d ↔ _
    rw [digit_shift b i j hb hij, hs, Nat.mul_comm M b, ← Nat.div_div_eq_div_mul]
    simp only [digit, Nat.cast_pow, mem_setOf_eq, and_comm]
  rw [hset, grid_measure _ (pow_pos hb _) (fun r => r%b=d ∧ (r/b/M)%b=d), hq,
    last_digit_count b d _ hd (fun r => (r/M)%b=d),
    quotient_count M _ hM (fun r => r%b=d)]
  have h := last_digit_count b d (b^i) hd (fun _ => True)
  simp only [and_true, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_range] at h
  rw [h]
  have hs' : 0 ≤ (1/(b:ℝ)) := by positivity
  rw [pow_two, ← ENNReal.ofReal_mul hs']
  congr 1
  push_cast
  have hbr : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hMr : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

private noncomputable def observe (b d k : ℕ) : ℝ → ℝ :=
  (event b d k).indicator (fun _ => 1)

private theorem observe_measurable (b d k : ℕ) : Measurable (observe b d k) :=
  measurable_const.indicator (event_measurable b d k)

private theorem indicator_generated (s : Set ℝ) (T : Set ℝ) :
    MeasurableSet[MeasurableSpace.generateFrom {s}]
      ((s.indicator (fun _ => (1 : ℝ))) ⁻¹' T) := by
  classical
  have h : MeasurableSet[MeasurableSpace.generateFrom {s}] s :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
  by_cases h₀ : (0:ℝ) ∈ T <;> by_cases h₁ : (1:ℝ) ∈ T <;>
    simp [Set.indicator_const_preimage_eq_union, h₀, h₁, h, h.compl]

private theorem observe_independent {b d : ℕ} (hb : 0 < b) (hd : d < b) :
    Pairwise (fun i j => IndepFun (observe b d i) (observe b d j) μ) := by
  letI : IsProbabilityMeasure μ := μ_probability
  have proof_order (i j : ℕ) (hij : i < j) : IndepFun (observe b d i) (observe b d j) μ := by
    apply (indepFun_iff_indepSet_preimage (observe_measurable b d i) (observe_measurable b d j)).mpr
    intro s t hs ht
    have he : IndepSet (event b d i) (event b d j) μ := by
      apply (indepSet_iff_measure_inter_eq_mul (event_measurable b d i) (event_measurable b d j) μ).mpr
      rw [joint hb hd hij, marginal hb hd, marginal hb hd, pow_two]
    have hi : Indep (MeasurableSpace.generateFrom {event b d i})
        (MeasurableSpace.generateFrom {event b d j}) μ := he
    exact hi.indepSet_of_measurableSet (indicator_generated _ s) (indicator_generated _ t)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact proof_order i j h
  · exact (proof_order j i h).symm

private theorem observe_law {b d : ℕ} (hb : 0 < b) (hd : d < b) (k : ℕ) :
    IdentDistrib (observe b d k) (observe b d 0) μ μ := by
  letI : IsProbabilityMeasure μ := μ_probability
  refine ⟨(observe_measurable b d k).aemeasurable, (observe_measurable b d 0).aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (observe_measurable b d k) hs,
    Measure.map_apply (observe_measurable b d 0) hs]
  by_cases h₀ : (0:ℝ) ∈ s <;> by_cases h₁ : (1:ℝ) ∈ s <;>
    simp [observe, Set.indicator_const_preimage_eq_union, h₀, h₁,
      event_measurable, measure_compl, marginal hb hd]

private theorem frequency {b d : ℕ} (hb : 0 < b) (hd : d < b) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (((Finset.range n).filter fun k => digit b k x = d).card : ℝ) / n)
      atTop (𝓝 (b:ℝ)⁻¹) := by
  letI : IsProbabilityMeasure μ := μ_probability
  have hi : Integrable (observe b d 0) μ :=
    (integrable_const (1:ℝ)).indicator (event_measurable b d 0)
  have he : (∫ x, observe b d 0 x ∂μ) = (b:ℝ)⁻¹ := by
    change (∫ x, (event b d 0).indicator (1 : ℝ → ℝ) x ∂μ) = (b:ℝ)⁻¹
    rw [integral_indicator_one (event_measurable b d 0), Measure.real, marginal hb hd,
      ENNReal.toReal_ofReal (by positivity), one_div]
  filter_upwards [strong_law_ae_real (observe b d) hi (observe_independent hb hd) (observe_law hb hd)] with x hx
  rw [he] at hx
  simpa only [observe, Set.indicator_apply, event, Set.mem_setOf_eq, Finset.sum_boole] using hx

theorem target_bound : B24NormalBorelMeasure1Bound (1) := by
  unfold B24NormalBorelMeasure1Bound
  let T : Set ℝ := {x | x ∈ Icc (0:ℝ) 1 ∧ ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, d < b →
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun k => digit b k x = d).card : ℝ) / n)
      atTop (𝓝 (b:ℝ)⁻¹)}
  change ENNReal.ofReal 1 ≤ volume T
  have hg : ∀ᵐ x ∂μ, ∀ b d : ℕ, 2 ≤ b → d < b →
      Tendsto (fun n : ℕ => (((Finset.range n).filter fun k => digit b k x = d).card : ℝ) / n)
        atTop (𝓝 (b:ℝ)⁻¹) := by
    rw [ae_all_iff]
    intro b
    rw [ae_all_iff]
    intro d
    by_cases hb : 2 ≤ b <;> by_cases hd : d < b
    · exact (frequency (by omega : 0 < b) hd).mono fun x hx _ _ => hx
    all_goals exact Filter.Eventually.of_forall (by simp [hb, hd])
  have hT : ∀ᵐ x ∂μ, x ∈ T := by
    have hI : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
    filter_upwards [hI, hg] with x hx h
    exact ⟨⟨hx.1, hx.2.le⟩, fun b hb d hd => h b d hb hd⟩
  letI : IsProbabilityMeasure μ := μ_probability
  have h' : μ T = 1 := (measure_congr (Filter.eventuallyEqSet_univ.mpr hT)).trans measure_univ
  rw [ENNReal.ofReal_one, ← h']
  exact (Measure.restrict_le_self : μ ≤ volume) T

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
