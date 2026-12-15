import LoomisWhitneyDag.Specs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

open scoped Classical

namespace LoomisWhitneyDag.AllDimensionsFiberInductionLoomisWhitneyWitness

private def mask {d n : ℕ} (i : Fin d) (x : Fin d → Fin n) (j : Fin d) : Option (Fin n) :=
  if j = i then none else some (x j)

private def slice {m n : ℕ} (S : Finset (Fin (m + 1) → Fin n)) (c : Fin n) :
    Finset (Fin m → Fin n) :=
  (S.filter (fun x => x (Fin.last m) = c)).image Fin.init

private theorem sliceSum {m n : ℕ} (S : Finset (Fin (m + 1) → Fin n)) :
    (∑ c : Fin n, (slice S c).card) = S.card := by
  have hinj (c : Fin n) : Set.InjOn (fun x : Fin (m + 1) → Fin n => Fin.init x) (↑(S.filter fun x => x (Fin.last m) = c)) := by
    intro x hx y hy h
    dsimp only at h
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    calc
      x = Fin.snoc (Fin.init x) c := by rw [← hx', Fin.snoc_init_self]
      _ = Fin.snoc (Fin.init y) c := by rw [h]
      _ = y := by rw [← hy', Fin.snoc_init_self]
  simp only [slice, Finset.card_image_of_injOn (hinj _)]
  rw [Finset.sum_card_fiberwise_eq_card_filter S Finset.univ (fun x => x (Fin.last m))]
  simp

private theorem sliceCap {m n : ℕ} (S : Finset (Fin (m + 1) → Fin n)) (c : Fin n) :
    (slice S c).card ≤ (S.image (mask (Fin.last m))).card := by
  let e (x : Fin m → Fin n) := mask (Fin.last m) (Fin.snoc x c)
  have he : Function.Injective e := by
    intro x y h
    funext j
    have hj := congrFun h (Fin.castSucc j)
    simpa [e, mask, Fin.castSucc_ne_last] using hj
  rw [← Finset.card_image_of_injective (slice S c) he]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hx' := Finset.mem_filter.mp hx
  refine Finset.mem_image.mpr ⟨x, hx'.1, ?_⟩
  change mask (Fin.last m) x = mask (Fin.last m) (Fin.snoc (Fin.init x) c)
  rw [← hx'.2, Fin.snoc_init_self]

private theorem projectionSliceCap {m n : ℕ} (S : Finset (Fin (m + 1) → Fin n)) (r : Fin m) :
    (∑ c : Fin n, ((slice S c).image (mask r)).card) ≤
      (S.image (mask r.castSucc)).card := by
  let T : Finset (Σ _ : Fin n, Fin m → Option (Fin n)) :=
    Finset.univ.sigma (fun c => (slice S c).image (mask r))
  let e (x : Σ _ : Fin n, Fin m → Option (Fin n)) : Fin (m + 1) → Option (Fin n) := Fin.snoc x.2 (some x.1)
  have he : Function.Injective e := by
    rintro ⟨c, x⟩ ⟨b, y⟩ h
    have hcb : c = b := by simpa [e] using congrFun h (Fin.last m)
    subst b
    have hxy : x = y := by simpa [e] using congrArg Fin.init h
    subst y
    rfl
  calc
    _ = T.card := (Finset.card_sigma _ _).symm
    _ = (T.image e).card := (Finset.card_image_of_injective _ he).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨⟨c, y⟩, hy, rfl⟩ := Finset.mem_image.mp hz
      have hy' := (Finset.mem_sigma.mp hy).2
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hx' := Finset.mem_filter.mp hx
      refine Finset.mem_image.mpr ⟨x, hx'.1, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [mask, e, Ne.symm (Fin.castSucc_ne_last r), hx'.2]
      · simp [mask, e, Fin.init, Fin.castSucc_inj]

-- The generalized Hölder argument is shared with CrowdSharp record #5371.
private theorem sliceHolder (m K : ℕ) (w : Fin K → Fin m → ℝ)
    (hm : 1 ≤ m) (hw : ∀ c r, 0 ≤ w c r) :
    (∑ c, ∏ r, w c r) ^ m ≤ ∏ r, ∑ c, (w c r) ^ m := by
  revert hm hw
  classical
  intro hm hw
  let A (r : Fin m) := ∑ c : Fin K, w c r ^ m
  have hA (r : Fin m) : 0 ≤ A r := Finset.sum_nonneg fun c _ => pow_nonneg (hw c r) _
  by_cases hz : ∃ r, A r = 0
  · obtain ⟨r, hr⟩ := hz
    have hzero (c : Fin K) : w c r = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun c (_ : c ∈ (Finset.univ : Finset (Fin K))) =>
        pow_nonneg (hw c r) m)).1 hr c (Finset.mem_univ _)
      exact (pow_eq_zero_iff (by omega : m ≠ 0)).1 hs
    have hprod (c : Fin K) : ∏ j : Fin m, w c j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (hzero c)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hr]
    simp [hprod, show m ≠ 0 by omega]
  · have hpos (r : Fin m) : 0 < A r := lt_of_le_of_ne (hA r) (Ne.symm fun h => hz ⟨r, h⟩)
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    let t (r : Fin m) := A r ^ (1 / (m : ℝ))
    have ht (r) : 0 < t r := Real.rpow_pos_of_pos (hpos r) _
    have htpow (r) : (t r) ^ m = A r := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hA r), one_div_mul_cancel hm'.ne', Real.rpow_one]
    let u (c : Fin K) (r : Fin m) := w c r / t r
    have hu (c r) : 0 ≤ u c r := div_nonneg (hw c r) (ht r).le
    have hu1 (r) : (∑ c, u c r ^ m) = 1 := by
      simp only [u, div_pow, htpow, ← Finset.sum_div]
      exact div_self (hpos r).ne'
    have weights : (∑ _r : Fin m, (1 : ℝ) / (m : ℝ)) = 1 := by
      simp [hm'.ne', nsmul_eq_mul]
    have hrow (c) : (∏ r, u c r) ≤ ∑ r, (1 / (m : ℝ)) * u c r ^ m := by
      have hag := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin m))
        (fun _ => 1 / (m : ℝ)) (fun r => u c r ^ m) (fun _ _ => by positivity)
        weights (fun r _ => pow_nonneg (hu c r) _)
      have he (r) : (u c r ^ m) ^ (1 / (m : ℝ)) = u c r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hu c r), mul_one_div_cancel hm'.ne', Real.rpow_one]
      simpa only [he] using hag
    have hnormalized : (∑ c, ∏ r, u c r) ≤ 1 := by
      calc
        _ ≤ ∑ c, ∑ r, (1 / (m : ℝ)) * u c r ^ m :=
          Finset.sum_le_sum fun c _ => hrow c
        _ = 1 := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hu1, mul_one, weights]
    have hT : 0 < ∏ r, t r := Finset.prod_pos (fun r _ => ht r)
    have hsum : ∑ c, ∏ r, w c r ≤ ∏ r, t r := by
      simp only [u, Finset.prod_div_distrib, ← Finset.sum_div] at hnormalized
      simpa only [one_mul] using (div_le_iff₀ hT).1 hnormalized
    calc
      _ ≤ (∏ r, t r) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun r _ => hw c r) hsum _
      _ = _ := by simp only [← Finset.prod_pow, htpow, A]

private theorem fiberPower (m n : ℕ) (a : Fin n → ℕ) (b : Fin n → Fin m → ℕ) (T : ℕ)
    (hm : 1 ≤ m) (ha : ∀ c, a c ≤ T) (hab : ∀ c, a c ^ (m - 1) ≤ ∏ r, b c r) :
    (∑ c, a c) ^ m ≤ (∏ r, ∑ c, b c r) * T := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let root (x : ℕ) := (x : ℝ) ^ (1 / (m : ℝ))
  have root_nonneg (x) : 0 ≤ root x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have root_pow (x) : root x ^ m = x := by
    dsimp [root]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x),
      one_div_mul_cancel hmR.ne', Real.rpow_one]
  have hrow (c : Fin n) : (a c : ℝ) ≤ root T * ∏ r, root (b c r) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by
      exact mul_nonneg (root_nonneg _) (Finset.prod_nonneg fun _ _ => root_nonneg _)) hm0).1
    rw [mul_pow, ← Finset.prod_pow, root_pow]
    simp only [root_pow]
    have hmul := Nat.mul_le_mul (ha c) (hab c)
    rw [← pow_succ', Nat.sub_add_cancel hm] at hmul
    exact_mod_cast hmul
  have hsum : (∑ c, (a c : ℝ)) ≤ root T * (∑ c, ∏ r, root (b c r)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hrow c
  have hpower := pow_le_pow_left₀ (Finset.sum_nonneg fun c _ => Nat.cast_nonneg (a c)) hsum m
  rw [mul_pow, root_pow] at hpower
  have hholder := sliceHolder m n (fun c r => root (b c r)) hm
    (fun c r => root_nonneg (b c r))
  simp only [root_pow] at hholder
  have hfinal := hpower.trans (mul_le_mul_of_nonneg_left hholder (Nat.cast_nonneg T))
  rw [mul_comm (T : ℝ)] at hfinal
  exact_mod_cast hfinal

-- The planar base case is shared with CrowdSharp record #5369.
private theorem baseTwo {n : ℕ} (S : Finset (Fin 2 → Fin n)) :
    S.card ≤ ∏ i : Fin 2, (S.image (mask i)).card := by
  let both (x : Fin 2 → Fin n) := (mask 0 x, mask 1 x)
  have hinj : Function.Injective both := by
    intro x y h
    funext j
    fin_cases j
    · simpa [both, mask] using congrFun (congrArg Prod.snd h) (0 : Fin 2)
    · simpa [both, mask] using congrFun (congrArg Prod.fst h) (1 : Fin 2)
  have hsub : S.image both ⊆ (S.image (mask 0)).product (S.image (mask 1)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  rw [Fin.prod_univ_two, ← Finset.card_product, ← Finset.card_image_of_injective S hinj]
  exact Finset.card_le_card hsub
theorem fiber_ind_loomis_whitney_ok : LoomisWhitneyDag.Specs.AllDimensionsFiberInductionLoomisWhitneyWitnessSpec := by
  classical
  intro d n S hd
  change S.card ^ (d - 1) ≤ ∏ i : Fin d, (S.image (mask i)).card
  induction d, hd using Nat.le_induction with
  | base => simpa using baseTwo S
  | succ m hm ih =>
    have hm1 : 1 ≤ m := by omega
    let a (c : Fin n) := (slice S c).card
    let b (c : Fin n) (r : Fin m) := ((slice S c).image (mask r)).card
    let T := (S.image (mask (Fin.last m))).card
    have hsum : ∑ c, a c = S.card := sliceSum S
    have hpower := fiberPower m n a b T hm1 (sliceCap S) (fun c => ih (slice S c))
    rw [hsum] at hpower
    rw [show m + 1 - 1 = m by omega, Fin.prod_univ_castSucc]
    refine hpower.trans (Nat.mul_le_mul_right T ?_)
    exact Finset.prod_le_prod fun r _ => projectionSliceCap S r

end LoomisWhitneyDag.AllDimensionsFiberInductionLoomisWhitneyWitness
