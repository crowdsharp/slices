/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-shearer-entropy-loomis-whitney`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-shearer-entropy-loomis-whitney/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Positivity

namespace SharpBounds

/- @donor: finite-fiber-sum-power-bound | Bounds the power of a fiber sum from product bounds and column totals. -/
private theorem sum_power_le_of_fiber_bounds {α : Type} [Fintype α] {d : ℕ} (hd : 0 < d)
    (a : α → ℝ) (b : Fin d → α → ℝ) (c : ℝ) (D : Fin d → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ i x, 0 ≤ b i x)
    (hc : 0 < c) (hD : ∀ i, 0 < D i)
    (hlocal : ∀ x, (a x)^d ≤ c * ∏ i, b i x)
    (hcolumn : ∀ i, (∑ x, b i x) ≤ D i) :
    (∑ x, a x)^d ≤ c * ∏ i, D i := by
  classical
  let P := c * ∏ i, D i
  let L : ℝ := P ^ ((d : ℝ)⁻¹)
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hP : 0 < P := mul_pos hc (Finset.prod_pos (fun i _ => hD i))
  have hL : 0 < L := Real.rpow_pos_of_pos hP _
  have hLpow : L^d = P := Real.rpow_inv_natCast_pow hP.le hd.ne'
  have hcast (x : α) :
      (a x / L)^d ≤ ∏ i, b i x / D i := by
    rw [div_pow, hLpow, Finset.prod_div_distrib]
    refine (div_le_div_of_nonneg_right (hlocal x) hP.le).trans_eq ?_
    dsimp [P]
    rw [mul_div_mul_left _ _ hc.ne']
  have hAM (x : α) :
      a x / L ≤ (∑ i : Fin d, b i x / D i) / d := by
    have h := Real.rpow_le_rpow (pow_nonneg (div_nonneg (ha x) hL.le) d)
      (hcast x) (inv_nonneg.mpr hdp.le)
    rw [Real.pow_rpow_inv_natCast (div_nonneg (ha x) hL.le) hd.ne'] at h
    refine h.trans ?_
    simpa [nsmul_eq_mul] using
      Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin d => (1:ℝ)) (fun i => b i x / D i)
      (fun _ _ => zero_le_one) (by simpa [nsmul_eq_mul] using hdp)
      (fun i _ => div_nonneg (hb i x) (hD i).le)
  have hs : (∑ x, a x / L) ≤ ∑ x, (∑ i : Fin d, b i x / D i) / d :=
    Finset.sum_le_sum (fun x _ => hAM x)
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm] at hs
  have htot : (∑ i : Fin d, ∑ x, b i x / D i) ≤ d := by
    calc
      _ ≤ ∑ _i : Fin d, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.sum_div, div_le_one (hD i)]
        exact hcolumn i
      _ = _ := by simp [nsmul_eq_mul]
  have hsum : (∑ x, a x) ≤ L := (div_le_one hL).mp
    (hs.trans ((div_le_one hdp).mpr htot))
  change (∑ x, a x)^d ≤ P
  rw [← hLpow]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => ha x)) hsum d

example (x : ℝ) (hx : 0 ≤ x) (hx2 : x^2 ≤ 1) : (2*x)^2 ≤ (2:ℝ)^2 := by
  have h := sum_power_le_of_fiber_bounds (α := Bool) (d := 2) (by decide)
    (fun _ => x) (fun _ _ => 1) 1 (fun _ => 2)
    (fun _ => hx) (by intros; norm_num) (by norm_num) (by intro; norm_num)
    (by intro; simpa using hx2) (by intro; norm_num [Fintype.univ_bool])
  simpa [Fintype.univ_bool, Fin.prod_univ_succ] using h
/- @end_donor -/

/-- Grand Problem Specification — Loomis–Whitney Coordinate-Projection Volume Bound & Entropy Submodularity (`summit-shearer-entropy-loomis-whitney`):
    Decomposed into Shannon strong submodularity + fiber Cauchy–Schwarz slice induction: |S|^{d−1} ≤ ∏_{i=1}^d |π_{−i}(S)|.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-shearer-entropy-loomis-whitney/`. -/
def target_conjecture : Prop :=
  ∀ (d n : ℕ) (S : Finset (Fin d → Fin n)),
    2 ≤ d →
    S.card ^ (d - 1) ≤
      ∏ i : Fin d,
        (S.image (fun (x : Fin d → Fin n) (j : Fin d) => if j = i then (none : Option (Fin n)) else some (x j))).card

private def dropCoordinate {d : ℕ} {α : Type} (i : Fin d) (x : Fin d → α) :
    Fin d → Option α := fun j => if j = i then none else some (x j)

private noncomputable def coordinateSlice {d : ℕ} {α : Type} (S : Finset (Fin (d+1) → α))
    (t : α) : Finset (Fin d → α) := by
  classical
  exact (S.filter (fun x => x 0 = t)).image Fin.tail

private theorem mem_coordinateSlice {d : ℕ} {α : Type} (S : Finset (Fin (d+1) → α))
    (t : α) (y : Fin d → α) :
    y ∈ coordinateSlice S t ↔ Fin.cons t y ∈ S := by
  classical
  change y ∈ (S.filter (fun x => x 0 = t)).image Fin.tail ↔ _
  constructor
  · intro hy
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hy
    obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
    simpa only [← he, ← hx0, Fin.cons_self_tail] using hxS
  · intro hy
    exact Finset.mem_image.mpr ⟨Fin.cons t y, Finset.mem_filter.mpr ⟨hy, Fin.cons_zero _ _⟩,
      Fin.tail_cons _ _⟩

private theorem sum_card_coordinateSlice {d : ℕ} {α : Type} [Fintype α]
    (S : Finset (Fin (d+1) → α)) :
    (∑ t, (coordinateSlice S t).card) = S.card := by
  classical
  have hcard (t : α) : (coordinateSlice S t).card = (S.filter (fun x => x 0 = t)).card := by
    unfold coordinateSlice
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have he : x 0 = y 0 := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    calc
      x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = Fin.cons (y 0) (Fin.tail y) := by rw [he,h]
      _ = y := Fin.cons_self_tail y
  simp_rw [hcard]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (d+1) → α => x 0)
    (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

private theorem slice_card_le_projection {d : ℕ} {α : Type}
    [DecidableEq α] (S : Finset (Fin (d+1) → α)) (t : α) :
    (coordinateSlice S t).card ≤ (S.image (dropCoordinate 0)).card := by
  classical
  let extend (y : Fin d → α) : Fin (d+1) → Option α := Fin.cons none (fun j => some (y j))
  refine Finset.card_le_card_of_injOn extend ?_ ?_
  · intro y hy
    refine Finset.mem_image.mpr ⟨Fin.cons t y, (mem_coordinateSlice S t y).mp hy, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [dropCoordinate, extend]
    · simp [dropCoordinate, extend]
  · intro y hy z hz he
    funext j
    have h := congrFun he j.succ
    simpa [extend] using h

private theorem sum_slice_projection_le {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset (Fin (d+1) → α)) (i : Fin d) :
    (∑ t, ((coordinateSlice S t).image (dropCoordinate i)).card) ≤
      (S.image (dropCoordinate i.succ)).card := by
  classical
  let families (t : α) := (coordinateSlice S t).image (dropCoordinate i)
  let extend (z : Σ _t : α, Fin d → Option α) : Fin (d+1) → Option α :=
    Fin.cons (some z.1) z.2
  have h : ((Finset.univ : Finset α).sigma families).card ≤ (S.image (dropCoordinate i.succ)).card := by
    refine Finset.card_le_card_of_injOn extend ?_ ?_
    · intro z hz
      obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp hz).2
      refine Finset.mem_image.mpr ⟨Fin.cons z.1 y, (mem_coordinateSlice S z.1 y).mp hy, ?_⟩
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [dropCoordinate, extend, Ne.symm (Fin.succ_ne_zero i)]
      · simp [← hyz, dropCoordinate, extend]
    · rintro ⟨t,y⟩ _ ⟨u,z⟩ _ he
      have hhead : t = u := by simpa [extend] using congrFun he 0
      subst u
      have htail : y = z := funext fun j => by simpa [extend] using congrFun he j.succ
      subst z
      rfl
  simpa only [Finset.card_sigma, families] using h

private theorem finite_projection_bound {α : Type} [Fintype α] [DecidableEq α]
    (d : ℕ) (hd : 1 ≤ d) (S : Finset (Fin d → α)) (hne : S.Nonempty) :
    S.card ^ (d-1) ≤ ∏ i : Fin d, (S.image (dropCoordinate i)).card := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst d
      simpa using hne.image (f := dropCoordinate (0 : Fin 1)) |>.card_pos
    · have hdpos := Nat.pos_of_ne_zero hd0
      let a (t : α) : ℝ := (coordinateSlice S t).card
      let b (i : Fin d) (t : α) : ℝ := ((coordinateSlice S t).image (dropCoordinate i)).card
      let c : ℝ := (S.image (dropCoordinate (0 : Fin (d+1)))).card
      let D (i : Fin d) : ℝ := (S.image (dropCoordinate i.succ)).card
      have hmass : (∑ t, a t) = S.card := by dsimp [a]; exact_mod_cast sum_card_coordinateSlice S
      have hc : 0 < c := by dsimp [c]; exact_mod_cast (hne.image (f := dropCoordinate (0 : Fin (d+1)))).card_pos
      have hD (i : Fin d) : 0 < D i := by
        dsimp [D]
        exact_mod_cast (hne.image (f := dropCoordinate i.succ)).card_pos
      have hlocal (t : α) : (a t)^d ≤ c * ∏ i, b i t := by
        by_cases ht : (coordinateSlice S t).Nonempty
        · have hi : (a t)^(d-1) ≤ ∏ i, b i t := by dsimp [a,b]; exact_mod_cast ih hdpos _ ht
          have hbnd : a t ≤ c := by dsimp [a,c]; exact_mod_cast slice_card_le_projection S t
          have hp : (a t)^d = (a t)^(d-1) * a t := by
            conv_lhs => rw [show d = (d-1)+1 by omega]
            rw [pow_succ]
          rw [hp]
          exact (mul_le_mul hi hbnd (by positivity) (Finset.prod_nonneg (fun _ _ => by positivity))).trans_eq
            (mul_comm _ _)
        · have hz := Finset.not_nonempty_iff_eq_empty.mp ht
          simp only [a,hz,Finset.card_empty,Nat.cast_zero,zero_pow hd0]
          exact mul_nonneg hc.le (Finset.prod_nonneg (fun _ _ => by positivity))
      have hcol (i : Fin d) : (∑ t, b i t) ≤ D i := by
        dsimp [b,D]
        exact_mod_cast sum_slice_projection_le S i
      have h := sum_power_le_of_fiber_bounds hdpos a b c D (fun _ => by positivity)
        (fun _ _ => by positivity) hc hD hlocal hcol
      rw [hmass] at h
      rw [Fin.prod_univ_succ]
      change S.card^d ≤ _
      dsimp [c,D] at h
      exact_mod_cast h

theorem target_theorem : target_conjecture := by
  intro d n S hd
  change S.card ^ (d-1) ≤ ∏ i : Fin d, (S.image (dropCoordinate i)).card
  by_cases h : S.Nonempty
  · exact finite_projection_bound d (by omega) S h
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, zero_pow (by omega)]
    exact Nat.zero_le _

#print axioms target_theorem

end SharpBounds
