import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pp/b83-ppw-ashbaugh-benguria-2d/ (exclude .lake/) -/


namespace SharpBounds

/-- Ashbaugh–Benguria 2D eigenvalue ratio ceiling `(3.831706 / 2.4048255)^2 ≤ C` (`≈ 2.538733`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let J0 (x : ℝ) : ℝ := ∑' m : ℕ, ((-1 : ℝ) ^ m) * ((x / 2) ^ (2 * m)) / ((Nat.factorial m : ℝ) ^ 2)
  let J1 (x : ℝ) : ℝ := ∑' m : ℕ, ((-1 : ℝ) ^ m) * ((x / 2) ^ (2 * m + 1)) / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))
  ∃ j0 j1 : ℝ, 2 < j0 ∧ j0 < 3 ∧ 3 < j1 ∧ j1 < 4 ∧ J0 j0 = 0 ∧ J1 j1 = 0 ∧ (j1 / j0) ^ 2 ≤ C

private noncomputable def besTerm (l : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  x^n/((n.factorial:ℝ)*((n+l).factorial:ℝ))

private noncomputable def besSum (l : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-1:ℝ)^n*besTerm l x n

private noncomputable def besPart (l : ℕ) (x : ℝ) (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.range K, (-1:ℝ)^n*besTerm l x n

private theorem besTerm_nonneg (l n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besTerm l x n := by
  unfold besTerm
  exact div_nonneg (pow_nonneg hx _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem besTerm_mono (l n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    besTerm l x n ≤ besTerm l y n := by
  unfold besTerm
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem besTerm_half (l n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 4) :
    besTerm l x (n+1) ≤ (1/2:ℝ)*besTerm l x n := by
  let D := (n+1:ℝ)*((n:ℝ)+l+1)
  have hD₈ : 8 ≤ D := by
    have hn': (2:ℝ)≤n := by exact_mod_cast hn
    have hl : (0:ℝ)≤l := Nat.cast_nonneg _
    dsimp only [D]
    nlinarith only [mul_nonneg (show (0:ℝ)≤n-2 by linarith)
      (show (0:ℝ)≤n+l-2 by linarith), hn',hl]
  have hD : 0 < D := by linarith
  have hStep : besTerm l x (n+1)*D = x*besTerm l x n := by
    unfold besTerm D
    rw [show n+1+l = (n+l)+1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hp (m : ℕ) : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    field_simp [hp n,hp (n+l),show (n:ℝ)+1 ≠ 0 by positivity,
      show (n:ℝ)+l+1 ≠ 0 by positivity]
    <;> ring
  apply le_of_mul_le_mul_right _ hD
  rw [hStep]
  have hTerm := besTerm_nonneg l n hx
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx₁) hTerm,
    mul_nonneg (sub_nonneg.mpr hD₈) hTerm]

private theorem bes_major (l K : ℕ) (hK : 2 ≤ K) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 4) (n : ℕ) :
    besTerm l x (n+K) ≤ besTerm l x K*(1/2:ℝ)^n := by
  induction n with
  | zero => simp only [Nat.zero_add,pow_zero,mul_one,le_refl]
  | succ n ih =>
    rw [show n+1+K = n+K+1 by omega]
    calc
      _ ≤ (1/2:ℝ)*besTerm l x (n+K) := besTerm_half l _ (by omega) hx hx₁
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith only [ih]

private theorem bes_geometric (t : ℝ) : Summable (fun i : ℕ => t*(1/2:ℝ)^i) :=
  (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2 < 1 by norm_num)).mul_left _

private theorem bes_summable (l : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 4) :
    Summable (besTerm l x) := by
  apply (summable_nat_add_iff 2).1
  exact Summable.of_nonneg_of_le (fun n => besTerm_nonneg l _ hx)
    (bes_major l 2 le_rfl hx hx₁) (bes_geometric _)

private theorem bes_err (l K : ℕ) (hK : 2 ≤ K) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 4) :
    |besSum l x - besPart l x K| ≤ 2*besTerm l x K := by
  have hs := (bes_summable l hx hx₁).alternating
  have hg : Summable (fun i : ℕ => ‖(-1:ℝ)^(i+K)*besTerm l x (i+K)‖) := by
    simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Real.norm_eq_abs,abs_of_nonneg (besTerm_nonneg l _ hx)] using
      (summable_nat_add_iff K).2 (bes_summable l hx hx₁)
  unfold besSum besPart
  rw [← hs.sum_add_tsum_nat_add K, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hg).trans ?_
  calc
    _ ≤ ∑' i : ℕ, besTerm l x K*(1/2:ℝ)^i := by
      apply hg.tsum_le_tsum _ (bes_geometric _)
      intro i
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
        Real.norm_eq_abs,abs_of_nonneg (besTerm_nonneg l _ hx)]
      exact bes_major l K hK hx hx₁ i
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

private theorem bes_continuous (l : ℕ) : ContinuousOn (besSum l) (Set.Icc 0 4) := by
  unfold besSum
  refine continuousOn_tsum ?_ (bes_summable l (show 0 ≤ (4:ℝ) by norm_num) le_rfl) ?_
  · intro i
    unfold besTerm
    fun_prop
  · intro i x hx
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_eq_abs,
      abs_of_nonneg (besTerm_nonneg l _ hx.1)]
    exact besTerm_mono l i hx.1 hx.2

theorem target_bound : target_pred (2.53873413) := by
  have hCross {a b : ℝ} (l : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4)
      (hpos : 0 < besSum l a) (hneg : besSum l b < 0) :
      ∃ u ∈ Set.Icc a b, besSum l u = 0 :=
    intermediate_value_Icc' hab ((bes_continuous l).mono (Set.Icc_subset_Icc ha hb)) ⟨hneg.le,hpos.le⟩
  have h0a : 0 < besSum 0 1.4457964213625625 := by
    have h := (abs_le.mp (bes_err 0 12 (by decide) (by norm_num : (0:ℝ) ≤ 1.4457964213625625) (by norm_num))).1
    norm_num [besPart,besTerm,Nat.factorial_succ,Finset.sum_range_succ] at h
    linarith only [h]
  have h0b : besSum 0 1.44579654160384 < 0 := by
    have h := (abs_le.mp (bes_err 0 12 (by decide) (by norm_num : (0:ℝ) ≤ 1.44579654160384) (by norm_num))).2
    norm_num [besPart,besTerm,Nat.factorial_succ,Finset.sum_range_succ] at h
    linarith only [h]
  have h1a : 0 < besSum 1 3.6704925260237025 := by
    have h := (abs_le.mp (bes_err 1 12 (by decide) (by norm_num : (0:ℝ) ≤ 3.6704925260237025) (by norm_num))).1
    norm_num [besPart,besTerm,Nat.factorial_succ,Finset.sum_range_succ] at h
    linarith only [h]
  have h1b : besSum 1 3.670492717609 < 0 := by
    have h := (abs_le.mp (bes_err 1 12 (by decide) (by norm_num : (0:ℝ) ≤ 3.670492717609) (by norm_num))).2
    norm_num [besPart,besTerm,Nat.factorial_succ,Finset.sum_range_succ] at h
    linarith only [h]
  obtain ⟨u,hu,hu₀⟩ := hCross 0 (by norm_num) (by norm_num) (by norm_num) h0a h0b
  obtain ⟨v,hv,hv₀⟩ := hCross 1 (by norm_num) (by norm_num) (by norm_num) h1a h1b
  have hu' : 0 ≤ u := by linarith only [hu.1]
  have hv' : 0 ≤ v := by linarith only [hv.1]
  let r := 2*Real.sqrt u
  let s := 2*Real.sqrt v
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hs : 0 ≤ s := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hrr : (r/2)^2=u := by
    rw [show r/2=Real.sqrt u by dsimp [r]; ring]
    exact Real.sq_sqrt hu'
  have hss : (s/2)^2=v := by
    rw [show s/2=Real.sqrt v by dsimp [s]; ring]
    exact Real.sq_sqrt hv'
  have hr₂ : r^2=4*u := by linarith only [show (r/2)^2=u from hrr]
  have hs₂ : s^2=4*v := by linarith only [show (s/2)^2=v from hss]
  refine ⟨r,s,?_,?_,?_,?_,?_,?_,?_⟩
  · apply (sq_lt_sq₀ (by norm_num) hr).1
    rw [hr₂]
    linarith only [hu.1]
  · apply (sq_lt_sq₀ hr (by norm_num)).1
    rw [hr₂]
    linarith only [hu.2]
  · apply (sq_lt_sq₀ (by norm_num) hs).1
    rw [hs₂]
    linarith only [hv.1]
  · apply (sq_lt_sq₀ hs (by norm_num)).1
    rw [hs₂]
    linarith only [hv.2]
  · rw [←hu₀]
    unfold besSum
    apply tsum_congr
    intro i
    rw [pow_mul,hrr]
    simp only [besTerm,Nat.add_zero,pow_two,mul_div_assoc]
  · calc
      _ = (s/2)*besSum 1 v := by
        unfold besSum
        rw [←tsum_mul_left]
        apply tsum_congr
        intro i
        rw [pow_succ (s/2) (2*i),pow_mul,hss]
        unfold besTerm
        ring
      _ = 0 := by rw [hv₀,mul_zero]
  · rw [div_pow,hr₂,hs₂]
    apply (div_le_iff₀ (by linarith only [hu.1] : 0 < 4*u)).2
    linarith only [hu.1,hv.2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
