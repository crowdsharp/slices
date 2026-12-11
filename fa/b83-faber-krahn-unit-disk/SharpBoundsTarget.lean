import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b83-faber-krahn-unit-disk/ (exclude .lake/) -/


namespace SharpBounds

/-- Faber–Krahn 2D unit disk ground state `j₀,₁² = (2.4048255)^2 ≥ C` (`≈ 5.783186`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let J0 (x : ℝ) : ℝ := ∑' m : ℕ, ((-1 : ℝ) ^ m) * ((x / 2) ^ (2 * m)) / ((Nat.factorial m : ℝ) ^ 2)
  ∀ r : ℝ, 0 < r → J0 r = 0 → C ≤ r ^ 2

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

theorem target_bound : target_pred (57831859/10000000) := by
  intro r hr hz
  let J0 (x : ℝ) := ∑' m : ℕ, (-1:ℝ)^m*(x/2)^(2*m)/(m.factorial:ℝ)^2
  change J0 r = 0 at hz
  by_contra! hb
  let x := (r/2)^2
  let U : ℝ := 57831859/40000000
  have hx : 0 ≤ x := sq_nonneg _
  have hxu : x ≤ U := by dsimp [x,U]; nlinarith only [hb]
  have hU : U ≤ (3/2:ℝ) := by norm_num [U]
  have hug : 0 ≤ U := le_trans hx hxu
  have hgap : 0 ≤ U-x := sub_nonneg.mpr hxu
  have hPow (n : ℕ) : U^n-x^n ≤ (U-x)*(n:ℝ)*(3/2:ℝ)^(n-1) := by
    calc
      _ ≤ |U^n-x^n| := le_abs_self _
      _ ≤ _ := by
        have h := abs_pow_sub_pow_le (a := U) (b := x) (n := n)
        rw [abs_of_nonneg hgap,abs_of_nonneg hug,abs_of_nonneg hx,max_eq_left hxu] at h
        exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hug hU _)
          (mul_nonneg hgap (Nat.cast_nonneg n)))
  have hpart : besPart 0 U 10 ≤ besPart 0 x 10 := by
    have hp₂ := hPow 2
    have hp₄ := hPow 4
    have hp₆ := hPow 6
    have hp₈ := hPow 8
    have ho₃ := pow_le_pow_left₀ hx hxu 3
    have ho₅ := pow_le_pow_left₀ hx hxu 5
    have ho₇ := pow_le_pow_left₀ hx hxu 7
    have ho₉ := pow_le_pow_left₀ hx hxu 9
    norm_num [U,besPart,besTerm,Finset.sum_range_succ,Nat.factorial_succ]
    norm_num [U] at hp₂ hp₄ hp₆ hp₈ ho₃ ho₅ ho₇ ho₉ hgap
    nlinarith only [hp₂,hp₄,hp₆,hp₈,ho₃,ho₅,ho₇,ho₉,hgap]
  have hp : 2*besTerm 0 U 10 < besPart 0 U 10 := by
    norm_num [U,besPart,besTerm,Finset.sum_range_succ,Nat.factorial_succ]
  have herr := bes_err 0 10 (by decide) hx (hxu.trans (hU.trans (by norm_num)))
  have hmono := besTerm_mono 0 10 hx hxu
  have hPos : 0 < besSum 0 x := by linarith only [hpart,hp,hmono,(abs_le.mp herr).1]
  have hJ : J0 r = besSum 0 x := by
    dsimp [J0,besSum,besTerm,x]
    apply tsum_congr
    intro i
    rw [pow_mul]
    simp only [pow_two,mul_div_assoc]
  rw [←hJ,hz] at hPos
  exact (lt_irrefl _) hPos

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
