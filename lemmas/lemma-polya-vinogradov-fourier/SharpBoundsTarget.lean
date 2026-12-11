import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-polya-vinogradov-fourier/ -/



namespace CrowdSharp.Lemmas

/-- Explicit Fourier completion of a Dirichlet character sum via the Gauss sum. -/
def polya_vinogradov_fourier_spec : Prop :=
  ∀ (q : ℕ) [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q) (M N : ℕ),
    χ.IsPrimitive →
    ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ ≤
      Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1)

private theorem pv_root_norm {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖ZMod.stdAddChar a - 1‖ = 2 * Real.sin (Real.pi * ((a.val : ℝ)/q)) := by
  let θ : ℝ := Real.pi*((a.val:ℝ)/q)
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hval : (a.val:ℝ) ≤ q := Nat.cast_le.mpr (ZMod.val_lt a).le
  have hθ₀ : 0 ≤ θ := mul_nonneg Real.pi_pos.le (div_nonneg (Nat.cast_nonneg _) hq.le)
  have hθ₁ : θ ≤ Real.pi :=
    mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hq).2 hval)
  have hχ : ‖ZMod.stdAddChar a‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hreal : (ZMod.stdAddChar a).re = Real.cos (2*θ) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp]
    convert Complex.exp_ofReal_mul_I_re (2*θ) using 2 <;> simp only [θ] <;> ring
  have hs := Complex.norm_sub_one_sq_eq_of_norm_eq_one hχ
  rw [hreal,Real.cos_two_mul_eq_one_sub] at hs
  have he : ‖ZMod.stdAddChar a - 1‖^2 = (2*Real.sin θ)^2 := by linarith
  rw [sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ hθ₁))] at he
  exact he

private theorem pv_geom_norm {q : ℕ} [NeZero q] (a : ZMod q) (ha : a ≠ 0) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M+N), ZMod.stdAddChar (a * (n : ZMod q))‖ ≤
      (q:ℝ)/2 * ((a.val:ℝ)⁻¹ + ((q:ℝ)-a.val)⁻¹) := by
  let z := ZMod.stdAddChar a
  have hz : ‖z‖ = 1 := Circle.norm_coe (ZMod.toCircle a)
  have hpow (n : ℕ) : ZMod.stdAddChar (a*(n:ZMod q)) = z^n := by
    rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [hpow]
  let S := ∑ n ∈ Finset.Ioc M (M+N), z^n
  have hgeom (k : ℕ) :
      (∑ n ∈ Finset.Ioc M (M+k), z^n)*(z-1) = z^(M+k+1)-z^(M+1) := by
    induction k with
    | zero => simp only [Nat.add_zero, Finset.Ioc_self, Finset.sum_empty, zero_mul, sub_self]
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_Ioc_succ_top (by omega), add_mul, ih, pow_succ z (M+k+1)]
      ring
  have hprod : ‖S‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul, show S*(z-1) = _ from hgeom N]
    exact (norm_sub_le _ _).trans (by simp only [norm_pow,hz,one_pow]; norm_num)
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : (0:ℝ) < a.val := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h)))
  have hv : (a.val : ℝ) < q := Nat.cast_lt.mpr (ZMod.val_lt a)
  have hw : 0 < (q:ℝ) - a.val := sub_pos.mpr hv
  let x := (a.val:ℝ)/q
  have hx₀ : 0 < x := div_pos hu hp
  have hx₁ : x < 1 := (div_lt_one hp).mpr hv
  have hSin : ‖z-1‖ = 2 * Real.sin (Real.pi*x) := pv_root_norm a
  by_cases hh : x ≤ 1/2
  · have hs : 2/Real.pi*(Real.pi*x) ≤ Real.sin (Real.pi*x) :=
      Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx₀.le) (by nlinarith only [hh, Real.pi_pos])
    have hs' : 4*x ≤ ‖z-1‖ := by
      rw [hSin]
      have hscale : 2/Real.pi*(Real.pi*x) = 2*x := by field_simp [Real.pi_ne_zero]
      rw [hscale] at hs
      linarith
    have hsmall : ‖S‖ ≤ (q:ℝ)/2*(a.val:ℝ)⁻¹ := by
      have h := (mul_le_mul_of_nonneg_left hs' (norm_nonneg S)).trans hprod
      have hpos : 0 < 4*x := mul_pos (by norm_num) hx₀
      apply le_of_mul_le_mul_right _ hpos
      convert h using 1
      dsimp [x]
      field_simp [ne_of_gt hp,ne_of_gt hu]
      <;> ring
    exact hsmall.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (inv_nonneg.mpr hw.le)) (by positivity))
  · have hx : 0 ≤ 1-x := sub_nonneg.mpr hx₁.le
    have hx' : 1-x ≤ 1/2 := by linarith
    have hs : 2/Real.pi*(Real.pi*(1-x)) ≤ Real.sin (Real.pi*(1-x)) :=
      Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx) (by nlinarith only [hx', Real.pi_pos])
    have hs' : 4*(1-x) ≤ ‖z-1‖ := by
      have harg : Real.pi*(1-x) = Real.pi - Real.pi*x := by ring
      have hscale : 2/Real.pi*(Real.pi*(1-x)) = 2*(1-x) := by field_simp [Real.pi_ne_zero]
      rw [harg, Real.sin_pi_sub] at hs
      rw [←harg, hscale] at hs
      rw [hSin]
      linarith
    have hsmall : ‖S‖ ≤ (q:ℝ)/2*((q:ℝ)-a.val)⁻¹ := by
      have h := (mul_le_mul_of_nonneg_left hs' (norm_nonneg S)).trans hprod
      have hpos : 0 < 4*(1-x) := mul_pos (by norm_num) (sub_pos.mpr hx₁)
      apply le_of_mul_le_mul_right _ hpos
      convert h using 1
      dsimp [x]
      field_simp [ne_of_gt hp,ne_of_gt hw]
      <;> ring
    exact hsmall.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (inv_nonneg.mpr hu.le)) (by positivity))

private theorem pv_harmonic {q : ℕ} [NeZero q] :
    (∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, (a.val:ℝ)⁻¹) ≤ 1+Real.log q := by
  have hEq : (∑ a ∈ (Finset.univ : Finset (ZMod q)).erase 0, (a.val:ℝ)⁻¹) =
      (harmonic (q-1):ℝ) := by
    rw [harmonic, Rat.cast_sum]
    refine Finset.sum_bij (fun a _ => a.val-1) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' : a.val ≠ 0 := fun h => (Finset.ne_of_mem_erase ha) ((ZMod.val_eq_zero a).mp h)
      exact Finset.mem_range.mpr (by have := ZMod.val_lt a; omega)
    · intro a ha b hb h
      have ha' : a.val ≠ 0 := fun h => (Finset.ne_of_mem_erase ha) ((ZMod.val_eq_zero a).mp h)
      have hb' : b.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hb) ((ZMod.val_eq_zero b).mp h)
      exact ZMod.val_injective q (by omega)
    · intro j hj
      have h : j+1 < q := by have := Finset.mem_range.mp hj; omega
      have hv : ((j+1 : ℕ) : ZMod q).val = j+1 := ZMod.val_natCast_of_lt h
      refine ⟨((j+1 : ℕ) : ZMod q), Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩, by rw [hv]; omega⟩
      intro hzero
      rw [hzero,ZMod.val_zero] at hv
      omega
    · intro a ha
      have ha' : a.val ≠ 0 := fun h => (Finset.ne_of_mem_erase ha) ((ZMod.val_eq_zero a).mp h)
      rw [Rat.cast_inv,Rat.cast_natCast,show a.val-1+1=a.val by omega]
  rw [hEq]
  by_cases hsmall : q-1 = 0
  · rw [hsmall,harmonic_zero, Rat.cast_zero]
    have : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by have := NeZero.pos q; omega))
    linarith
  have hlog : Real.log ((q-1 : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsmall)) (Nat.cast_le.mpr (Nat.sub_le _ _))
  exact (harmonic_le_one_add_log (q-1)).trans (by linarith)

theorem target_lemma : polya_vinogradov_fourier_spec := by
  intro q _ hq χ M N hprim
  classical
  letI : Fact (1 < q) := ⟨hq⟩
  let D (a : ZMod q) := ZMod.dft (χ : ZMod q → ℂ) a
  let S := Finset.Ioc M (M+N)
  let Z := (Finset.univ : Finset (ZMod q)).erase 0
  let V (a : ZMod q) := ∑ n ∈ S, ZMod.stdAddChar (a * (n : ZMod q))
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hD (a : ZMod q) : ‖D a‖ ≤ Real.sqrt q := by
    dsimp only [D]
    rw [hprim.fourierTransform_eq_inv_mul_gaussSum, norm_mul, χ.norm_gaussSum_stdAddChar hprim]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ((χ⁻¹).norm_le_one _)
  have hzero : D 0 = 0 := by
    dsimp only [D]
    rw [hprim.fourierTransform_eq_inv_mul_gaussSum, neg_zero, MulChar.map_zero, zero_mul]
  have hinv (n : ℕ) : χ (n : ZMod q) = (q:ℂ)⁻¹ * ∑ a, ZMod.stdAddChar (a*(n:ZMod q))*D a := by
    have h := congr_fun ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply (χ : ZMod q → ℂ)) (n : ZMod q)
    rw [ZMod.invDFT_apply] at h
    exact h.symm
  have hV : (∑ n ∈ S, χ (n : ZMod q)) = (q:ℂ)⁻¹ * ∑ a ∈ Z, V a * D a := by
    simp_rw [hinv]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    simp_rw [← Finset.sum_mul]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q))]
    simp only [hzero,mul_zero,add_zero,Z,V]
  have hValNeg (a : ZMod q) (ha : a ≠ 0) : ((-a).val:ℝ) = (q:ℝ)-a.val := by
    letI : NeZero a := ⟨ha⟩
    rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt a).le]
  have hSym : (∑ a ∈ Z, (((q:ℝ)-a.val)⁻¹)) = ∑ a ∈ Z, (a.val:ℝ)⁻¹ := by
    refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase ha), Finset.mem_univ _⟩
    · intro a ha b hb h
      exact neg_injective h
    · intro a ha
      exact ⟨-a, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.ne_of_mem_erase ha), Finset.mem_univ _⟩, neg_neg a⟩
    · intro a ha
      rw [hValNeg _ (Finset.ne_of_mem_erase ha)]
  change ‖∑ n ∈ S, χ (n : ZMod q)‖ ≤ _
  rw [hV, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q:ℝ)⁻¹ * ∑ a ∈ Z, ‖V a * D a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (inv_nonneg.mpr hp.le)
    _ ≤ (q:ℝ)⁻¹ * ∑ a ∈ Z, ((q:ℝ)/2*((a.val:ℝ)⁻¹+((q:ℝ)-a.val)⁻¹))*Real.sqrt q := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul]
      exact mul_le_mul (pv_geom_norm a (Finset.ne_of_mem_erase ha) M N) (hD a) (norm_nonneg _)
        ((norm_nonneg (V a)).trans (pv_geom_norm a (Finset.ne_of_mem_erase ha) M N))
    _ = Real.sqrt (q:ℝ) * ∑ a ∈ Z, (a.val:ℝ)⁻¹ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hSym]
      field_simp [ne_of_gt hp]
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      rw [add_comm (Real.log (q:ℝ))]
      exact pv_harmonic) (Real.sqrt_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
