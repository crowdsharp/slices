import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B15SUnitMahlerHeightGapBound (k : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B15SUnitMahlerHeightGapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b15-s-unit-mahler-height-gap/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Amoroso-David (1999) higher-dimensional Dobrowolski height
    lower bound log-exponent `k` on `𝔾_m^n`: `ĥ(P) ≥ c(n) / (D^(1/n) * (log D)^k)` (`k = 3`). -/
def B15SUnitMahlerHeightGapBound (k : ℝ) : Prop :=
  0 ≤ k ∧
  ∀ P : Polynomial ℤ, P.Monic → Irreducible P → 2 ≤ P.natDegree → P.coeff 0 ≠ 0 →
    (∃ z : ℂ, Polynomial.aeval z P = 0 ∧ ¬ IsOfFinOrder z) →
      ∃ c : ℝ, 0 < c ∧
        c / ((P.natDegree : ℝ) * (Real.log (max 3 (P.natDegree : ℝ))) ^ k) ≤
          Real.log ((Polynomial.map (Int.castRingHom ℂ) P).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod

set_option maxHeartbeats 1600000 in
private theorem mapIntRoot {K : Type*} [Field K] (P : Polynomial ℤ) (hP : P.Monic)
    (f : K →+* ℂ) (x : K) (h : Polynomial.aeval x P = 0) :
    f x ∈ (P.map (Int.castRingHom ℂ)).roots := by
  have e : f (P.eval₂ (Int.castRingHom K) x) = f 0 := congrArg f h
  rw [Polynomial.ringHom_eval₂_intCastRingHom, map_zero] at e
  have hP' : P.map (Int.castRingHom ℂ) ≠ 0 := (hP.map (Int.castRingHom ℂ)).ne_zero
  have hz : Polynomial.IsRoot (P.map (Int.castRingHom ℂ)) (f x) :=
    (Polynomial.eval_map (Int.castRingHom ℂ) (f x)).trans e
  exact (Polynomial.mem_roots hP').2 hz

theorem target_bound : B15SUnitMahlerHeightGapBound (3) := by
  refine ⟨by norm_num, ?_⟩
  intro P hP _ hdeg hP0 hz
  obtain ⟨z,hz,horder⟩ := hz
  let S := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let x : S := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hzint : IsIntegral ℤ z := ⟨P,hP,hz⟩
  let : FiniteDimensional ℚ S :=
    IntermediateField.adjoin.finiteDimensional (hzint.tower_top : IsIntegral ℚ z)
  let : NumberField S := ⟨⟩
  have hxval : S.val x = z := rfl
  have hxzero : Polynomial.aeval x P = 0 := by
    apply S.val.injective
    rw [map_zero]
    simp only [Polynomial.aeval_def, algebraMap_int_eq,
      Polynomial.ringHom_eval₂_intCastRingHom]
    change P.eval₂ (Int.castRingHom ℂ) z = 0
    exact hz
  have hxint : IsIntegral ℤ x := ⟨P,hP,hxzero⟩
  have hz0 : z ≠ 0 := by
    intro e
    apply hP0
    have hcoeff : algebraMap ℤ ℂ (P.coeff 0) = 0 :=
      (Polynomial.coeff_zero_eq_aeval_zero' P).trans (e ▸ hz)
    exact Int.cast_injective (hcoeff.trans (map_zero (algebraMap ℤ ℂ)).symm)
  have hx0 : x ≠ 0 := by
    intro hx
    exact hz0 (hxval.symm.trans ((congrArg S.val hx).trans (map_zero S.val)))
  let R := (Polynomial.map (Int.castRingHom ℂ) P).roots
  have hroot (f : S →+* ℂ) : f x ∈ R := by
    exact mapIntRoot P hP f x hxzero
  obtain ⟨f,hf⟩ : ∃ f : S →+* ℂ, 1 < ‖f x‖ := by
    by_contra hh
    have hall (f : S →+* ℂ) : ‖f x‖ ≤ 1 := le_of_not_gt (fun hf => hh ⟨f,hf⟩)
    obtain ⟨n,hn,hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one S ℂ hx0 hxint hall
    exact horder (isOfFinOrder_iff_pow_eq_one.2
      ⟨n,hn,by
        have h := congrArg S.val hpow
        rw [map_pow,map_one,hxval] at h
        exact h⟩)
  let M := (R.map (fun w : ℂ => max (1:ℝ) ‖w‖)).prod
  have hM : 1 < M := by
    apply hf.trans_le
    apply (le_max_right (1:ℝ) ‖f x‖).trans
    let g : ℂ → ℝ := fun w => max 1 ‖w‖
    have hdecomp := Multiset.cons_erase (hroot f)
    have hrest : 1 ≤ ((R.erase (f x)).map g).prod :=
      Multiset.one_le_prod_map (fun w _ => le_max_left _ _)
    calc
      _ = g (f x) * 1 := (mul_one _).symm
      _ ≤ g (f x) * _ := mul_le_mul_of_nonneg_left hrest (le_trans zero_le_one (le_max_left _ _))
      _ = M := by
        change _ = (R.map g).prod
        rw [← Multiset.prod_cons, ← Multiset.map_cons, hdecomp]
  let D := (P.natDegree : ℝ) * (Real.log (max 3 (P.natDegree : ℝ)))^(3:ℝ)
  have hD : 0 < D := mul_pos
    (Nat.cast_pos.mpr (by omega)) 
    (Real.rpow_pos_of_pos (Real.log_pos ((show (1:ℝ) < 3 by norm_num).trans_le
      (le_max_left _ _))) _)
  refine ⟨Real.log M * D, mul_pos (Real.log_pos hM) hD, ?_⟩
  change Real.log M * D / D ≤ Real.log M
  rw [mul_div_cancel_right₀ _ hD.ne']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
