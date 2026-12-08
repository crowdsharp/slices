import Lib.LocalGL.Tadic.ChainLemma
import Lib.GaloisRep.LocalGlobal.LocalTranslates
import Lib.Weil.CompactLift.RallisFormula

set_option maxHeartbeats 4000000

/-! Known result: the theta lift to larger rank, the step that reduces even rank to odd rank. Here a
non-zero theta lift in the convergent range from definite U(n) to U(n+s), s > n, replaces endoscopic
transfer. It keeps spherical places, and its Hecke polynomials are twisted and gain the string of a
character of U(1). Source: Blasius, Rogawski, Motives for Hilbert modular forms, Invent. Math. 114
(1993) and Shin, Ann. of Math. 173 (2011) for the idea (endoscopic transfer to odd rank); Harris,
Soudry, Taylor, Invent. Math. 112 (1993) for theta lifts with a varying character.

This file: Nonzero theta lift to larger rank; Hecke polynomials twisted and gaining a string. -/
seal Finset.univ Finset.sum Finset.prod

open AutChar Algebra Filter Fintype G Gf Matrix Polynomial Set Space Valued

attribute [local simp] onHom_snd stdLattice.mem_stdLattice mul_mem projOn_finHeisOp
  dataInner_finHeisOp finHeisOp_finHeisOp add_mem_cancel_right
  ite_mem mem_integralBox sum_mem matToVec

set_option maxHeartbeats 8000000 in
/-- Theta lift: for f ≠ 0 of rank n ≥ 1, weight (κ, e), s > n, b unramified of weight c ≤ e,
some F ≠ 0 of weight κ' on I_{n+s} is spherical where f is; its rescaled Hecke polynomial is
P·∏_{l<s}(X − θ_l(ϖ)), with θ_l given by `AutChar.HasWeight.toAlgebraic`.

Known result: Theta lift to larger rank, the step that reduces even rank to odd rank. -/
lemma exists_theta_lift_heckePoly {E n} [Field E] [CMType E] [WeilData E] [Fintype n] [Nonempty n]
  {κ κ' e s c}
  {b : AutChar E} (hb : b.HasWeight c 1) (hc : c ≤ e) (hκ : κ' = fun v h ↦ ite (h < card n) (κ v h)
  (ite (h = card n) (e v - c v).toNat 0)) (f : AlgForm n κ e) (h₀ : f.1 ≠ 0) (hs : card n < s) : ∃ F
  ∈ (stdSpace E (Fin (card n + s))).forms (κ', 0), F ≠ 0 ∧ ∀ {w}, f.1 ∈ sphericalAt
  (rightRegular ℂ ..) w → F ∈ sphericalAt (rightRegular ℂ ..) w ∧ ∀ {hw P}, HasHeckePolyAt f.1 w hw
  P → ∃ Q, HasHeckePolyAt F w hw Q ∧ Q.scaleRoots (heckeCoeff (hb.toAlgebraic s s).1.1 ∅ w) =
  P * ∏ l : Fin s, (X - C (heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).1.1 ∅ w)) := by
  let W := stdSpace E (Fin (card n + s))
  let H : OpenSubgroup _ := ⟨rightStab f.1, f.2.1⟩
  obtain ⟨⟨x, _, _, ρ, _⟩, ⟨B, o, h₂⟩, N, _, h₃⟩ :=
    @exists_integral_isotropic_frame E n (Fin (card n + s)) _ _ _ _ _ (by simp; lia),
    exists_inf_trivialOn_le H.2, exists_principalLevel_subset H.mem_nhds_one
  let z := (N : E)⁻¹ • idem (SetLike.coe B).conjClosure
  -- a sharp datum for a level inside the stabiliser `H` of `f`, off the poles of `z`
  have ⟨_, _, _, L⟩ : ∃ F J c,
    IsSharp (S := stdSpace E n) (T := W) b {w | 1 < v (z w)} F (H.1 ⊓ J) c := by
    refine ⟨_, (MulAction.stabilizer ..).comap ((pairWeil (stdSpace ..) W ..).comp (.prod (.inr ..)
      1)).toHomUnits, _, by simp,
      finHeisOp_mem_finitePart (matToVec (z • x)) vacElem_mem_finitePart, fun A _ a ↦ by
      simp [← mul_assoc, *, (@idem_mul_mem_Ô _ _ _ A.conjClosure z).2 (by
      rintro _ (h | h) <;> simpa [← v_star_apply, z] using a.le_compl_left h)],
      fun g c ↦ .symm (ite_eq_iff'.2 ⟨(congrArg _ ·.1.2.symm), fun r ↦ ?_⟩), rfl, by tauto⟩
    set D := g⁻¹.1.1 - 1 with ← e; simp [sub_eq_iff_eq_add] at e
    erw [weilMatrixCoeff, pairWeil_apply, onHom_fin, omega_finHeisOp, omega_vacElem,
      ← dataInner_finHeisOp _ (-matToVec (z • x))]; simp
    erw [← projOn_vacElem, dataInner_projOn, map_projOn_eq_const _ (projOn _ ⊤ ∘L finHeisOp .. ∘L
      _), map_zero] <;> simp [rep_apply_apply]; intro u _ q; have q p := q (ρ p)
    simp [*, mulVec_eq_sum, sum_prod_type, mul_add, ← add_assoc] at q
    have hu : ∀ i j, u (i, j) ∈ Ô E := by assumption
    have qInt (p j : n) :
        z * D p j + ((∑ a, u (ρ p, a) * D a j) + u (ρ p, j)) ∈ Ô E := by
      simpa only [Set.conjClosure, Set.univ_union, idem_univ, one_mul, add_assoc] using q p j
    have K (i j : n) : D i j ∈ Ô E := by
      apply mem_Ô.2
      intro w
      obtain ⟨p, hp⟩ := Finite.exists_max (fun a : n ↦ v (D a j w))
      refine (hp i).trans (not_lt.mp ?_)
      intro hLarge
      have hz : 1 < v (z w) := by
        by_contra! hSmall
        have hx := (mem_localLevel.mp c w (not_lt.mpr hSmall)).isIntMatrix_inv p j
        have hx' : v (g⁻¹.1.1 p j w) ≤ 1 := hx
        have hOne : (1 : Matrix n n (𝔸f E)) p j ∈ Ô E := IsIntMatrix.one p j
        exact hLarge.not_ge (v.map_sub_le hx' (mem_Ô.1 hOne w))
      have hRest : v (((∑ a, u (ρ p, a) * D a j) + u (ρ p, j)) w) ≤ v (D p j w) := by
        apply (v.comap (evalAt w)).map_add_le
        · apply (v.comap (evalAt w)).map_sum_le
          intro a _
          change v (u (ρ p, a) w * D a j w) ≤ v (D p j w)
          rw [map_mul]
          exact mul_le_of_le_one_of_le (mem_Ô.1 (hu (ρ p) a) w) (hp a)
        · exact (mem_Ô.1 (hu (ρ p) j) w).trans hLarge.le
      let R := (∑ a, u (ρ p, a) * D a j) + u (ρ p, j)
      have hQ : v ((z * D p j + R) w) ≤ v (D p j w) :=
        (mem_Ô.1 (qInt p j) w).trans hLarge.le
      have hProd : v (((z * D p j + R) - R) w) ≤ v (D p j w) :=
        (v.comap (evalAt w)).map_sub_le (x := z * D p j + R) (y := R) hQ hRest
      rw [add_sub_cancel_right] at hProd
      change v (z w * D p j w) ≤ v (D p j w) at hProd
      rw [map_mul] at hProd
      exact (lt_mul_of_one_lt_left (zero_lt_one.trans hLarge) hz).not_ge hProd
    have hzD (p j : n) : z * D p j ∈ Ô E := by
      have hSum : (∑ a, u (ρ p, a) * D a j) ∈ Ô E :=
        sum_mem fun a _ ↦ mul_mem (hu (ρ p) a) (K a j)
      exact (add_mem_cancel_right (add_mem hSum (hu (ρ p) j))).mp (qInt p j)
    have k : g ∈ Kf E n := by
      apply inv_mem_iff.mp
      apply mem_Kf.2
      intro i j
      have he' : g⁻¹.1.1 = D + 1 := by
        change g⁻¹.1.1 = g⁻¹.1.1 - 1 + 1
        exact (sub_add_cancel _ _).symm
      change g⁻¹.1.1 i j ∈ Ô E
      rw [he']
      exact add_mem (K i j) (IsIntMatrix.one i j)
    exfalso
    apply r
    refine ⟨⟨?_, ?_⟩, k⟩
    · have hOn := h₃ ⟨componentOn_mem_Kf (inv_mem k), (⟨_, hzD · ·, by
        erw [← smul_def (N : E)]
        simp [z, *, componentOn, U.cutAt, cutGL, sub_smul]
        rfl⟩)⟩
      exact (mul_mem_cancel_left hOn).1 (h₂ (by simp_all [componentOn_mem_Kf]))
    · let Y := (stdSpace E n).hom W
      let mid : 𝒮 Y := Y.finHeisOp (matToVec (z • x))
        (Y.finHeisOp (matToVec (x * z • D)) Y.vacElem)
      refine (pairWeil_apply ..).trans (Eq.trans (b := mid) ?_ ?_)
      · dsimp only [mid, Y]
        erw [omega_finHeisOp, ← map_smul, kronecker_mulVec_eq_matToVec, ← pairWeil_apply,
          pairWeil_eq_smul_of_projOn_eq ⊤] <;>
          simp [hb.apply_det_eq_one, *, x.mul_add, Dᴴ.mul_assoc, ↓vecToMat_matToVec, add_comm]
      · exact congrArg (Y.finHeisOp (matToVec (z • x))) (finHeisOp_vacElem (y := matToVec (x * z • D)) fun _ ↦ sum_mem (by simp [*]))
  obtain ⟨⟨_, h⟩, g⟩ := Exists.intro _ (isHCParam_hcParameter n κ e),
    isHCParam_hcParameter (Fin (card n + s)) κ' 0
  have p := ((IsHCParam.paramsCorrespond_iff (eb :=
    c) (by delta IsHCParam hcParameter diagramWeight at *; convert h <;> grind
    [Pi.le_def]) ⟨by grind [card_fin], by simp [hs.pos], rfl⟩).2 g).isEdge_jointHarmonic
  obtain ⟨A, y, rfl⟩ := (p.isArrow 1 b L.mem_finitePart).1, (toAlgForm (stdSpace ..) h).surjective f
  refine have Z z := h₀ (by simp [((rallis_inner_product_euler p (by simp; omega)).choose_spec.2 1 b
      L y fun _ ↦ (by simp [← ofAlgForm_toAlgForm h, algFormCoeff, ·.1 _])).1 (by aesop)]); ⟨_,
      (toAlgForm _ g _).2, Z, fun {w}
      W ↦ have K := L.vacuum_off {w} _ (by simp [z, smul_def, o w (by simpa [funext_iff, LE.le,
        H] using W)]); ⟨fun k ↦ congr($(toAlgForm_formRep ..).1).symm.trans (by
    rw [A.formRep_formLift 1, pairWeil_eq_smul_of_projOn_eq _ K] <;> simp),
        fun ⟨_, r, e, u⟩ ↦ have G := (isSphericalWith_toAlgForm_iff ..).2 (isSphericalWith_formLift
          (card_fin _) (by simp [CharUnramifiedAt]) (hb.charUnramifiedAt rfl rfl) ‹_› K A
          ((isSphericalWith_toAlgForm_iff ..).1 (isSphericalWith_of_heckeSplit W
          u))); have a := (exists_heckeSplit_eq_smul ..).choose_spec _ G; (fun K ↦
            ⟨_, K, eq_of_infinite_eval_eq _ _ (infinite_of_finite_compl
            ((eventually_cofinite_ne 0).mono fun x z ↦ ?_))⟩) ⟨G.1, _, rfl, a⟩⟩⟩
  let H := heckeCoeff (hb.toAlgebraic s s).1.1 ∅ w
  have hH : H ≠ 0 := by simp [H, heckeCoeff]
  have hq : ((Real.sqrt (w.q : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast w.one_lt_q.pos)).ne'
  have hCoeff : (w.q : ℂ) ^ s * frobValue 1 n w /
      b.frobValue (Fin (card n + s)) w = H⁻¹ := by
    simp [H, frobValue, HasWeight.toAlgebraic, w.q_eq_sqrt_sq, HeckeChar.atUnif,
      heckeCoeff, AutChar.spaceChar, pow_add, pow_mul, hq, _root_.zpow_neg, field]
    field_simp
    have hPow : ∀ (a : ℂ), a ≠ 0 → a ^ (s * 2) * a ^ (-(s : ℤ)) = a ^ s := by
      intro a ha
      rw [_root_.zpow_neg, zpow_natCast, pow_mul, pow_two]
      field_simp
    first | exact hPow _ hq | ring_nf; exact hPow _ hq
  have hRoot (j : Fin s) :
      heckeCoeff (hb.toAlgebraic (card n + s) (s - j)).1.1 ∅ w =
        H * (w.q : ℂ) ^ (j : ℕ) * frobValue 1 n w := by
    simp [H, frobValue, HasWeight.toAlgebraic, w.q_eq_sqrt_sq, HeckeChar.atUnif,
      heckeCoeff, AutChar.spaceChar, pow_add, pow_mul, hq, zpow_add₀, field]
    rw [show (card n : ℤ) + s - 2 * ((s : ℤ) - (j : ℕ)) =
      -(s : ℤ) + ((j : ℕ) * 2 : ℕ) + (card n : ℤ) by push_cast; ring]
    simp [hq, zpow_add₀, pow_mul]
    ring_nf
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    rw [show ((j : ℕ) : ℤ) * 2 = (↑((j : ℕ) * 2) : ℤ) by norm_cast, zpow_natCast]
    ac_rfl
  rw [e, eval_mul, eval_heckePoly, ← mul_div_cancel₀ x, scaleRoots_eval_mul, (K.isMonicOfDegree
    Z).1, eval_heckePoly, ← mul_assoc, ← mul_pow,
    ((smul_left_inj Z).1 ((isSphericalWith_of_heckeSplit G.1 a).2 _ ▸ G.2 _ :)).trans (mul_comm ..),
    eval_prod, card_fin, pow_add, ← Fin.prod_const s, trivialHecke, mul_mul_mul_comm,
    Finset.prod_range, ← Finset.prod_mul_distrib]
  · change _ * (∏ j : Fin s, H * (x / H) *
        (1 - (w.q : ℂ) ^ (j : ℕ) * (frobValue 1 n w * (x / H)⁻¹))) =
      _ * ∏ j : Fin s, (X - C (heckeCoeff
        (hb.toAlgebraic (card n + s) (s - j)).1.1 ∅ w)).eval (H * (x / H))
    rw [hCoeff, _root_.mul_inv_rev, mul_comm (x / H)⁻¹ H⁻¹]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [eval_sub, eval_X, eval_C, hRoot j]
    field_simp [hH, z]
  all_goals first | exact div_ne_zero z hH | exact hH | exact z
