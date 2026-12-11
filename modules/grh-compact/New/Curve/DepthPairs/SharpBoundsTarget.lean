import New.Data.Weights
import New.Curve.LiveSum

/-! Part of: Some jet is no more divisible than predicted (see New.Rows.GluedFormTheta).

This file: Choice of admissible pairs and numerical bound against the predicted valuation F(p).
Pairs construction: Frobenius couplings force a large coefficient on six copies. -/

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

open Nat Finset Parameters Real
variable {P} (D : Data P) {p : ℕ}

/-- Admissible pairing data, with σ* = −p^{i_σ}σ: y_σ ≠ 0 forces i_σ odd and (p/d) = −1; if y_σ,
y_t ≠ 0, j ≤ i_σ odd, −p^j t = σ*, then (t,j) = (σ,i_σ); p^{i_t}y_t + ∑_{σ* = t} y_σ ≤ n_t. -/
def IsFrobPacking {s} (p : ℕ) (n i y : P.Φ s → ℕ) := let pr j σ := P.placeOfInt s (-p ^ j) * σ
  (∀ σ, y σ ≠ 0 → Odd (i σ) ∧ chiK P.d p = -1) ∧ (∀ σ t, ∀ j < i σ, y σ ≠ 0 → y t ≠ 0 → Odd j
           → pr j t ≠ pr (i σ) σ) ∧ ∀ t, p ^ i t * y t + ∑ σ with pr (i σ) σ = t, y σ ≤ n t

lemma Data.ne_d_of_placeClass_eq {e σ} (h : P.placeClass ⟨_, rfl⟩ (D.placeOfInt (-p ^ e) * σ) =
  P.placeClass ⟨_, rfl⟩ σ) : p ≠ P.d :=
  (pow_d_ne_neg_one e <| by simpa [·, Units.ext_iff, placeClass_placeOfInt, neg_eq_iff_eq_neg,
  (P.coprime_N₁_d 0).coprime_mul_right.symm.cast.pow_left.neg_left] using h)

lemma Data.summable_localAsk [Fact p.Prime] (h : chiK P.d p ≠ 1) y σ : Summable fun e ↦
  ite (0 < e ∧ (Odd e ∨ p = P.d)) (y / p ^ e - D.nominalWeight (D.placeOfInt (-p ^ e) * σ))⁺ 0 :=
  (hasSum_live_inv_pow h y).summable.norm.of_norm_bounded (by grind [posPart_def,
  nominalWeight_nonneg, norm_eq_abs])

/-- The square of ∏_{i=1}^{c} (l + i), where c = ⌈60b/k⌉ and l = max(n_s − c, 0). -/
noncomputable def Data.depthLossInt n := let c := ⌈60 * D.b / D.k⌉₊; (n - c + 1).ascFactorial c ^ 2

/-- Let w(σ) ≤ n_σ ≤ w(σ) + x^42, p prime, (p/d) ≠ 1, L = F(p) + ∑v_p(`Data.depthLossInt`). Some i,
y, admissible (`IsFrobPacking`, partners −p^jσ, y = 0 unless p is inert), have (p/d) = −1, i = 1,
∑(v_p(n_σ!) − y_σ) ≤ L, or else ∑((1/(p−1) − ρ_p)n_σ + 4b₂ − y_σ) ≤ L. -/
lemma Data.exists_isFrobPacking {n : _ → ℕ} (hn : ∀ σ, D.nominalWeight σ ≤ n σ ∧ n σ ≤
  D.nominalWeight σ + D.x ^ 42) (hp : p.Prime) (h : chiK P.d p ≠ 1) : ∃ i y,
  IsFrobPacking p n i y ∧ let L := D.forcedPart p + ∑ s, (padicValNat p (D.depthLossInt (n s)) : ℝ)
  chiK P.d p = -1 ∧ i = 1 ∧ ∑ s, (padicValNat p (n s)! - y s : ℝ) ≤ L ∨
               ∑ s, ((1 / (p - 1) - nonsplitWeight P.d p) * n s + D.b₂ * 4 - y s) ≤ L := by
  have hx : (10000 : ℝ) ≤ D.logX := by
    linarith only [(Data.c_ge (P := P)).1, D.scale.1, D.scale.2.1]
  have haL : Data.HasLogBound D false D.a (D.logB + D.logX + ite false 1 0) := inferInstance
  have ha : Real.exp (D.logB + D.logX) ≤ (D.a : ℝ) := by simpa using haL.out
  have hB : D.x ^ 42 + 1 ≤ (D.a : ℝ) / D.x₁ := by
    have h₁ : 1 ≤ Real.exp (42 * D.logX) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith only [hx])
    have h₂ : (2 : ℝ) ≤ Real.exp D.logX := by linarith only [hx, Real.add_one_le_exp D.logX]
    calc
      _ ≤ 2 * Real.exp (42 * D.logX) := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith only [h₁]
      _ ≤ Real.exp D.logX * Real.exp (42 * D.logX) :=
        mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
      _ ≤ _ := by
        apply (le_div_iff₀ (Real.exp_pos D.logX₁)).2
        rw [← Real.exp_add, ← Real.exp_add]
        exact (Real.exp_le_exp.2 (by
          linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])).trans ha
  have hD' : P.d ≤ D.k := by
    have hC := (Data.c_ge (P := P)).1
    have hD : (P.d : ℝ) ≤ D.logX := by
      linarith only [(Data.c_ge (P := P)).2.2.1, hC, D.scale.1, D.scale.2.1]
    have hK : (100 : ℝ) * D.m ≤ D.k := by exact_mod_cast D.hundred_mul_m_le_k
    have hM := D.m_mem.1
    have hEM := Real.add_one_le_exp (D.logX / 2)
    exact_mod_cast (show (P.d : ℝ) ≤ D.k by linarith only [hD, hK, hM, hEM, hx])
  rcases P.thirteen_le_of_chiK_ne_one hp h, Fact.mk hp
  obtain ⟨hl, v, hk₀⟩ := chiK_cases P.d p, @factorization_le_factorization_of_dvd_right p, D.k_pos
  simp [IsFrobPacking, forcedPart, localAsk, depthLossInt, ← sum_add_distrib,
    factorization_def, padicValNat_def, *] at v hl ⊢
  set c := ⌈(_ : ℝ)⌉₊
  have hc : D.x ^ 42 ≤ c := by
    have hr : (D.r : ℝ) ≤ Real.exp (6 * D.logX) := by
      have h₃ : (3 : ℝ) ≤ Real.exp D.logX := by linarith only [hx, Real.add_one_le_exp D.logX]
      calc
        _ ≤ 3 * Real.exp (5 * D.logX) := D.r_mem.2
        _ ≤ Real.exp D.logX * Real.exp (5 * D.logX) :=
          mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hk : (D.k : ℝ) ≤ Real.exp (6 * D.logX) :=
      (Nat.cast_le.2 D.k_le_r).trans hr
    have hkpos : (0 : ℝ) < D.k := by exact_mod_cast hk₀
    refine ((le_div_iff₀ hkpos).2 ?_).trans (le_ceil _)
    calc
      D.x ^ 42 * (D.k : ℝ) ≤ Real.exp (42 * D.logX) * Real.exp (6 * D.logX) := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ ≤ D.b := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [hx, D.scale.2.2.1, D.scale.2.2.2.1])
      _ ≤ 60 * D.b := le_mul_of_one_le_left (Real.exp_pos D.logB).le (by norm_num)
  have w m := @multiplicity_mul_div_factorial p m _ ▸ multiplicity_factorial_mul _
  by_cases! hk : D.k < p
  · have ⟨_, g⟩ := hl.resolve_left (hk.not_ge <| ·.1 ▸ hD')
    have h0 s : (n s - c) / p ≤ c := by
      grw [← @cast_le ℝ, cast_div_le, sub_le, ← le_ceil, (hn _).2, nominalWeight_add_le, hk]; bound
    use 1, fun s ↦ n (D.placeOfInt (-p) * s) ⊓ (n s - c) / p, ?_,
      .inl ⟨g, rfl, sum_le_sum fun s _ ↦ ?_⟩
    · simp_all [← eq_inv_mul_iff_mul_eq, filter_eq']
      grw [min_le_right, mul_div_le]; grind
    grw [v (factorial_dvd_factorial le_tsub_add), ← factorial_mul_ascFactorial, Nat.multiplicity_mul, w,
      v (by grw [h0, (n s - c).succ.factorial_dvd_ascFactorial]), g,
      ← (D.summable_localAsk h ..).le_tsum 1 (by bound)]
    any_goals positivity
    have hcut : ((n s - c : ℕ) : ℝ) ≤ D.nominalWeight s := by
      by_cases hcn : c ≤ n s
      · rw [Nat.cast_sub hcn]
        linarith only [(hn s).2, hc]
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hcn), Nat.cast_zero]
        exact D.nominalWeight_nonneg s
    have hDiv : (((n s - c) / p : ℕ) : ℝ) ≤ D.nominalWeight s / p :=
      cast_div_le.trans (div_le_div_of_nonneg_right hcut (Nat.cast_nonneg _))
    grind [posPart_def]
  have hk₁ : (D.k : ℝ) ≤ 3 * Real.exp (5 * D.logX) :=
    (Nat.cast_le.2 D.k_le_r).trans D.r_mem.2
  -- A collision among short exponents would force at least two to the power s.
  have hShort : (D.k + 1) * (324 * D.s) < 2 ^ D.s := by
    have hExp₁ : 1 ≤ Real.exp (5 * D.logX) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith only [hx])
    have hExp₂ : 41472 < Real.exp (5 * D.logX) := by
      linarith only [hx, Real.add_one_le_exp (5 * D.logX)]
    have hExpX : D.logX ≤ Real.exp D.logX := by linarith only [Real.add_one_le_exp D.logX]
    have hS : (324 : ℝ) * D.s ≤ 10368 * Real.exp D.logX := by
      linarith only [D.s_le, hExpX]
    have hPow : (2 : ℝ) ^ D.s = (D.m : ℝ) ^ 22 := by
      obtain ⟨m, he, hs⟩ := D.m_pow
      rw [he, hs, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    have hh : ((D.k : ℝ) + 1) * (324 * (D.s : ℝ)) < (2 : ℝ) ^ D.s := by
      calc
        _ ≤ (4 * Real.exp (5 * D.logX)) * (10368 * Real.exp D.logX) :=
          mul_le_mul (by linarith only [hk₁, hExp₁]) hS (by positivity) (by positivity)
        _ = 41472 * (Real.exp (5 * D.logX) * Real.exp D.logX) := by ring
        _ < Real.exp (5 * D.logX) * (Real.exp (5 * D.logX) * Real.exp D.logX) :=
          mul_lt_mul_of_pos_right hExp₂ (by positivity)
        _ = (Real.exp (D.logX / 2)) ^ 22 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          norm_num
          ring
        _ ≤ (D.m : ℝ) ^ 22 := pow_le_pow_left₀ (Real.exp_pos _).le D.m_mem.1 _
        _ = _ := hPow.symm
    exact_mod_cast hh
  have hu e h := Odd.neg_pow h (p : ℤ) ▸ (@placeOfInt_pow P D.s _ e).symm
  have N s := PLift.up fun i j a b c d e f ↦ mt
    (@two_pow_le_of_pow_eq_one (-p) (by lia) i D.s a ∘ by simp [Units.ext_iff, placeClass_placeOfInt
    (isCoprime_N₀_of_not_dvd (h ∘ @chiK_eq_one_of_dvd P p 0 hp)).neg_left]) (by
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    exact ((Nat.mul_le_mul (Nat.add_le_add_right hk 1) (b.le.trans c)).trans_lt hShort).not_ge) (D.three_term i j a b c s d
    (D.placeOfInt (-p) ^ i * s) e (D.placeOfInt (-p) ^ j * s) f (by simp [pow_right_comm]))
  let Q s e := e < D.s ∧ Odd e ∧ p ≠ P.d ∧ s ∈ D.thick ∧ D.placeOfInt (-p) ^ e * s ∈ D.thick
  choose i y hyn hq H using fun s ↦ @by_cases (Exists (Q s)) (∃ i y, p ^ i * y ≤ n s ∧
    (y ≠ 0 → Q s i) ∧ ∀ e, Q s e → e = i ∧ y = n s / p ^ e) (.imp fun e h ↦
      ⟨_, mul_div_le .., (N s).rec (by grind)⟩) (by simp_all)
  refine have hy s s' β hl _ _ _ e := ?_; ⟨i, y, ⟨by grind, hy, fun t ↦ (forall_or_exists_not
    _).elim (sum_eq_zero (M := ℕ) · ▸ hyn t) fun ⟨s, h⟩ ↦ ?_⟩, .inr (sum_le_sum fun s _ ↦ ?_)⟩
  · rw [hu, hu, ← pow_mul_pow_sub _ hl.le, mul_assoc, mul_right_inj] at e <;> cases N s <;> grind
  · specialize hyn s; grw [← le_pow, ← hp.two_le] at hyn; rw [sum_eq_single s, show y t = 0 by
      grind [by simpa [pow_add, mul_assoc] using (N s).1 (i s) (i t + i s)]]
    rify at *; repeat grind [nominalWeight, D.nominalWeight_mem_Icc t, mul_right_inj]
  have hK : (D.k : ℝ) ≤ Real.exp (6 * D.logX) := by
    calc
      _ ≤ 3 * Real.exp (5 * D.logX) := hk₁
      _ ≤ Real.exp D.logX * Real.exp (5 * D.logX) :=
        mul_le_mul_of_nonneg_right (by linarith only [hx, Real.add_one_le_exp D.logX])
          (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hT : (D : Data P).HasLogBound true (towerDeg D.s)
      (11 * D.logX + ite true (Real.log D.logB / 5) 0) := inferInstance
  have hTower : (towerDeg D.s : ℝ) ≤ Real.exp (12 * D.logX) := by
    apply (le_abs_self _).trans (hT.out.trans ?_)
    simp only [ite_true, Real.exp_le_exp]
    linarith only [hx, D.scale.2.1]
  have hTwo : (2 : ℝ) ^ D.s ≤ Real.exp (12 * D.logX) := by
    apply le_trans _ hTower
    change (2 : ℝ) ^ D.s ≤ ((3 ^ (Nat.log 3 D.s + 5) * 2 ^ D.s : ℕ) : ℝ)
    push_cast
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
  have hAUpper : D.HasLogBound true D.a (D.logB + D.logX + ite true 1 0) :=
    inferInstance
  have hbUpper : D.HasLogBound true D.b₂ (D.logB - D.logX₁ + D.logX + ite true 2 0) :=
    inferInstance
  let L := D.logB - D.logX₁ + D.logX + 2
  have haDiv : (D.a : ℝ) / D.x₁ ≤ Real.exp L := by
    apply (div_le_iff₀ (Real.exp_pos D.logX₁)).2
    rw [← Real.exp_add]
    refine (le_abs_self _).trans (hAUpper.out.trans ?_)
    simp only [ite_true, Real.exp_le_exp]
    dsimp [L]
    linarith
  have hbDiv : (D.b₂ : ℝ) ≤ Real.exp L := (le_abs_self _).trans hbUpper.out
  -- Reserve enough of the factorial cutoff for the geometric loss at each low exponent.
  have hθ e (h : e ≤ D.s) : (D.b₂ + D.a / D.x₁) * 2 ≤ c / p / 2 / 2 ^ e := by
    have hKpos : (0 : ℝ) < D.k := by exact_mod_cast hk₀
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hC : (60 * D.b : ℝ) ≤ c * D.k :=
      (div_le_iff₀ hKpos).1 (Nat.le_ceil _)
    have hP : (p : ℝ) ≤ Real.exp (6 * D.logX) := (Nat.cast_le.2 hk).trans hK
    have hE : (2 : ℝ) ^ e ≤ Real.exp (12 * D.logX) :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h).trans hTwo
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ e)).2
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (le_div_iff₀ hpPos).2
    apply (le_of_mul_le_mul_right _ hKpos)
    have hSum : (D.b₂ + D.a / D.x₁ : ℝ) * 2 ≤ 4 * Real.exp L := by
      linarith only [haDiv, hbDiv]
    calc
      _ ≤ (((4 * Real.exp L) * Real.exp (12 * D.logX)) * 2 *
          Real.exp (6 * D.logX)) * Real.exp (6 * D.logX) := by
        exact mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul hSum hE (by positivity)
            (by positivity)) (by positivity)) hP (by positivity) (by positivity))
          hK (by positivity) (by positivity)
      _ = 8 * Real.exp (L + 24 * D.logX) := by
        rw [Real.exp_add L, show (24 * D.logX) = 12 * D.logX + (6 * D.logX + 6 * D.logX) by ring,
          Real.exp_add (12 * D.logX), Real.exp_add (6 * D.logX)]
        ring
      _ ≤ 60 * D.b := by
        have hL : Real.exp (L + 24 * D.logX) ≤ D.b := by
          apply Real.exp_le_exp.2
          dsimp [L]
          linarith only [hx, D.scale.2.2.1]
        nlinarith only [hL, Real.exp_pos (L + 24 * D.logX)]
      _ ≤ _ := hC
  have := hasSum_le (fun e ↦ ?_) (hasSum_live_inv_pow h (n s))
    (((D.summable_localAsk h (D.nominalWeight s)
    s).hasSum.add (hasSum_ite_eq (i s) ↑(y s))).add (hasSum_geometric_two' (c / p)))
  · nth_grw 1 [← v (factorial_dvd_ascFactorial ..), w]
    any_goals positivity
    simp only [Nat.cast_add]
    have hf : (c : ℝ) / p - 1 ≤ ((c / p : ℕ) : ℝ) := by
      rw [← Nat.floor_div_eq_div (K := ℝ) c p]
      exact (Nat.sub_one_lt_floor _).le
    have hf₀ : 0 ≤ (multiplicity p ((c / p)!): ℝ) := Nat.cast_nonneg _
    have ha₀ : 1 ≤ (D.a : ℝ) / D.x₁ :=
      (le_add_of_nonneg_left (pow_nonneg (Real.exp_pos _).le _)).trans hB
    have hc₀ : 0 ≤ (c : ℝ) / p := by positivity
    have hy₀ : 0 ≤ (y s : ℝ) := Nat.cast_nonneg _
    have hb := hθ 0 (Nat.zero_le D.s)
    norm_num only [pow_zero, div_one] at hb
    rcases hl with ⟨_, hchi⟩ | ⟨_, hchi⟩
    all_goals norm_num [hchi, one_div] at this ⊢
    all_goals linarith only [this, hf, hf₀, hb, ha₀, hy₀]
  clear hy hq hyn; specialize H s e; split <;> try simp; bound
  have h1 := (@div_le_self ℝ _ _ _ · (p ^ e) _ · (by bound))
  by_cases! hL : D.s ≤ e
  · nth_grw 1 [← le_add_of_nonneg_left (by bound), (hn _).2, nominalWeight_add_le,
      ← (by lia : 2 * 2 ≤ p), hk, cast_mul]; simp [field, mul_pow]
    grw [← hL]
    · have hKpos : (0 : ℝ) < D.k := by exact_mod_cast hk₀
      have hC : (60 * D.b : ℝ) ≤ c * D.k :=
        (div_le_iff₀ hKpos).1 (Nat.le_ceil _)
      have hKsq : (D.k : ℝ) ^ 2 ≤ (2 : ℝ) ^ D.s := by
        calc
          _ ≤ (3 * Real.exp (5 * D.logX)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hk₁ _
          _ = 9 * Real.exp (10 * D.logX) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            norm_num only [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num]
            rw [show (2 : ℝ) * (5 * D.logX) = 10 * D.logX by ring]
          _ ≤ Real.exp D.logX * Real.exp (10 * D.logX) :=
            mul_le_mul_of_nonneg_right (by linarith only [hx, Real.add_one_le_exp D.logX])
              (Real.exp_pos _).le
          _ = (Real.exp (D.logX / 2)) ^ 22 := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]
            congr 1
            norm_num
            ring
          _ ≤ (D.m : ℝ) ^ 22 := pow_le_pow_left₀ (Real.exp_pos _).le D.m_mem.1 _
          _ = _ := by
            obtain ⟨m, he, hs⟩ := D.m_pow
            rw [he, hs, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
      apply (le_of_mul_le_mul_right _ hKpos)
      calc
        _ = 4 * D.b * (D.k : ℝ) ^ 2 := by ring
        _ ≤ (60 * D.b) * (2 : ℝ) ^ D.s := by gcongr <;> norm_num
        _ ≤ (c * D.k : ℝ) * (2 : ℝ) ^ D.s :=
          mul_le_mul_of_nonneg_right hC (by positivity)
        _ = _ := by ring
    · norm_num
  grind -ring [=_ @floor_div_eq_div ℝ, posPart_def, sub_one_lt_floor, nominalWeight,
    ne_d_of_placeClass_eq, h1 _ (sub_nonneg.2 (hn s).1), → placeClass_of_thick]

open MvPowerSeries IsLocalRing IsUltrametricDist Finsupp HasAntidiagonal

/-- Let (p/d) ≠ 1, Θ in `Parameters.thetaProducts` (δ = r = 1, one copy), Θ(0) = 1, Θ carried by one
copy and Θ⁻¹ by five (`IsCarriedBy`), (i, y) admissible for n (`IsFrobPacking`). Then some b, τ ≤ n
with
|b| = ∑y_σ(p^{i_σ} + 1), |τ| = ∑y_σ satisfy `HasLargeSplit` N 6 b (p^{(1 − 1/(p−1))|τ| +
ρ_p|b|}/|τ!|_p). -/
lemma exists_hasLargeSplit_of_pairs {P s p} [hp : Fact p.Prime] [PadicPlace p] (l :
  chiK (Parameters.d P) p ≠ 1)
  {N Θ i y} {n : _ →₀ ℕ} (A : IsFrobPacking p (fun σ ↦ n (σ, ())) i y) (h0 : IsCarriedBy N 1 Θ)
  (h1 : constantCoeff Θ = 1) (r : IsCarriedBy N 5 Θ⁻¹) (H : Θ ∈ P.thetaProducts s 1 1 _) : ∃ b ≤ n,
  ∃ τ ≤ n, b.degree = ∑ σ, y σ * (p ^ i σ + 1) ∧ τ.degree = ∑ σ, y σ ∧ HasLargeSplit N 6 b (p ^ ((1
  - 1 / (p - 1)) * τ.degree + nonsplitWeight P.d p * b.degree + ∑ x, ↑(padicValNat p (τ x)!))) := by
  obtain ⟨_, ϖ, _, hϖ, -, J⟩ := hp.1.pos, P.thetaProducts_normal_form s l
  let t σ := (P.placeOfInt s (-p ^ i σ) * σ, ())
  let F := Θ.rescale fun _ ↦ ϖ
  let τ (s : Finset (Σ σ, Fin (y σ))) := ∑ x ∈ s, fun₀ | t x.1 => 1
  have ⟨Q, _, u, q, g⟩ := @cons_induction _ (fun s ↦ ∃ Q, ∃ u ≠ 0, IsLowestTerm (if y ·.1 = 0 then
    p ^ iSup i else 1) (.map (residue (valRingCp p)) Q) (∑ x ∈ s, .single (x.1, ()) (p ^ i x.1)) u ∧
    ∀ P, (p ^ (1 - 1 / (p - 1) : ℝ)) ^ (τ s).degree * ‖jet _ P (seriesToCp Q * F)‖ =
    ‖jet _ (P * .monomial (τ s) 1) F‖) ⟨1, 1, by simp [IsLowestTerm, τ]⟩ ?_ ⊤
  have q : _ ≤ ‖(seriesToCp Q).coeff _‖ := (isUnit_integer_iff_norm_eq_one.1
    ((residue_ne_zero_iff_isUnit _).1 ((q _ le_rfl).trans_ne (by simpa)))).ge
  grw [← mul_one (seriesToCp Q), ← map_mul_eq_one (rescale fun _ ↦ ϖ) (Θ.inv_mul_cancel
    (by simp [*])), mul_left_comm, coeff_mul, (nonempty_antidiagonal _).norm_sum_le_sup'_norm] at q
  obtain ⟨γ, β, h, le⟩ := by simpa using q
  refine ⟨_, ?A, _, .trans (le_add_left le_add_self) ?A, ?_, ?_, ((r γ).mul (h0 (β + τ ⊤))).mono ?_⟩
  iterate 3 simp +zetaDelta [Fintype.sum_sigma, mul_add, -single_mul, le_def, h,
    single_apply, ← add_assoc, mul_comm, by simpa [sum_filter, mul_comm] using A.2.2]
  have e := (g (.monomial β 1)).le
  simp [prod_fintype, ← add_choose_mul_factorial_mul_factorial, field, F, mul_add,
    norm_natCast_eq_inv_pow_padicValNat,
    ← cast_sum, rpow_neg, rpow_add, prod_pow_eq_pow_sum, ← degree_eq_sum, rpow_mul, *] at e le ⊢
  grw [norm_natCast_le_one, prod_const_one, one_mul] at e; grw [le, ← e]; linear_combination
  rintro ⟨σ, _, e⟩ z m ⟨Q, _, u, q, g⟩
  obtain ⟨o, κ, Ψ, V, w, Ψ0, H, D⟩ := (A.1 σ e.ne_bot).imp_right ((J 1 le_rfl Θ H).2 · rfl)
  have k :=
    w.trans_gt (by apply one_lt_rpow <;> grw [← P.thirteen_le_of_chiK_ne_one hp.1 l] <;> norm_num)
  have ⟨G, v⟩ := (V.isUnit_iff_constantCoeff.2 (by
    simpa [h1, Ψ0] using congr(‖coeff 0 $H‖).symm)).dvd (a := V.pderiv (t σ))
  let R := Ψ.pderiv (t σ) * Q + C ⟨_, norm_inv κ ▸ inv_le_one_of_one_le₀ k.le⟩ *
    (Q.pderiv (t σ) + Q * G)
  refine ⟨R, _, mul_ne_zero ((D ..).2 (by use i σ, (σ, ()))) u, ?_, by simp [τ, ← mul_assoc, m, w,
    MvPolynomial.monomial_single_add, ← g, jet_mul_X, one_add, pow_succ,
    show (seriesToCp Q * F).pderiv (t σ) = κ • (seriesToCp R * F) by
    simp [R, F, *, PowerSeries.subst, add_mul, mul_add, ← map_pderiv, ← smul_eq_C_mul,
      ← PowerSeries.derivative.eq_def, PowerSeries.derivative_exp, ← norm_pos_iff, rpow_pos_of_pos]
    ring_nf]⟩
  simp [m, R, (residue_eq_zero_iff _).2, k.ne', map_pderiv]; refine .mul ?_ q
  simp +contextual [t, IsLowestTerm, coeff_monomial, eq_ite_iff, (D ..).not_right,
    or_iff_not_imp_left, weight_single, ← pow_add, @forall_comm (_ ≤ _)]
  clear * - A e; grind [IsFrobPacking, Finite.le_ciSup i σ, pow_le_pow_iff_right₀ hp.1.one_lt,
    mul_right_inj]
