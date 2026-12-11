import New.Columns.LocalStatement
import New.Rows.RowVolume
import New.Seesaw.SeesawTheorem

set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

/-! Choice of the level prime. The level is a prime N, found in a short window, whose logarithm is
within a small error of the total excess of the lifts' size over their expected divisibility, per
unit of order. This standard choice of data by an explicit formula makes the level pay these
excesses, so the size bound for the chain is the main amount minus the prime sum, up to a small
error.

Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).

This file: Theorem A (`Data.short_forms`: projected Poincaré series of integral forms have small
lifts and small index), Theorem B (`Data.enough_forms`: few translates nearly span), the remainder
as prime sums. N itself is `Data.N` (New.Seesaw.IndexTypes). -/

open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm

/-- For a finite set T of primes and integers g_l vanishing outside T, there is a rational q > 0
with log q = ∑_{l∈T} g_l log l and l-adic absolute value |l|^{g_l} at every prime l. -/
lemma exists_rat_log_eq_and_padic_norm_eq T (g : ℕ → ℤ) (hT : ∀ l ∈ T, l.Prime) (h : ∀ l ∉ T,
  g l = 0) : ∃ q : ℚ, 0 < q ∧ log q = ∑ l ∈ T, g l * log l ∧
  ∀ l [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ g l := ⟨∏ l ∈ T, l ^ g l, by
  simp (disch := grind [zpow_pos, Nat.Prime.pos, Nat.cast_pos]) [log_prod, prod_pos]
  grind [prod_eq_single, Nat.coprime_primes, _root_.Nat.Coprime.norm_natCast_eq_one, one_zpow,
    zpow_zero, Fact]⟩

variable {P} (D : Data P)

/-- The main term h_main = m·k·𝖴 of the height, with 𝖴 = `Data.dirCost` the cost of one
direction. -/
noncomputable def Data.mainHeight := D.m * D.k * D.dirCost

/-- The number a(log a − 1 − ℓ − w̄), ℓ = `chowlaSelbergConst` d, w̄ the mean of log w(τ) over the
infinite places τ and w = `Data.nominalWeight`. -/
noncomputable def Data.mainAsk :=
  D.a * (log D.a - 1 - chowlaSelbergConst P.d - (∑ τ, (D.nominalWeight τ).log) / D.f)

/-- The remainder rem: the sum over the tops τ of the differences Ask(a, τ) − `Data.mainAsk`, with
Ask =
`Data.primeSum`. -/
noncomputable def Data.remainder := ∑ τ ∈ D.tops, (D.primeSum D.a τ - D.mainAsk)

private theorem short_max_add (a b c : ℝ) : max a b + c = max (a + c) (b + c) :=
  (show Monotone (fun x : ℝ ↦ x + c) from fun _ _ h ↦ add_le_add_left h c).map_max

private theorem short_add_max (a b c : ℝ) : c + max a b = max (c + a) (c + b) :=
  (show Monotone (fun x : ℝ ↦ c + x) from fun _ _ h ↦ add_le_add_right h c).map_max

/-- The height per row h₀ = `Data.heightPerRow` is at most h_main − m·rem + fa log³ b, with
h_main = `Data.mainHeight` and rem = `Data.remainder`.

Choice of the level prime. -/
lemma Data.heightPerRow_le : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + D.budget := by
  set w := (∑ τ, (D.nominalWeight τ).log) / D.f
  set G := (D.gProd * D.rootDisc / (2 * π)).log with hG
  have stirling : log D.a.factorial ≤ D.a * log D.a - D.a + (1 + log D.a / 2) := by
    have S := log_stirlingSeq'_antitone D.a.pred.zero_le
    simp [log_stirlingSeq_formula, log_div, log_mul, log_sqrt, (HasLogBound.pos D).ne',
      ((D.nat_le_of_hasLogBound (e := by
          clear_aux_decl
          clear * - D
          obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
          obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
          have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
          have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
          have hB : 0 < D.logB := by linarith only [hX₁, h₄]
          have hLog := Real.log_le_self hB.le
          norm_num [max_def]
          first
          | (try split_ifs) <;> linarith
          | left; (try split_ifs) <;> linarith
          | right; (try split_ifs) <;> linarith)) : 1 ≤ D.a)] at S
    bound
  have excess : D.jetSize D.a - D.mainAsk ≤ D.a * (w + G) + (1 + log D.a / 2) := by
    simp [jetSize, mainAsk, hG, bigOmega, log_div, log_mul, (HasLogBound.pos D).ne']
    bound
  -- the left side is `logLevelTarget`
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) ≤
    log D.N := by grind [D.log_N_mem_window.1, logLevelTarget]
  calc D.heightPerRow = D.mainHeight - D.m * D.remainder + #_ *
      (D.m * (D.jetSize D.a - D.mainAsk) - D.a * log D.N) := by
        simp [heightPerRow, mainHeight, remainder]
        ring
    _ ≤ D.mainHeight - D.m * D.remainder + #D.tops * (D.m * (_ + (1 + log D.a / 2)) -
        D.a * (_ - (G + _))) := by bound
    -- `m a (w + G)` cancels
    _ = _ + #D.tops * (D.m * (1 + log D.a / 2) + D.a * (G + 15 / 2 * D.logB)) := by ring
    _ ≤ _ := add_le_add_right (D.le_of_hasLogBound (e := by
        clear_aux_decl
        clear * - D
        obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
        have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
        have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
        have hB : 0 < D.logB := by linarith only [hX₁, h₄]
        have hLog := Real.log_le_self hB.le
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)) _

/-- Crude bound: |h_main| + m·|rem| ≤ b² x⁹⁹, with h_main = `Data.mainHeight` and rem =
`Data.remainder`. -/
lemma Data.abs_mainHeight_add_remainder_le : |D.mainHeight| + D.m * |D.remainder| ≤
  D.b ^ 2 * D.x ^ 99 := by
  have := D.hasLogUpper_of_abs_le (by grind [c, sum_nonneg] : |chowlaSelbergConst P.d| ≤ P.c)
  -- `|λ(ν)| ≤ 2ν` bounds the asks
  have {σ y l} [h : D.HasLogUpper (D.a * (2 * y)) l] : D.HasLogUpper (D.primeSum y σ) l :=
    ⟨h.1.trans' (by grw [primeSum, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ |2 *
    y|] <;> simp [posPart, abs_of_nonneg]; grw [(lambdaClass_nonneg_and_abs_le ..).2,
    ← nominalWeight_nonneg, le_abs_self y]; simp_all [field])⟩
  simpa [mainHeight, dirCost, remainder, mainAsk, jetSize] using (D.le_of_hasLogBound (e := by
      clear_aux_decl
      clear * - D
      obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
      have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
      have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
      have hB : 0 < D.logB := by linarith only [hX₁, h₄]
      have hLog := Real.log_le_self hB.le
      norm_num
      have hA : max (D.logB + 2) (D.logX₁ + -D.logB) = D.logB + 2 :=
        max_eq_left (by linarith)
      have hA' : max (2 + D.logB) (D.logX₁ + -D.logB) = 2 + D.logB :=
        max_eq_left (by linarith)
      have hInner : max (22 * D.logB + 13 * D.logX) (-(20 * D.logB)) =
          22 * D.logB + 13 * D.logX := max_eq_left (by linarith)
      have hInner' : max (-(20 * D.logB)) (22 * D.logB + 13 * D.logX) =
          22 * D.logB + 13 * D.logX := max_eq_right (by linarith)
      have hHigh : max (99 + log D.logB) (22 * D.logB + 13 * D.logX - 99 * D.logB) =
          99 + log D.logB := max_eq_left (by linarith)
      have hLow : max (99 + log D.logB) (D.logB + 2 - 99 * D.logB) =
          99 + log D.logB := max_eq_left (by linarith)
      have hLow' : max (99 + log D.logB) (2 + D.logB - 99 * D.logB) =
          99 + log D.logB := max_eq_left (by linarith)
      have hTail : max (D.logB + D.logX + 1) (-D.logX + -D.logB) = D.logB + D.logX + 1 :=
        max_eq_left (by linarith)
      have hTail' : max (D.logB + 1) (D.logX₁ + -D.logB) = D.logB + 1 :=
        max_eq_left (by linarith)
      simp only [hA, hA', hInner, hInner', hHigh, hLow, hLow', hTail, hTail', short_max_add,
        short_add_max, max_lt_iff]
      repeat' constructor
      all_goals linarith))


/-- The remainder in terms of prime sums: rem = a·(#thick·(R_{N₀}(x) − R_{N₀}(x₁)) +
#tops·R₁(x₁)), where R_M = `primeError` and #thick, #tops count the thick places and the tops. -/
lemma Data.remainder_eq : D.remainder = D.a * (#D.thick *
  (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁) := by
  -- as `τ` runs over the tops, `-ν τ` meets every thick place if `ν ≡ 1 mod N₀`, and none otherwise
  have A (ν : ℕ) b : #{τ ∈ D.tops | D.placeOfInt (-ν) * τ ∈ D.thick} * (lambdaClass P.d 1 ν * b) =
      #D.thick * (lambdaClass P.d P.N₀ ν * b) := by
    rw [card_filter, tops, sum_filter, ← (Equiv.divRight (D.placeOfInt (-ν))).sum_comp]
    simp +contextual [← sum_filter, lambdaClass, filter_inter, Unique.eq_default,
      placeClass_of_thick, @eq_comm _ˣ (-1), apply_ite card, div_eq_one, Set.indicator]
    have hc (a : D.Φ) (ha : a ∈ D.thick) :
        P.placeClass ⟨_, rfl⟩ a = P.placeClass ⟨_, rfl⟩ (D.placeOfInt (-(ν : ℤ))) ↔
          (ν : ZMod P.N₀) = 1 := by
      rw [D.placeClass_of_thick _ ha, eq_comm, P.placeClass_placeOfInt_eq_neg_one]
      simp
    rw [Finset.univ_inter]
    by_cases hν : (ν : ZMod P.N₀) = 1
    · rw [Finset.filter_eq_self.2 (fun a ha ↦ (hc a ha).2 hν), if_pos hν]
    · rw [Finset.filter_eq_empty_iff.2 (fun a ha h ↦ hν ((hc a ha).1 h)), if_neg hν]
      simp
  -- the prime sums are remainders plus main terms (`primeError_eq_sum`; the constant for modulus
  -- `1` is `-1 - chowlaSelbergConst` by `re_logDerivMean_one`, the one for `N₀` drops out of the
  -- difference)
  have asks : ∑ τ ∈ D.tops, D.primeSum D.a τ = D.a * (#D.thick * (primeError P.d P.N₀ D.x -
    primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁ + (#D.thick *
    ((D.logX - D.logX₁) / P.N₀.totient) + #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d))) := by
    simp [A, @sum_ite D.Φ, filter_not, cast_card_sdiff, sub_mul, re_logDerivMean_one, ← mul_sum,
      primeSum, nominalWeight, D.tops.sum_comm, primeError_eq_sum D.a D.logX₁.exp_pos
      (D.le_of_hasLogBound (e := by
          clear_aux_decl
          clear * - D
          obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
          obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
          have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
          have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
          have hB : 0 < D.logB := by linarith only [hX₁, h₄]
          have hLog := Real.log_le_self hB.le
          norm_num [max_def]
          first
          | (try split_ifs) <;> linarith
          | left; (try split_ifs) <;> linarith
          | right; (try split_ifs) <;> linarith)), primeError_eq_sum D.a D.logX.exp_pos (D.le_of_hasLogBound (e := by
          clear_aux_decl
          clear * - D
          obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
          obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
          have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
          have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
          have hB : 0 < D.logB := by linarith only [hX₁, h₄]
          have hLog := Real.log_le_self hB.le
          norm_num [max_def]
          first
          | (try split_ifs) <;> linarith
          | left; (try split_ifs) <;> linarith
          | right; (try split_ifs) <;> linarith)), div_ite,
      sub_ite, apply_ite posPart, ← sum_div]
    field [(HasLogBound.pos D).ne']
  -- `mainAsk` is the mean of the same main terms, as `f = #tops φ(N₀)`
  have main : #D.tops * D.mainAsk = D.a * (#D.thick * ((D.logX - D.logX₁) / P.N₀.totient) +
      #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d)) := by
    simp [mainAsk, nominalWeight, apply_ite, log_div, (HasLogBound.pos D).ne', sum_ite, filter_not,
      cast_card_sdiff, card_infinitePlace_E, show #D.tops = _ by apply card_placeClass_eq]
    field [(HasLogBound.pos D).ne']
  simp [*, remainder]
  ring

/-- The map i_N from the ramified columns to the columns: the inclusion times the non-zero
constant chosen from the seesaw identity `Data.seesaw`. -/
noncomputable def Data.scaledInclusion := D.seesaw.choose.1 • D.ramifiedColumns.subtype

/-- For s in the finite group 𝖦, the linear map |𝖦|·e₀ s P i_N from the ramified columns to the
rows, P the Poincaré series `Data.poincare`. -/
noncomputable abbrev Data.projectedPoincare (s : D.G) : D.ramifiedColumns →ₗ[ℂ] D.rows :=
  D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.scaledInclusion

/-- The set of ramified columns that are integral (`integralFormsAt` with d = 1) at every place ι
above l, for every prime l. -/
abbrev Data.integralRamified :=
  {φ : D.ramifiedColumns | ∀ l [Fact l.Prime] [PadicPlace l], φ.1.1 ∈ integralFormsAt D.Column 1}

/-- Index at most δ: some e has ∑_{l∈U} e_l ≤ δ for all finite U; for ι above l, ϑ prime to l, an
O_ι-matrix u with |det u| ≥ exp(−e_l) turns y into rows with ι-integral lifts `Data.Θ`. -/
def Data.IndexLe {n} (y : Fin n → D.rows) δ := ∃ e : ℕ → ℝ, (∀ U, ∑ l ∈ U, e l ≤ δ) ∧
  ∀ l [Fact l.Prime] (ι : PadicPlace l) ϑ, l.Coprime ϑ.levelNorm → ∃ u :
  Matrix _ _ embValRing, (-e l).exp ≤ ‖ιₚ u.det‖ ∧ ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι

set_option backward.isDefEq.respectTransparency false

/-- Short forms: for some rational q > 0 and B_s = q·`Data.projectedPoincare` s, (a) the φ in
`Data.integralRamified` with ‖Θ₁B_sφ‖²_σ ≤ exp(h_main − m·rem + 𝓑 log b) for all s, σ span the
ramified columns; (b) for t ⊆ 𝖦, every finite family in ⋃_{s∈t} B_s(`Data.integralRamified`) has
index (`Data.IndexLe`) at most |t|·dim(columns)·𝓑, where 𝓑 = `Data.budget`. -/
lemma Data.short_forms : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.IndexLe y (#t * finrank ℂ D.Column * D.budget) := by
  -- `q` divides out the gains, less the allowed losses
  obtain ⟨q, q0, e, v⟩ := exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l ↦ ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes)
    (D.gain l) 0⌋) (by grind [N_prime]) (by grind [allowedLoss, Int.floor_zero])
  choose Ψ G S using D.seesaw.choose_spec
  let T : Set (↥D.ramifiedColumns) := {φ | IsShort D.budget.exp φ.1.1}
  let B (s : D.G) : D.ramifiedColumns →ₗ[ℂ] D.rows := (q : ℂ) • D.projectedPoincare s
  refine ⟨q, q0, B, rfl, ⟨T, ?_, D.span_short_ramifiedColumns, ?_⟩, ?_⟩
  · intro φ hφ l _ _
    have k : IsShort D.budget.exp φ.1.1 := hφ
    exact ⟨φ.1.2, k.1 l⟩
  · intro φ hφ s σ
    have k : IsShort D.budget.exp φ.1.1 := hφ
    change (D.Θ 1 (((q : ℂ) • D.projectedPoincare s) φ)).normSqAt σ ≤ _
    refine (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
      (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + D.budget)
      (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans ?_
    grw [e, heightPerRow_le, Int.floor_le]
    simp [sub_mul, -mem_filter, -union_singleton]
    grw [sum_allowedLoss_mul_log_le]
    have hSet : (D.nonsplitPrimes ∪ {D.N}) ∩ D.nonsplitPrimes = D.nonsplitPrimes :=
      Finset.inter_eq_right.2 Finset.subset_union_left
    simp only [hSet]
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hc := (Data.c_ge (P := P)).1
    have hBPos : 0 ≤ D.logB := by linarith only [hc, h₁, h₂, h₃, h₄]
    have hB : 6 ≤ D.logB := by linarith only [hc, h₁, Real.log_le_self hBPos]
    have hBudgetPos : 0 ≤ D.budget := by unfold Data.budget; positivity
    have haSpec : D.HasLogBound false (D.a : ℝ) (D.logB + D.logX + ite false 1 0) :=
      inferInstance
    have ha : Real.exp (D.logB + D.logX) ≤ (D.a : ℝ) := by simpa using haSpec.out
    have hf : (1 : ℝ) ≤ D.f := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne D.f))
    have hb : (1 : ℝ) ≤ D.logB ^ 3 := one_le_pow₀ (by linarith only [hB])
    have hXPower : D.x ^ 99 ≤ (D.a : ℝ) := by
      change Real.exp D.logX ^ 99 ≤ _
      rw [← Real.exp_nat_mul]
      have hX : 0 ≤ D.logX := by linarith only [hc, h₁, h₂]
      apply le_trans (Real.exp_le_exp.2 ?_) ha
      norm_num
      linarith only [hX, h₃, h₄]
    have hPower : D.x ^ 99 ≤ D.budget := by
      unfold Data.budget
      calc
        _ ≤ (D.a : ℝ) := hXPower
        _ = 1 * (D.a : ℝ) * 1 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)) zero_le_one |>.trans
            (mul_le_mul_of_nonneg_left hb (by positivity))
    have hScale := mul_le_mul_of_nonneg_right hB hBudgetPos
    unfold Data.budget at hPower hScale ⊢
    nlinarith only [hPower, hScale]
  · intro t n y hy
    refine ⟨fun l ↦ #t * finrank ℂ D.Column * (D.allowedLoss l * log l),
      fun U ↦ by grw [← mul_sum, sum_allowedLoss_mul_log_le], ?_⟩
    intro l _ ι ϑ c
    letI : PadicPlace l := ι
    letI : AddCommGroup (↥D.Column) := @Submodule.addCommGroup ℂ _ _ _ _ D.Column
    letI : AddCommGroup (↥D.ramifiedColumns) := @Submodule.addCommGroup ℂ _ _ _ _ D.ramifiedColumns
    letI : AddCommGroup (↥D.rows) := @Submodule.addCommGroup ℂ _ _ _ _ D.rows
    let β : ℤ := ⌈(if l ∈ D.nonsplitPrimes then D.gain l else 0) - D.allowedLoss l⌉
    obtain ⟨d, hd, C, hIndex, hIntegral⟩ :=
      D.exists_indexDvd_Bmu_divisible (p := l) (β := β) (Int.ceil_lt_add_one _)
    let incl := D.ramifiedColumns.subtype.restrictScalars embValRing
    let M : Submodule embValRing (↥D.ramifiedColumns) := (D.integralColumns).comap incl
    let N : Submodule embValRing (↥D.rows) :=
      (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    let f (s : D.G) := (B s).restrictScalars embValRing
    let K (s : D.G) : Submodule embValRing (↥D.ramifiedColumns) :=
      Submodule.comap (σ₁₂ := RingHom.id (↥embValRing)) (f s) N
    have hLocal (s : D.G) : IndexDvd (O := embValRing) (V := ↥D.ramifiedColumns) M (K s) ((l : embValRing) ^ d) := by
      refine IndexDvd.comap (O := embValRing) (U := ↥D.ramifiedColumns) (V := ↥D.Column)
        (M' := M) (N' := K s) hIndex incl le_rfl ?_
      intro φ _ hφ
      change D.Θ ϑ ((q : ℂ) • D.projectedPoincare s φ) ∈ integralForms ι
      exact congr($((D.Θ ϑ).map_smul ..) ∈ integralForms ι).mpr
        (goodProjTranslate_mem_integralForms ι (fun g ↦ by
          erw [weylGauge_smul, congr($(S ..).1 g)]
          have hGauge := (hIntegral _ _ (G ϑ) c (incl φ) hφ φ.2).2 g
          have hIncl : incl φ = (φ : ↥D.Column) := rfl
          rw [hIncl] at hGauge
          simpa [v, weylGauge_smul, ← Int.floor_neg, β] using hGauge) s)
    obtain ⟨u, hu, hRows⟩ := IndexDvd.sup (O := embValRing) (V := ↥D.ramifiedColumns)
      (U := ↥D.rows) (f := f) (N' := N) hLocal t n y fun k ↦
      subset_span (.inl (Set.image2_subset_left (by exact fun _ ↦ (· l)) (hy k)))
    refine ⟨u, ?_, hRows⟩
    apply (Valuation.valuationSubring.integers _).le_of_dvd at hu
    simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at hu
    grw [← hu, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
    linarith [mul_le_mul_of_nonneg_right hd (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg l))]

/-- Enough forms: columns and rows are non-zero, and for some set t ⊂ 𝖦 with #t·dim(columns) ≤
5D log(1 + b²), D = dim(rows), the images of the maps `Data.projectedPoincare` s, s ∈ t, span
dimension at least (1 − 4/b²)D. -/
lemma Data.enough_forms : 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
  ∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤
  finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := by
  letI : AddCommGroup (↥D.Column) := @Submodule.addCommGroup ℂ _ _ _ _ D.Column
  letI : Module.Finite ℂ (↥D.Column) :=
    Module.Finite.of_injective D.columnCoords.toLinearMap D.columnCoords.injective
  letI : Nontrivial (↥D.Column) := D.columnCoords.nontrivial
  have hColumn : 0 < finrank ℂ (↥D.Column) := Module.finrank_pos
  have hRows : 0 < D.rowDim := Nat.pos_of_ne_zero D.finrank_rows_ne_zero
  refine ⟨hColumn, hRows, ?_⟩
  let M (s : D.G) : D.Column →ₗ[ℂ] D.rows :=
    D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ ((D.seesaw.choose : ℂ) • D.ramifyingOp univ)
  have hSpread : IsSpread M (D.b ^ 2)⁻¹ := D.ramifiedColumns_fill_rows D.seesaw.choose
  have hb : 0 < (D.b ^ 2)⁻¹ := HasLogBound.pos D
  obtain ⟨t, ht, hDim⟩ :=
    exists_few_translates (Θ := D.G) (V := ↥D.Column) (W := ↥D.rows) (B := M) hb hSpread
  refine ⟨t, ?_, ?_⟩
  · simpa only [inv_inv, Data.rowDim] using ht
  have hImage (s : D.G) : (M s).range ≤ (D.projectedPoincare s).range := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨⟨D.ramifyingOp univ φ, LinearMap.mem_range_self _ φ⟩, rfl⟩
  have hSpan : (⨆ s ∈ t, (M s).range) ≤ ⨆ s ∈ t, (D.projectedPoincare s).range :=
    iSup₂_mono fun s _ ↦ hImage s
  have hRank : (finrank ℂ ↥(⨆ s ∈ t, (M s).range) : ℝ) ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := by exact_mod_cast finrank_mono hSpan
  simpa only [Data.rowDim, div_eq_mul_inv] using hDim.trans hRank
