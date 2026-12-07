import Lib.CM.Genus.QuadraticZeta

set_option maxHeartbeats 4000000

/-! Heights of families indexed by ℓ-adic embeddings; product formula. A height bound is defined,
through one auxiliary nonzero number, for families of complex numbers indexed by the isomorphisms of
C with an algebraic closure of Q_ℓ; bounds add in products and any bound for the constant family 1
is nonnegative (product formula). The product formula through a
norm and adelic norms changed place by place are standard. Related work: Gaudron, Pentes des fibrés
vectoriels adéliques, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006; K.
Conrad, Zorn's lemma and some applications II, notes.

This file: Heights of families indexed by ℓ-adic embeddings: additivity and product formula. -/

open Filter Finset IntermediateField Module Real AdjoinSimple

/-- The pairs of a prime l and a field isomorphism ι from ℂ to the algebraic closure of ℚ_l;
families of complex numbers are indexed by them. -/
abbrev PrimePadicIso := Σ l : Nat.Primes, ℂ ≃+* PadicAlgCl l

/-- The family y has height at most c: some H ≠ 0 and reals α, e_l have |σH| ≤ exp α for σ ∈ Aut
ℂ, |ι(H·y_ι)| ≤ exp e_l for ι : ℂ ≅ ℚ̄_l, and α + Σ_{primes l<M} e_l ≤ c for all large M. -/
def HeightLe c (y : _ → ℂ) := ∃ᵉ (H) (α) (e : ℕ → ℝ), H ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ α.exp) ∧
  (∀ ι : PrimePadicIso, ‖ι.2 (H * y ι)‖ ≤ (e ι.1).exp) ∧ ∀ᶠ M in atTop,
  α + ∑ l ∈ range M with l.Prime, e l ≤ c

/-- The product formula for ℚ, in logarithms: for a rational q ≠ 0 whose numerator (in absolute
value) and denominator are less than M, log |q| plus the sum of log |q|_p over the primes p
< M is zero. -/
lemma log_product_formula {M} {q : ℚ} (h : q.num.natAbs ⊔ q.den < M) : log q + ∑ p ∈ range M with
  p.Prime, log (padicNorm p q) = 0 := have := (congr(log $(Nat.prod_pow_prime_padicValNat · · M ·)))
  by by_cases q = 0 <;> simp_all [log_prod, padicValRat, padicValInt, sub_mul, q.cast_def, log_div]

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

/-- Monotonicity of the height: if the family y has height at most c, c ≤ c', and |ι(y'_ι)| ≤
|ι(y_ι)| for every prime l and ι : ℂ ≅ ℚ̄_l, then y' has height at most c'. -/
lemma HeightLe.mono (h : HeightLe c y) (hc : c ≤ c') (hy : ∀ ι :
  PrimePadicIso, ‖ι.2 (y' ι)‖ ≤ ‖ι.2 (y ι)‖) : HeightLe c' y' := h.imp fun _ ↦ by gcongr; aesop

/-- If reals e_l have sum at most c over every finite set of primes, and |ι(y_ι)| ≤ exp(e_l) for
every prime l and isomorphism ι of ℂ with the algebraic closure of ℚ_l, then the family y
has height at most c. -/
lemma HeightLe.of_le {e : ℕ → ℝ} (he : ∀ T, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h : ∀ ι : PrimePadicIso, ‖ι.2 (y ι)‖ ≤ exp (e ι.1)) : HeightLe c y := ⟨1, 0, e, by aesop⟩

/-- Subadditivity of the height: if the families y and y' have heights at most c and c', then their
pointwise product yy' has height at most c + c'. -/
lemma HeightLe.mul : HeightLe c y → HeightLe c' y' → HeightLe (c + c') (y * y') :=
  fun ⟨H, α, e, a⟩ ⟨K, β, f, b⟩ ↦
  ⟨H * K, α + β, e + f, by simp_all [exp_add, mul_le_mul, exp_nonneg, mul_mul_mul_comm H K]
                           use a.2.2.2.choose + b.2.2.2.choose; grind⟩

/-- Height bounds add in finite products: if y_i has height at most c_i for each i in a finite
set s, then ∏_{i∈s} y_i has height at most ∑_{i∈s} c_i. -/
lemma HeightLe.prod {ι s} {c y : ι → _} (h : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s,
  c i) (∏ i ∈ s, y i) := by induction s using cons_induction <;> simp_all [mul, @of_le _ _ 0]

/-- If the family y has height at most c, then for every natural number n the family yⁿ, with
terms y_ι^n, has height at most n·c. -/
lemma HeightLe.pow (h : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  simpa using prod (s := Iio n) fun _ _ ↦ h

/-- Product formula: if the constant family 1 has height at most c, then c ≥ 0.

Heights of families indexed by ℓ-adic embeddings; product formula. -/
lemma HeightLe.nonneg (h : HeightLe c 1) : 0 ≤ c := by
  obtain ⟨H, α, e, hH, d, f, hLarge⟩ := h
  simp only [Pi.one_apply, mul_one] at f
  obtain ⟨M, g⟩ := eventually_atTop.1 hLarge
  have hAlg : IsAlgebraic ℚ H := by
    apply isAlgebraic_of_padic (c := exp (e (default : Nat.Primes)))
    intro ι
    simpa using f ⟨default, ι⟩
  letI : NumberField ℚ⟮H⟯ := @NumberField.mk _ _ _ (adjoin.finiteDimensional hAlg.isIntegral)
  have k {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F] {B : ℝ}
      (hcard : Cardinal.mk ℂ = Cardinal.mk F) (hbound : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ exp B) :
      log ‖algebraMap ℚ F (Algebra.norm ℚ (gen ℚ H))‖ / finrank ℚ ℚ⟮H⟯ ≤ B := by
    have hG : gen ℚ H ≠ 0 := fun hh => hH (congrArg Subtype.val hh)
    have hEmb (σ : ℚ⟮H⟯ →ₐ[ℚ] F) : ‖σ (gen ℚ H)‖ ≤ exp B := by
      obtain ⟨ρ, hρ⟩ := exists_ringEquiv_extend hcard ℚ⟮H⟯.val σ.toRingHom
      have hh := hρ (gen ℚ H)
      change ρ H = σ (gen ℚ H) at hh
      rw [← hh]
      exact hbound ρ
    have hLog (σ : ℚ⟮H⟯ →ₐ[ℚ] F) : log ‖σ (gen ℚ H)‖ ≤ B :=
      (log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero σ).2 hG))).mpr (hEmb σ)
    have hD : (0 : ℝ) < finrank ℚ ℚ⟮H⟯ := by exact_mod_cast finrank_pos
    apply (div_le_iff₀ hD).mpr
    rw [Algebra.norm_eq_prod_embeddings, norm_prod, log_prod]
    · calc
        ∑ σ : ℚ⟮H⟯ →ₐ[ℚ] F, log ‖σ (gen ℚ H)‖ ≤ ∑ _ : ℚ⟮H⟯ →ₐ[ℚ] F, B :=
          sum_le_sum fun σ _ => hLog σ
        _ = B * (finrank ℚ ℚ⟮H⟯ : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    · exact fun σ _ => norm_ne_zero_iff.mpr ((map_ne_zero σ).2 hG)
  let q : ℚ := Algebra.norm ℚ (gen ℚ H)
  let N := M + (q.num.natAbs ⊔ q.den) + 1
  have hMN : M ≤ N := by dsimp [N]; omega
  have hN : q.num.natAbs ⊔ q.den < N := by dsimp [N]; omega
  have hArch : log (q : ℝ) / finrank ℚ ℚ⟮H⟯ ≤ α := by
    have hh := k (F := ℂ) rfl d
    change log ‖(q : ℂ)‖ / finrank ℚ ℚ⟮H⟯ ≤ α at hh
    simpa only [Complex.norm_ratCast, log_abs] using hh
  have hPadic (l : ℕ) (hl : l.Prime) :
      log (padicNorm l q) / finrank ℚ ℚ⟮H⟯ ≤ e l := by
    letI : Fact l.Prime := ⟨hl⟩
    have hf : ∀ ι : ℂ ≃+* PadicAlgCl l, ‖ι H‖ ≤ exp (e l) := by
      intro ι
      let j : PrimePadicIso := ⟨⟨l, hl⟩, ι⟩
      exact f j
    have hCard : Cardinal.mk ℂ = Cardinal.mk (PadicAlgCl l) := @mk_complex_eq_mk_padicAlgCl l _
    have hh := k (F := PadicAlgCl l) (B := e l) hCard hf
    change log ‖(q : PadicAlgCl l)‖ / finrank ℚ ℚ⟮H⟯ ≤ e l at hh
    have hNorm : ‖(q : PadicAlgCl l)‖ = (padicNorm l q : ℝ) := by
      rw [← Padic.eq_padicNorm]
      exact PadicAlgCl.norm_extends l (q : ℚ_[l])
    simpa only [hNorm] using hh
  calc
    0 = log (q : ℝ) / (finrank ℚ ℚ⟮H⟯ : ℝ) +
          ∑ l ∈ range N with l.Prime, log (padicNorm l q) / (finrank ℚ ℚ⟮H⟯ : ℝ) := by
      rw [← sum_div, ← add_div, log_product_formula hN, zero_div]
    _ ≤ α + ∑ l ∈ range N with l.Prime, e l :=
      add_le_add hArch (sum_le_sum fun l hl => hPadic l (mem_filter.mp hl).2)
    _ ≤ c := g N hMN
