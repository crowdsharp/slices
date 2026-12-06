import BrunTitchmarsh.Euler210Certificate
import BrunTitchmarsh.FiniteEulerTail

/-! Complete numerical wheel-210 upsilon envelope, including the infinite tail. -/
namespace BrunTitchmarsh
open Finset

theorem euler210_small_product (s : Finset ℕ)
    (hs : ∀ n ∈ s, n.Prime ∧ n ≤ 2100 ∧ n.Coprime 210) :
    (∏ n ∈ s, halfEulerFactor n) ≤ (3 / 2 : ℝ) := by
  have hsub : s ⊆ (euler210Rows.map EulerRow.prime).toFinset := by
    intro n hn
    have h := hs n hn
    apply List.mem_toFinset.mpr
    exact euler210_rows_cover ⟨n, by omega⟩ h.1.two_le h.2.2 (prime_passes_test2100 h.1)
  let L := (euler210Rows.map EulerRow.prime).toFinset
  have hge : ∀ n ∈ L, 1 ≤ halfEulerFactor n := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    exact halfEulerFactor_ge_one (euler210_rows_valid r hr).1
  have hfilter : L.filter (fun n => n ∈ s) = s := by
    ext n
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hn => hsub hn)
  have hprod : (∏ n ∈ s, halfEulerFactor n) ≤
      ∏ n ∈ (euler210Rows.map EulerRow.prime).toFinset, halfEulerFactor n := by
    calc
      _ = ∏ n ∈ L, if n ∈ s then halfEulerFactor n else 1 := by rw [← prod_filter, hfilter]
      _ ≤ ∏ n ∈ L, halfEulerFactor n := by
        apply Finset.prod_le_prod₀
        · intro n hn
          split_ifs
          · exact le_trans zero_le_one (hge n hn)
          · norm_num
        · intro n hn
          split_ifs
          · exact le_refl _
          · exact hge n hn

  rw [List.prod_toFinset _ euler210_rows_nodup] at hprod
  simp only [List.map_map, Function.comp_def] at hprod
  exact hprod.trans euler210_product_le

theorem euler210_finite_product (s : Finset Nat.Primes) :
    (∏ p ∈ s, if (p : ℕ).Coprime 210 then halfEulerFactor p else 1) ≤ (175 / 114 : ℝ) := by
  classical
  let t : Finset ℕ := s.image (fun p : Nat.Primes => (p : ℕ))
  let c := t.filter (fun n => n.Coprime 210)
  let lo := c.filter (fun n => n ≤ 2100)
  let hi := c.filter (fun n => ¬ n ≤ 2100)
  have htprime : ∀ n ∈ t, n.Prime := by
    intro n hn
    obtain ⟨p, _, rfl⟩ := mem_image.mp hn
    exact p.property
  have hsmall : ∀ n ∈ lo, n.Prime ∧ n ≤ 2100 ∧ n.Coprime 210 := by
    intro n hn
    obtain ⟨hnc, hnl⟩ := mem_filter.mp hn
    obtain ⟨hnt, hcp⟩ := mem_filter.mp hnc
    exact ⟨htprime n hnt, hnl, hcp⟩
  have hlarge : ∀ n ∈ hi, 2100 < n ∧ n.Coprime 210 := by
    intro n hn
    obtain ⟨hnc, hnl⟩ := mem_filter.mp hn
    exact ⟨lt_of_not_ge hnl, (mem_filter.mp hnc).2⟩
  have heq : (∏ p ∈ s, if (p : ℕ).Coprime 210 then halfEulerFactor p else 1) =
      (∏ n ∈ lo, halfEulerFactor n) * ∏ n ∈ hi, halfEulerFactor n := by
    rw [show (∏ p ∈ s, if (p : ℕ).Coprime 210 then halfEulerFactor p else 1) =
        ∏ n ∈ t, if n.Coprime 210 then halfEulerFactor n else 1 by
      dsimp [t]
      exact (prod_image (s := s) (g := fun p : Nat.Primes => (p : ℕ))
        (f := fun n : ℕ => if n.Coprime 210 then halfEulerFactor n else 1)
        (fun _ _ _ _ h => Subtype.ext h)).symm]
    rw [← prod_filter]
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [heq]
  calc
    _ ≤ (3 / 2 : ℝ) * (175 / 171) := by
      apply mul_le_mul (euler210_small_product lo hsmall) (wheel210_finite_tail_product hi hlarge)
      · apply prod_nonneg
        intro n hn
        exact le_trans zero_le_one (halfEulerFactor_ge_one (by have := (hlarge n hn).1; omega))
      · norm_num
    _ = _ := by norm_num

/-- The infinite Euler product is bounded by a finite certificate and a proved tail. -/
theorem convolutionHalfMass_210_le : convolutionHalfMass 210 ≤ (175 / 114 : ℝ) := by
  apply hasProd_le_of_prod_le (convolutionHalfMass_hasProd 210)
  intro s
  exact euler210_finite_product s

theorem upsilonDensity_210 : upsilonDensity 210 = 756 / (325 * Real.pi ^ 2) := by
  have hp : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
    rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num]
    rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 * (5 * 7) ≠ 0),
      Nat.primeFactors_mul (by decide : 3 ≠ 0) (by decide : 5 * 7 ≠ 0),
      Nat.primeFactors_mul (by decide : 5 ≠ 0) (by decide : 7 ≠ 0)]
    rw [(by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors,
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors]
    decide
  norm_num [upsilonDensity, density_210, hp]
  ring

/-- A fully explicit constant, slightly stronger than the manuscript's 1.1973. -/
theorem upsilonSum_210_error_certified {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - upsilonDensity 210 * W| ≤ (11949 / 10000 : ℝ) * Real.sqrt W := by
  have h := upsilonSum_210_error_optimal_squarefree hW
  have hκ : 0 ≤ 1 - squarefreeDensity 210 := by linarith [squarefreeDensity_210_bounds.2]
  calc
    _ ≤ (1 - squarefreeDensity 210) * Real.sqrt W * convolutionHalfMass 210 := h
    _ ≤ (1 - squarefreeDensity 210) * Real.sqrt W * (175 / 114) :=
      mul_le_mul_of_nonneg_left convolutionHalfMass_210_le (mul_nonneg hκ (Real.sqrt_nonneg W))
    _ ≤ (19459 / 25000 : ℝ) * Real.sqrt W * (175 / 114) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right squarefree_210_kappa_lt.le (Real.sqrt_nonneg W)) (by norm_num)
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg W]

/-- The wheel-210 numerical envelope stated in Proposition 4.4. -/
theorem upsilonSum_210_error_manuscript {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - upsilonDensity 210 * W| ≤ (11973 / 10000 : ℝ) * Real.sqrt W :=
  (upsilonSum_210_error_certified hW).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg W))

theorem upsilonSum_210_explicit_bound {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - (756 / (325 * Real.pi ^ 2)) * W| ≤
      (11949 / 10000 : ℝ) * Real.sqrt W := by
  simpa only [upsilonDensity_210] using upsilonSum_210_error_certified hW

end BrunTitchmarsh
