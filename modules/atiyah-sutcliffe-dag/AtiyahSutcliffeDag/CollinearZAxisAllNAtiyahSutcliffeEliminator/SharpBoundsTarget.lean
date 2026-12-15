import AtiyahSutcliffeDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace AtiyahSutcliffeDag.CollinearZAxisAllNAtiyahSutcliffeEliminator

open AtiyahSutcliffeDag.Specs

private theorem spinor_axis (d : Fin 3 → ℝ) (h₀ : d 0 = 0) (h₁ : d 1 = 0) :
    SpinorDir d = if 0 < d 2 then (⟨2 * d 2, 0⟩, 0) else (0, 1) := by
  by_cases hp : 0 < d 2
  · have hn : d 2 + d 2 ≠ 0 := ne_of_gt (add_pos hp hp)
    simp [SpinorDir, h₀, h₁, Real.sqrt_sq_eq_abs, abs_of_pos hp, hp, hn, two_mul]
    rfl
  · have hn : d 2 ≤ 0 := le_of_not_gt hp
    simp [SpinorDir, h₀, h₁, Real.sqrt_sq_eq_abs, abs_of_nonpos hn, hp]
    exact ⟨rfl, rfl⟩

theorem z_collinear_all_n_as_ok : AtiyahSutcliffeDag.Specs.CollinearZAxisAllNAtiyahSutcliffeEliminatorSpec := by
  intro n x _ hx hxy
  dsimp only
  intro c h i
  classical
  let z (j : Fin n) := x j 2
  let below (j : Fin n) := (Finset.univ : Finset (Fin n)).filter (fun k => z k < z j)
  let rank (j : Fin n) := (below j).card
  let F (j k : Fin n) : MvPolynomial (Fin 2) ℂ :=
    let uv := SpinorDir (fun a => x k a - x j a)
    MvPolynomial.C uv.1 * MvPolynomial.X 0 + MvPolynomial.C uv.2 * MvPolynomial.X 1
  let P (j : Fin n) := ∏ k ∈ Finset.univ.erase j, F j k
  let factor (j k : Fin n) : ℂ := if z j < z k
    then ((2 * (z k - z j) : ℝ) : ℂ) else 1
  let scale (j : Fin n) := ∏ k ∈ Finset.univ.erase j, factor j k
  let evalZ : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun a => if a = 0 then 1 else Polynomial.X)
  have hz : Function.Injective z := by
    intro j k hjk
    apply hx
    funext a
    fin_cases a
    · change x j 0 = x k 0
      exact (hxy j).1.trans (hxy k).1.symm
    · change x j 1 = x k 1
      exact (hxy j).2.trans (hxy k).2.symm
    · exact hjk
  have hlt (j k : Fin n) (hj : z j < z k) : rank j < rank k := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.trans hj⟩
    · intro he
      have hmem : j ∈ below k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [← he] at hmem
      exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  have hrank : Function.Injective rank := by
    intro j k he
    apply hz
    rcases lt_trichotomy (z j) (z k) with hj | hj | hj
    · exact False.elim ((hlt j k hj).ne he)
    · exact hj
    · exact False.elim ((hlt k j hj).ne he.symm)
  have hfac (j k : Fin n) (hn : k ≠ j) :
      evalZ (F j k) = Polynomial.C (factor j k) *
        (if z k < z j then Polynomial.X else 1) := by
    have h₀ : (fun a => x k a - x j a) 0 = 0 := by simp [(hxy k).1, (hxy j).1]
    have h₁ : (fun a => x k a - x j a) 1 = 0 := by simp [(hxy k).2, (hxy j).2]
    dsimp only [F]
    rw [spinor_axis _ h₀ h₁]
    by_cases hp : z j < z k
    · have hpos : 0 < x k 2 - x j 2 := sub_pos.mpr hp
      simp [evalZ, factor, hp, not_lt_of_ge hp.le, hpos]
      change Polynomial.C ((2 * (z k - z j) : ℝ) : ℂ) =
        Polynomial.C (2 : ℂ) * (Polynomial.C (z k : ℂ) - Polynomial.C (z j : ℂ))
      simp
    · have hneg : z k < z j := lt_of_le_of_ne (le_of_not_gt hp) (hz.ne hn)
      have hnp : ¬ 0 < x k 2 - x j 2 := not_lt_of_ge (sub_nonpos.mpr hneg.le)
      simp [evalZ, factor, hp, hneg, hnp, MvPolynomial.eval₂Hom_X']
  have hp (j : Fin n) : evalZ (P j) = Polynomial.C (scale j) * Polynomial.X ^ rank j := by
    have hfilter : ((Finset.univ.erase j).filter (fun k => z k < z j)) = below j := by
      ext k
      simp only [below, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨And.right, fun hk => ⟨fun he => lt_irrefl _ (he ▸ hk), hk⟩⟩
    dsimp only [P, scale]
    rw [map_prod]
    calc
      _ = ∏ k ∈ Finset.univ.erase j,
          Polynomial.C (factor j k) * (if z k < z j then Polynomial.X else 1) := by
        exact Finset.prod_congr rfl (fun k hk => hfac j k (Finset.mem_erase.mp hk).1)
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_ite (fun _ : Fin n => (Polynomial.X : Polynomial ℂ)) (fun _ => 1), hfilter]
        simp [rank]
  have hscale (j : Fin n) : scale j ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    by_cases hlt : z j < z k
    · have hp : (0 : ℝ) < 2 * (z k - z j) := mul_pos (by norm_num) (sub_pos.mpr hlt)
      simpa [factor, hlt] using (show ((2 * (z k - z j) : ℝ) : ℂ) ≠ 0 by exact_mod_cast hp.ne')
    · simp [factor, hlt]
  change (∑ j : Fin n, MvPolynomial.C (c j) * P j) = 0 at h
  have hh := congrArg evalZ h
  have hC (a : ℂ) : evalZ (MvPolynomial.C a) = Polynomial.C a :=
    MvPolynomial.eval₂Hom_C _ _ _
  simp only [map_sum, map_mul, map_zero, hC, hp] at hh
  have he := congrArg (fun p : Polynomial ℂ => p.coeff (rank i)) hh
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at he
  rw [Finset.sum_eq_single i] at he
  · have hi : c i * scale i = 0 := by simpa using he
    exact (mul_eq_zero.mp hi).resolve_right (hscale i)
  · intro j _ hj
    simp [hrank.ne hj.symm]
  · simp

end AtiyahSutcliffeDag.CollinearZAxisAllNAtiyahSutcliffeEliminator
