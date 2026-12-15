import KissingNumberDim5Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace KissingNumberDim5Dag.FiveDimensionalLPMomentReduction
open scoped BigOperators
open Specs

def dot (x y : Fin 5 → ℝ) : ℝ := ∑ a, x a * y a

noncomputable def moment {M : ℕ} (u : Fin M → Fin 5 → ℝ) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, dot (u i) (u j) ^ k

private noncomputable def lp (t : ℝ) : ℝ :=
  (t - 1/2) * (t^2 + (6/7)*t + 5/49)^2

private theorem lp_expansion (t : ℝ) :
    lp t = t^5 + (17/14)*t^4 + (4/49)*t^3 -
      (101/343)*t^2 - (185/2401)*t - 25/4802 := by
  unfold lp
  ring

/-- Elementary moment conditions sufficient for the sharp value of this LP certificate. -/
theorem ceiling_from_moments
    (h₁ : ∀ u : Fin 49 → Fin 5 → ℝ, 0 ≤ moment u 1)
    (h₂ : ∀ u : Fin 49 → Fin 5 → ℝ, IsKissingConfig5D 49 u → (49 : ℝ)^2/5 ≤ moment u 2)
    (h₃ : ∀ u : Fin 49 → Fin 5 → ℝ, 0 ≤ moment u 3)
    (h₄ : ∀ u : Fin 49 → Fin 5 → ℝ, IsKissingConfig5D 49 u →
      (3/35)*(49 : ℝ)^2 + (1/3)*(moment u 2 - (49 : ℝ)^2/5) ≤ moment u 4)
    (h₅ : ∀ u : Fin 49 → Fin 5 → ℝ, IsKissingConfig5D 49 u →
      (3/35)*moment u 1 ≤ moment u 5) :
    DelsarteElementaryFortyEightCeilingWitnessSpec := by
  rintro ⟨u, hu⟩
  have upper : (∑ i, ∑ j, lp (dot (u i) (u j))) ≤
      (49 : ℝ) * (4608/2401) := by
    calc
      _ ≤ ∑ i : Fin 49, ∑ j : Fin 49,
          if j = i then lp 1 else 0 := by
        classical
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        by_cases h : j = i
        · subst j
          rw [ite_eq_left rfl, show dot (u i) (u i) = 1 by simpa [dot,pow_two] using hu.1 i]
        · rw [ite_eq_right h]
          apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
          exact sub_nonpos.mpr (hu.2 i j (fun e => h e.symm))
      _ = _ := by simp [lp]; norm_num
  have expn : (∑ i, ∑ j, lp (dot (u i) (u j))) =
      moment u 5 + (17/14)*moment u 4 + (4/49)*moment u 3 -
      (101/343)*moment u 2 - (185/2401)*moment u 1 - (25/4802)*(49 : ℝ)^2 := by
    simp only [lp_expansion, moment, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [expn] at upper
  linarith only [upper,h₁ u,h₂ u hu,h₃ u,h₄ u hu,h₅ u hu]

#print axioms ceiling_from_moments
end KissingNumberDim5Dag.FiveDimensionalLPMomentReduction


namespace KissingNumberDim5Dag.FiveDimensionalMoments
open scoped BigOperators
noncomputable section

private abbrev I := Fin 5

private def delta (a b : I) : ℝ := if a = b then 1 else 0
private def z (x : I → ℝ) : ℝ := ∑ a, x a ^ 2
private def d (x y : I → ℝ) : ℝ := ∑ a, x a * y a
private def gaussian (a b c e : I) : ℝ :=
  delta a b * delta c e + delta a c * delta b e + delta a e * delta b c
private def base (x : I → ℝ) (a b c e : I) : ℝ :=
  x a * x b * x c * x e
private def centered (x : I → ℝ) (a b c e : I) : ℝ :=
  base x a b c e - (z x)^2/35*gaussian a b c e
private def second (x : I → ℝ) (a b : I) : ℝ :=
  x a * x b - z x/5*delta a b
private def traceInsertion (x : I → ℝ) (a b c e : I) : ℝ :=
  delta a b * second x c e + delta a c * second x b e
private def harmonic (x : I → ℝ) (a b c e : I) : ℝ :=
  centered x a b c e - z x/6*traceInsertion x a b c e

private def inner4 (f g : I → I → I → I → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ e, f a b c e * g a b c e

set_option maxHeartbeats 2800000 in
private theorem centeredInner (x y : I → ℝ) :
    inner4 (centered x) (centered y) = d x y ^ 4 -
      (3/35)*(z x)^2*(z y)^2 := by
  simp only [inner4, centered, base, gaussian, z, d, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [delta]
  ring

set_option maxHeartbeats 3000000 in
private theorem harmonicInner (x y : I → ℝ) :
    inner4 (harmonic x) (harmonic y) = d x y ^ 4 -
      (3/35)*(z x)^2*(z y)^2 - (1/3)*z x*z y*(d x y^2-z x*z y/5) := by
  simp only [inner4, harmonic, centered, base, gaussian, traceInsertion, second,
    z, d, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [delta]
  ring



open FiveDimensionalLPMomentReduction

private theorem sos {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ b, f i b * f j b := by
  calc
    0 ≤ ∑ b, (∑ i, f i b)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    _ = ∑ b, ∑ i, ∑ j, f i b * f j b := by
      simp only [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ b, ∑ j, f i b * f j b := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ b, f i b * f j b := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem productFeatures {α β : Type*} [Fintype α] [Fintype β]
    (f g : α → ℝ) (h k : β → ℝ) :
    (∑ i : α × β, (f i.1 * h i.2) * (g i.1 * k i.2)) =
      (∑ a, f a * g a) * (∑ b, h b * k b) := by
  rw [Finset.sum_mul]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem moment_one_nonneg {M : ℕ} (u : Fin M → I → ℝ) :
    0 ≤ moment u 1 := by
  simpa only [moment,dot,pow_one] using sos u

private theorem moment_three_nonneg {M : ℕ} (u : Fin M → I → ℝ) :
    0 ≤ moment u 3 := by
  let f (i : Fin M) (p : (I × I) × I) := (u i p.1.1 * u i p.1.2) * u i p.2
  have hf (i j : Fin M) : (∑ p, f i p * f j p) = dot (u i) (u j)^3 := by
    let g (i : Fin M) (p : I × I) := u i p.1 * u i p.2
    have hg : (∑ p, g i p * g j p) = dot (u i) (u j)^2 := by
      simpa only [g,dot,pow_two] using productFeatures (u i) (u j) (u i) (u j)
    calc
      _ = (∑ p, g i p * g j p) * dot (u i) (u j) :=
        productFeatures (g i) (g j) (u i) (u j)
      _ = _ := by rw [hg]; ring
  simpa only [hf,moment] using sos f

private theorem secondInner (x y : I → ℝ) :
    (∑ p : I × I, second x p.1 p.2 * second y p.1 p.2) =
      d x y^2 - z x*z y/5 := by
  simp only [Fintype.sum_prod_type, second, z, d, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [delta]
  ring

private theorem moment_two_lower {M : ℕ} (u : Fin M → I → ℝ)
    (hu : ∀ i, z (u i) = 1) : (M : ℝ)^2/5 ≤ moment u 2 := by
  let f (i : Fin M) (p : I × I) := second (u i) p.1 p.2
  have hf (i j : Fin M) :
      (∑ p, f i p * f j p) = dot (u i) (u j)^2 - 1/5 := by
    simpa [f,d,dot,hu] using secondInner (u i) (u j)
  have h := sos f
  simp only [hf,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  unfold moment
  linarith only [h]

private abbrev Indices := I × I × I × I

private theorem moment_four_lower {M : ℕ} (u : Fin M → I → ℝ)
    (hu : ∀ i, z (u i) = 1) :
    (3/35)*(M : ℝ)^2 + (1/3)*(moment u 2 - (M : ℝ)^2/5) ≤ moment u 4 := by
  let f (i : Fin M) (p : Indices) := harmonic (u i) p.1 p.2.1 p.2.2.1 p.2.2.2
  have hf (i j : Fin M) : (∑ p, f i p * f j p) =
      dot (u i) (u j)^4 - 3/35 - (1/3)*(dot (u i) (u j)^2-1/5) := by
    simpa only [f,Fintype.sum_prod_type,inner4,hu,d,dot,one_pow,one_mul,mul_one]
      using harmonicInner (u i) (u j)
  have h := sos f
  simp only [hf,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h
  unfold moment
  linarith only [h]

private theorem moment_five_lower {M : ℕ} (u : Fin M → I → ℝ)
    (hu : ∀ i, z (u i) = 1) : (3/35)*moment u 1 ≤ moment u 5 := by
  let f (i : Fin M) (p : Indices × I) :=
    centered (u i) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 * u i p.2
  have hf (i j : Fin M) :
      (∑ p, f i p * f j p) = dot (u i) (u j)^5 - (3/35)*dot (u i) (u j) := by
    let g (i : Fin M) (p : Indices) := centered (u i) p.1 p.2.1 p.2.2.1 p.2.2.2
    have hg : (∑ p, g i p * g j p) = dot (u i) (u j)^4 - 3/35 := by
      simpa only [g,Fintype.sum_prod_type,inner4,hu,d,dot,one_pow,mul_one]
        using centeredInner (u i) (u j)
    calc
      _ = (∑ p, g i p * g j p) * dot (u i) (u j) :=
        productFeatures (g i) (g j) (u i) (u j)
      _ = _ := by rw [hg]; ring
  have h := sos f
  simp only [hf,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  unfold moment
  simp only [pow_one]
  exact sub_nonneg.mp h

end
end KissingNumberDim5Dag.FiveDimensionalMoments

namespace KissingNumberDim5Dag.DelsarteElementaryFortyEightCeilingWitness
open FiveDimensionalLPMomentReduction FiveDimensionalMoments

theorem delsarte_48_kissing_5d_ok : Specs.DelsarteElementaryFortyEightCeilingWitnessSpec :=
  ceiling_from_moments moment_one_nonneg
    (fun u hu => moment_two_lower u hu.1)
    moment_three_nonneg
    (fun u hu => moment_four_lower u hu.1)
    (fun u hu => moment_five_lower u hu.1)

#print axioms delsarte_48_kissing_5d_ok
end KissingNumberDim5Dag.DelsarteElementaryFortyEightCeilingWitness
