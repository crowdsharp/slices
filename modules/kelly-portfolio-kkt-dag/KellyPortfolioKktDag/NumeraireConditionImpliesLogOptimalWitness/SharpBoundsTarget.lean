import KellyPortfolioKktDag.Specs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the verified CrowdSharp Kelly summit record #125 by albenweeks.

namespace KellyPortfolioKktDag.NumeraireConditionImpliesLogOptimalWitness

private theorem kelly_pos {d : ℕ} (w a : Fin d → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (ha : ∀ j, 0 < a j) :
    0 < ∑ j, w j * a j := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := (Finset.univ : Finset (Fin d))) (fun j _ => hn j)
    linarith
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (ha j).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (ha j)⟩

theorem numeraire_to_kelly_ok : KellyPortfolioKktDag.Specs.NumeraireConditionImpliesLogOptimalWitnessSpec := by
  intro S d p R wstar hS hd hp hpSum hR hwstar hwstarSum
  classical
  let A := fun s : Fin S => ∑ k, wstar k * R s k
  have hA (s : Fin S) : 0 < A s := kelly_pos wstar (R s) hwstar hwstarSum (hR s)
  intro hgrad w hw hws
  let B := fun s : Fin S => ∑ j, w j * R s j
  have hB (s : Fin S) : 0 < B s := kelly_pos w (R s) hw hws (hR s)
  have hlog (s : Fin S) : Real.log (B s)-Real.log (A s) ≤ B s/A s-1 := by
    rw [← Real.log_div (hB s).ne' (hA s).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hB s) (hA s))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S)))
    (fun s _ => mul_le_mul_of_nonneg_left (hlog s) (hp s).le)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hpSum] at hsum
  have he : (∑ s, p s * (B s/A s)) =
      ∑ j, w j * (∑ s, p s*(R s j/A s)) := by
    simp only [B, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hbound : (∑ s, p s * (B s/A s)) ≤ 1 := by
    rw [he, ← hws]
    exact Finset.sum_le_sum fun j _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgrad j) (hw j)
  change (∑ s, p s * Real.log (B s)) ≤ ∑ s, p s * Real.log (A s)
  linarith


end KellyPortfolioKktDag.NumeraireConditionImpliesLogOptimalWitness
