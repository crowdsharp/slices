import Goldbach.OverlapError
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A compact overlap budget: one cutoff sum, one finite Euler product,
and a sum of squared prime weights replace the full subset correction. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem supportSum_mono_cutoff {P : Finset ℕ} {h : ℕ → ℝ}
    (hh : ∀ p ∈ P, 0 ≤ h p) {U W : ℝ} (hUW : U ≤ W) :
    supportSum P h U ≤ supportSum P h W := by
  unfold supportSum
  apply Finset.sum_le_sum
  intro d hd
  have hH : 0 ≤ ∏ p ∈ d, h p :=
    Finset.prod_nonneg (fun p hp => hh p (Finset.mem_powerset.mp hd hp))
  by_cases hU : (∏ p ∈ d, (p : ℝ)) ≤ U
  · rw [if_pos hU, if_pos (hU.trans hUW)]
  · rw [if_neg hU]
    split_ifs <;> linarith

/-- Total marked subset mass; each mark contributes one extra copy of its weight. -/
def markedMass (B : Finset ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ d ∈ B.powerset, (∏ p ∈ d, h p) * ∑ p ∈ d, h p

def eulerMass (B : Finset ℕ) (h : ℕ → ℝ) : ℝ := ∏ p ∈ B, (1+h p)

theorem powerset_weight_sum (B : Finset ℕ) (h : ℕ → ℝ) :
    (∑ d ∈ B.powerset, ∏ p ∈ d, h p) = eulerMass B h := by
  rw [← Finset.prod_add_one]
  simp only [eulerMass, add_comm]

theorem markedMass_insert {B : Finset ℕ} {p : ℕ} (hp : p ∉ B) (h : ℕ → ℝ) :
    markedMass (insert p B) h = (1+h p)*markedMass B h + (h p)^2*eulerMass B h := by
  unfold markedMass
  rw [Finset.sum_powerset_insert hp]
  have he : ∀ d ∈ B.powerset,
      (∏ q ∈ insert p d, h q) * (∑ q ∈ insert p d, h q) =
        h p*((∏ q ∈ d, h q)*(∑ q ∈ d, h q)) + (h p)^2*(∏ q ∈ d, h q) := by
    intro d hd
    have hpd : p ∉ d := fun hpm => hp (Finset.mem_powerset.mp hd hpm)
    rw [Finset.prod_insert hpd, Finset.sum_insert hpd]
    ring
  rw [Finset.sum_congr rfl he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, powerset_weight_sum]
  ring

theorem eulerMass_nonneg {B : Finset ℕ} {h : ℕ → ℝ} (hh : ∀ p ∈ B, 0 ≤ h p) :
    0 ≤ eulerMass B h := Finset.prod_nonneg (fun p hp => by linarith [hh p hp])

theorem markedMass_le {B : Finset ℕ} {h : ℕ → ℝ} (hh : ∀ p ∈ B, 0 ≤ h p) :
    markedMass B h ≤ eulerMass B h * ∑ p ∈ B, (h p)^2 := by
  induction B using Finset.induction_on with
  | empty => simp [markedMass,eulerMass]
  | @insert p B hp ih =>
    have hp0 := hh p (by simp)
    have hhB : ∀ q ∈ B, 0 ≤ h q := fun q hq => hh q (by simp [hq])
    have hi := ih hhB
    rw [markedMass_insert hp]
    have he : eulerMass (insert p B) h = (1+h p)*eulerMass B h := by
      exact Finset.prod_insert hp
    rw [he, Finset.sum_insert hp]
    have hE := eulerMass_nonneg hhB
    have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+h p by linarith)
    have hex := mul_nonneg (mul_nonneg hp0 (sq_nonneg (h p))) hE
    nlinarith

/-- Every repeated-prime denominator contains p^2>=z^2. -/
theorem repeated_denominator_ge {P B d : Finset ℕ} {p : ℕ} {z : ℝ}
    (hB : B ⊆ P) (hd : d ⊆ B) (hp : p ∈ d)
    (hP : ∀ q ∈ P, 1 ≤ q) (hz : 0 ≤ z) (hBz : ∀ q ∈ B, z ≤ (q : ℝ)) :
    z^2 ≤ (∏ q ∈ d, (q : ℝ))*(p : ℝ) := by
  have hpz := hBz p (hd hp)
  have hrest : (1 : ℝ) ≤ ∏ q ∈ d.erase p, (q : ℝ) := by
    calc
      (1 : ℝ) = ∏ q ∈ d.erase p, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun q hq => by exact_mod_cast hP q (hB (hd (Finset.mem_of_mem_erase hq))))
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have he : (p : ℝ)*(∏ q ∈ d.erase p, (q : ℝ)) = ∏ q ∈ d, (q : ℝ) :=
    Finset.mul_prod_erase d (fun q => (q : ℝ)) hp
  have hprod : (p : ℝ) ≤ ∏ q ∈ d, (q : ℝ) := by nlinarith
  nlinarith

/-- Compact form of the complete omission-error bound. -/
theorem compact_overlap_bound {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 1 ≤ p) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    {z W : ℝ} (hz : 0 < z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hW : 0 ≤ W) :
    |supportSum (P \ B) h W - unrestrictedIE P B h W| ≤
      supportSum P h (W/z^2) * eulerMass B h * ∑ p ∈ B, (h p)^2 := by
  have hJ := supportSum_nonneg hh (W/z^2)
  apply (unrestrictedIE_error_bound hB (fun p hp => lt_of_lt_of_le Nat.zero_lt_one (hP p hp)) hh W).trans
  calc
    _ ≤ ∑ d ∈ B.powerset, (∏ p ∈ d, h p) * ∑ p ∈ d, h p * supportSum P h (W/z^2) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdB := Finset.mem_powerset.mp hd
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun p hp => hh p (hB (hdB hp))))
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (hh p (hB (hdB hp)))
      apply supportSum_mono_cutoff hh
      apply div_le_div_of_nonneg_left hW (sq_pos_of_pos hz)
      exact repeated_denominator_ge hB hdB hp hP hz.le hBz
    _ = supportSum P h (W/z^2) * markedMass B h := by
      simp_rw [← Finset.sum_mul]
      unfold markedMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left (markedMass_le (fun p hp => hh p (hB hp))) hJ
      simpa only [mul_assoc] using hm

/-- Bounding each Euler factor by its exponential. -/
theorem eulerMass_le_exp {B : Finset ℕ} {h : ℕ → ℝ} (hh : ∀ p ∈ B, 0 ≤ h p) :
    eulerMass B h ≤ Real.exp (∑ p ∈ B, h p) := by
  calc
    eulerMass B h ≤ ∏ p ∈ B, Real.exp (h p) := by
      apply Finset.prod_le_prod
      · intro p hp
        linarith [hh p hp]
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (h p)
    _ = _ := (Real.exp_sum B h).symm

/-- One step in an elementary telescoping majorant for the squared J weight. -/
theorem square_weight_step {x : ℝ} (hx : 4 ≤ x) :
    (2/(x-2))^2 + 4/(x-2) ≤ 4/(x-3) := by
  have h2 : 0 < x-2 := by linarith
  have h3 : 0 < x-3 := by linarith
  field_simp
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos h2) h2) h3).mpr
  nlinarith

/-- The bound uses every integer above z, so it needs no prime-distribution input. -/
theorem square_weight_sum_le (B : Finset ℕ) (z : ℕ) (hz : 4 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ p) :
    (∑ p ∈ B, (2/((p : ℝ)-2))^2) ≤ 4/((z : ℝ)-3) := by
  revert z
  refine Finset.induction_on_min (p := fun B => ∀ z : ℕ, 4 ≤ z →
    (∀ p ∈ B, z ≤ p) → (∑ p ∈ B, (2/((p : ℝ)-2))^2) ≤ 4/((z : ℝ)-3)) B ?_ ?_
  · intro z hz hBz
    simp only [Finset.sum_empty]
    have hz4 : (4 : ℝ) ≤ z := by exact_mod_cast hz
    have : 0 < (z : ℝ)-3 := by linarith
    positivity
  · intro p B hmin ih z hz hBz
    have hpz := hBz p (by simp)
    have hp4 : 4 ≤ p := hz.trans hpz
    have hpB : p ∉ B := fun hp => (lt_irrefl p) (hmin p hp)
    have hr := ih (p+1) (show 4 ≤ p+1 by omega) (fun q hq => Nat.succ_le_of_lt (hmin q hq))
    have hstep := square_weight_step (x := (p : ℝ)) (by exact_mod_cast hp4)
    have hz4 : (4 : ℝ) ≤ z := by exact_mod_cast hz
    have hdenz : 0 < (z : ℝ)-3 := by linarith
    have hden : (z : ℝ)-3 ≤ (p : ℝ)-3 := sub_le_sub_right (by exact_mod_cast hpz) 3
    have hlast : 4/((p : ℝ)-3) ≤ 4/((z : ℝ)-3) :=
      div_le_div_of_nonneg_left (by norm_num) hdenz hden
    simp only [Nat.cast_add, Nat.cast_one] at hr
    have he : (p : ℝ)+1-3 = (p : ℝ)-2 := by ring
    rw [he] at hr
    rw [Finset.sum_insert hpB]
    linarith

/-- Evaluating only a J envelope and a first-moment weight bound now suffices.
The hypotheses are explicit; no analytic estimates are postulated here. -/
theorem j_weight_overlap_bound {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 4 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {W A H : ℝ} (hW : 0 ≤ W)
    (hA : supportSum P (fun p => 2/((p : ℝ)-2)) (W/(z : ℝ)^2) ≤ A)
    (hH : (∑ p ∈ B, 2/((p : ℝ)-2)) ≤ H) :
    |supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) W -
      unrestrictedIE P B (fun p => 2/((p : ℝ)-2)) W| ≤
      A * Real.exp H * (4/((z : ℝ)-3)) := by
  have hh : ∀ p ∈ P, 0 ≤ 2/((p : ℝ)-2) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hP p hp
    exact div_nonneg (by norm_num) (by linarith)
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hbase := compact_overlap_bound hB (fun p hp => le_trans (by norm_num : 1 ≤ 3) (hP p hp)) hh hz0
    (fun p hp => by exact_mod_cast hBz p hp) hW
  have hE := (eulerMass_le_exp (fun p hp => hh p (hB hp))).trans (Real.exp_le_exp.mpr hH)
  have hJ := supportSum_nonneg hh (W/(z : ℝ)^2)
  have hAE := mul_le_mul hA hE (eulerMass_nonneg (fun p hp => hh p (hB hp))) (hJ.trans hA)
  have hs := square_weight_sum_le B z hz hBz
  exact hbase.trans (mul_le_mul hAE hs (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (mul_nonneg (hJ.trans hA) (Real.exp_pos H).le))

end LogDP
end Goldbach
