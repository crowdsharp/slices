import BrunTitchmarsh.Squarefree210

/-! Soundness of rational certificates for finite square-root Euler products. -/
namespace BrunTitchmarsh
open Finset

noncomputable def halfEulerFactor (n : ℕ) : ℝ :=
  1 + 2 / (((n : ℝ) - 1) * (Real.sqrt n - 1))

theorem halfEulerFactor_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ halfEulerFactor n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (1 : ℝ) < Real.sqrt n := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold halfEulerFactor
  have : 0 ≤ 2 / (((n : ℝ) - 1) * (Real.sqrt n - 1)) := by exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  linarith

/-- A row gives an integer square-root lower enclosure and a factor upper bound. -/
structure EulerRow where
  prime : ℕ
  rootLower : ℕ
  factorUpper : ℕ
  deriving DecidableEq

def EulerRow.Valid (S : ℕ) (r : EulerRow) : Prop :=
  2 ≤ r.prime ∧ S < r.rootLower ∧ S ≤ r.factorUpper ∧
    r.rootLower ^ 2 ≤ S ^ 2 * r.prime ∧
    2 * S ^ 2 ≤ (r.factorUpper - S) * (r.prime - 1) * (r.rootLower - S)

instance (S : ℕ) (r : EulerRow) : Decidable (r.Valid S) := by
  unfold EulerRow.Valid
  infer_instance

theorem EulerRow.factor_bound {S : ℕ} (hS : 0 < S) {r : EulerRow} (hr : r.Valid S) :
    halfEulerFactor r.prime ≤ (r.factorUpper : ℝ) / S := by
  obtain ⟨hp, hroot, hfac, hsq, hmul⟩ := hr
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hp' : (2 : ℝ) ≤ r.prime := by exact_mod_cast hp
  have hroot' : (S : ℝ) < r.rootLower := by exact_mod_cast hroot
  have hfac' : (S : ℝ) ≤ r.factorUpper := by exact_mod_cast hfac
  have hsq' : (r.rootLower : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 * r.prime := by exact_mod_cast hsq
  have hmul' := (Nat.cast_le (α := ℝ)).mpr hmul
  push_cast [Nat.cast_sub hfac, Nat.cast_sub (by omega : 1 ≤ r.prime),
    Nat.cast_sub hroot.le] at hmul' 
  have hsqrt : (r.rootLower : ℝ) ≤ S * Real.sqrt r.prime := by
    have hx := Real.sq_sqrt (Nat.cast_nonneg r.prime)
    have hnon : 0 ≤ (S : ℝ) * Real.sqrt r.prime := by positivity
    nlinarith [sq_nonneg ((S : ℝ) * Real.sqrt r.prime - r.rootLower)]
  have hrt : (1 : ℝ) < Real.sqrt r.prime := by nlinarith
  have hm : ((r.factorUpper : ℝ) - S) * (r.prime - 1) * (r.rootLower - S) ≤
      ((r.factorUpper : ℝ) - S) * (r.prime - 1) * (S * (Real.sqrt r.prime - 1)) := by
    apply mul_le_mul_of_nonneg_left (by nlinarith)
    exact mul_nonneg (sub_nonneg.mpr hfac') (by linarith)
  let D : ℝ := ((r.prime : ℝ) - 1) * (Real.sqrt r.prime - 1)
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  have hscaled : 2 * (S : ℝ) ≤ ((r.factorUpper : ℝ) - S) * D := by
    apply (mul_le_mul_iff_left₀ hs).mp
    calc
      _ = 2 * (S : ℝ) ^ 2 := by ring
      _ ≤ ((r.factorUpper : ℝ) - S) * (r.prime - 1) * (r.rootLower - S) := hmul'
      _ ≤ ((r.factorUpper : ℝ) - S) * (r.prime - 1) * (S * (Real.sqrt r.prime - 1)) := hm
      _ = _ := by dsimp [D]; ring
  have hquot : 2 / D * S ≤ (r.factorUpper : ℝ) - S := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hD).mpr hscaled
  change 1 + 2 / D ≤ (r.factorUpper : ℝ) / S
  apply (le_div_iff₀ hs).mpr
  rw [add_mul, one_mul]
  linarith only [hquot]

/-- Round a nonnegative product upward at each row, at fixed integer scale S. -/
def roundedEulerProduct (S : ℕ) : List EulerRow → ℕ
  | [] => S
  | r :: rs => (r.factorUpper * roundedEulerProduct S rs + (S - 1)) / S

theorem rounded_mul_le {S a b : ℕ} (hS : 0 < S) :
    (a : ℝ) / S * ((b : ℝ) / S) ≤ (((a * b + (S - 1)) / S : ℕ) : ℝ) / S := by
  have h := Nat.lt_mul_div_succ (a * b + (S - 1)) hS
  have hnat : a * b ≤ ((a * b + (S - 1)) / S) * S := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ S by omega)]
  have hr : (a : ℝ) * b ≤ (((a * b + (S - 1)) / S : ℕ) : ℝ) * S := by exact_mod_cast hnat
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  calc
    _ = ((a : ℝ) * b) / (S * S) := by ring
    _ ≤ ((((a * b + (S - 1)) / S : ℕ) : ℝ) * S) / (S * S) :=
      div_le_div_of_nonneg_right hr (by positivity)
    _ = _ := by field_simp <;> ring

theorem roundedEulerProduct_sound {S : ℕ} (hS : 0 < S) (rows : List EulerRow)
    (hv : ∀ r ∈ rows, r.Valid S) :
    (rows.map (fun r => halfEulerFactor r.prime)).prod ≤ (roundedEulerProduct S rows : ℝ) / S := by
  induction rows with
  | nil => simp [roundedEulerProduct, ne_of_gt hS]
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons]
    have hr := hv r (by simp)
    have hrs := ih (fun s hs => hv s (by simp [hs]))
    have hprod : 0 ≤ (rs.map (fun s => halfEulerFactor s.prime)).prod := by
      have hgeneral (ys : List EulerRow) (hys : ∀ s ∈ ys, s.Valid S) :
          0 ≤ (ys.map (fun s => halfEulerFactor s.prime)).prod := by
        induction ys with
        | nil => simp
        | cons t ts iht =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_nonneg (le_trans zero_le_one (halfEulerFactor_ge_one (hys t (by simp)).1))
            (iht (fun q hq => hys q (by simp [hq])))
      exact hgeneral rs (fun s hs => hv s (by simp [hs]))

    calc
      _ ≤ ((r.factorUpper : ℝ) / S) * ((roundedEulerProduct S rs : ℝ) / S) :=
        mul_le_mul (EulerRow.factor_bound hS hr) hrs hprod (by positivity)
      _ ≤ _ := rounded_mul_le hS

end BrunTitchmarsh
