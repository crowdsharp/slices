import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Totient

/- @donor: weird-coprime-multipliers | Small divisor excess preserves weirdness under coprime multiplication -/
open scoped BigOperators Classical

namespace WeirdRoughMultiples

def divisorSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

def IsWeird (n : ℕ) : Prop :=
  2 * n < divisorSum n ∧
  ∀ S : Finset ℕ, S ⊆ n.properDivisors → (∑ d ∈ S, d) ≠ n

set_option maxRecDepth 8192 in
theorem seventy_weird : IsWeird 70 := by
  refine ⟨by decide, fun S hS => ?_⟩
  have h : ∀ T ∈ (70 : ℕ).properDivisors.powerset, (∑ d ∈ T, d) ≠ 70 := by decide +kernel
  exact h S (Finset.mem_powerset.mpr hS)

/-- A coprime multiplier with sufficiently small proper-divisor sum preserves weirdness. -/
theorem weird_mul_of_small_divisor_excess {u m : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hc : Nat.Coprime u m) (hw : IsWeird u)
    (hsmall : divisorSum u * (divisorSum m - m) < m) : IsWeird (u * m) := by
  classical
  have hσ : divisorSum (u * m) = divisorSum u * divisorSum m := hc.sum_divisors_mul
  have hmσ : m ≤ divisorSum m :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self m hm.ne')
  have hpos : 0 < u * m := Nat.mul_pos hu hm
  have hσsplit : divisorSum (u * m) = divisorSum u * m + divisorSum u * (divisorSum m - m) := by
    rw [hσ, ← Nat.mul_add, Nat.add_sub_of_le hmσ]
  constructor
  · rw [hσ]
    simpa only [Nat.mul_assoc] using
      (Nat.mul_lt_mul_of_pos_right hw.1 hm).trans_le (Nat.mul_le_mul_left _ hmσ)
  · intro S hS hsum
    let A := S.filter (fun d => m ∣ d)
    let B := S.filter (fun d => ¬ m ∣ d)
    let D := A.image (fun d => d / m)
    have hD : D ⊆ u.properDivisors := by
      intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨haS, hma⟩ := Finset.mem_filter.mp ha
      obtain ⟨had, hal⟩ := Nat.mem_properDivisors.mp (hS haS)
      have he := Nat.div_mul_cancel hma
      have hlt : a / m * m < u * m := by simpa only [he] using hal
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_right hm (by simpa only [he] using had),
          Nat.lt_of_mul_lt_mul_right hlt⟩
    have hA : ∑ d ∈ A, d = (∑ d ∈ D, d) * m := by
      rw [Finset.sum_mul]
      unfold D
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun a ha => (Nat.div_mul_cancel (Finset.mem_filter.mp ha).2).symm
      · intro a ha b hb hab
        have ha' := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
        have hb' := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
        exact ha'.symm.trans ((congrArg (fun n : ℕ => n * m) hab).trans hb')
    have hAB : (∑ d ∈ A, d) + (∑ d ∈ B, d) = u * m := by
      simpa only [A, B, Finset.sum_filter_add_sum_filter_not] using hsum
    let V := (u * m).divisors.filter (fun d => m ∣ d)
    let W := (u * m).divisors.filter (fun d => ¬ m ∣ d)
    have hVS : (u.divisors.image fun d => d * m) ⊆ V := by
      intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors ha) m, hpos.ne'⟩,
          dvd_mul_left m a⟩
    have hV : divisorSum u * m ≤ ∑ d ∈ V, d := by
      have himage : (∑ d ∈ u.divisors.image (fun d => d * m), d) = divisorSum u * m := by
        rw [Finset.sum_image]
        · unfold divisorSum
          rw [Finset.sum_mul]
        · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hm h
      exact himage.symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hVS (fun _ _ _ => Nat.zero_le _))
    have hVsum : (∑ d ∈ V, d) + (∑ d ∈ W, d) = divisorSum (u * m) := by
      unfold V W divisorSum
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hBW : (∑ d ∈ B, d) ≤ ∑ d ∈ W, d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro d hd
      obtain ⟨hdS, hdm⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Nat.properDivisors_subset_divisors (hS hdS), hdm⟩
    have hBlt : (∑ d ∈ B, d) < m := by omega
    rw [hA] at hAB
    have hBdiv : m ∣ ∑ d ∈ B, d := by
      have he : (∑ d ∈ B, d) = u * m - (∑ d ∈ D, d) * m := by omega
      rw [he]
      exact Nat.dvd_sub (dvd_mul_left m u) (dvd_mul_left m _)
    have hB0 : (∑ d ∈ B, d) = 0 := Nat.eq_zero_of_dvd_of_lt hBdiv hBlt
    have he : (∑ d ∈ D, d) * m = u * m := by omega
    exact hw.2 D hD (Nat.eq_of_mul_eq_mul_right hm he)

theorem seventy_mul_weird {m : ℕ} (hm : 0 < m) (hc : Nat.Coprime 70 m)
    (hsmall : 144 * (divisorSum m - m) < m) : IsWeird (70 * m) :=
  weird_mul_of_small_divisor_excess (by decide) hm hc seventy_weird
    (by simpa [show divisorSum 70 = 144 by decide] using hsmall)

example : IsWeird (70 * 149) := seventy_mul_weird (by decide) (by decide) (by decide)

end WeirdRoughMultiples
/- @end_donor -/

namespace WeirdRoughMultiples

private theorem sum_recip_divisors (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (1 : ℝ) / (d : ℝ) = (divisorSum n : ℝ) / (n : ℝ) := by
  rw [← Nat.sum_div_divisors n (fun d : ℕ => (1 : ℝ) / (d : ℝ))]
  unfold divisorSum
  rw [Nat.cast_sum]
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hdp : 0 < d := Nat.pos_of_mem_divisors hd
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdiv) hdp
  have hm : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  field_simp
  linarith only [hm]

private theorem sum_large_divisors_eq {Y P M n : ℕ} (hY : 1 ≤ Y)
    (hcover : ∀ d : ℕ, 2 ≤ d → d ≤ Y → ¬ Nat.Coprime P d)
    (hn : n ∈ Finset.Icc 1 M) (hc : Nat.Coprime P n) :
    ((divisorSum n - n : ℕ) : ℝ) / (n : ℝ) =
      ∑ d ∈ Finset.Icc (Y + 1) M, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0 := by
  obtain ⟨hnp, hnM⟩ := Finset.mem_Icc.mp hn
  have hn0 : 0 < n := hnp
  have hσ : n ≤ divisorSum n :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self n hn0.ne')
  rw [Nat.cast_sub hσ, sub_div, div_self (by positivity), ← sum_recip_divisors n hn0,
    ← Finset.sum_filter]
  have hOne : 1 ∈ n.divisors := by simp [hn0.ne']
  rw [← Finset.sum_erase_add _ _ hOne]
  norm_num
  congr 1
  ext d
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨hd1, hd, _⟩
    have hdpos := Nat.pos_of_dvd_of_pos hd hn0
    have hdY : Y + 1 ≤ d := by
      by_contra! h
      exact hcover d (by omega) (by omega) (hc.coprime_dvd_right hd)
    exact ⟨⟨hdY, (Nat.le_of_dvd hn0 hd).trans hnM⟩, hd⟩
  · rintro ⟨⟨hdY, _⟩, hd⟩
    exact ⟨by omega, hd, hn0.ne'⟩

private theorem card_multiples_le_div (M d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card ≤ M / d := by
  have hcard : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card ≤
      (Finset.Icc 1 (M / d)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n / d)
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hpos : 0 < n := (Finset.mem_Icc.mp hn'.1).1
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hpos hn'.2) hd, Nat.div_le_div_right (Finset.mem_Icc.mp hn'.1).2⟩
    · intro a ha b hb heq
      change a / d = b / d at heq
      rw [← Nat.div_mul_cancel (Finset.mem_filter.mp ha).2,
        ← Nat.div_mul_cancel (Finset.mem_filter.mp hb).2, heq]
  simpa using hcard

private theorem reciprocal_square_window {Y M : ℕ} (hY : 0 < Y) :
    ∑ d ∈ Finset.Icc (Y + 1) M, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (Y : ℝ) := by
  by_cases hYM : Y ≤ M
  · have ht : ∑ d ∈ Finset.Icc (Y + 1) M, (1 : ℝ) / (d : ℝ) ^ 2 ≤
        1 / (Y : ℝ) - 1 / (M : ℝ) := by
      induction M, hYM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
          rw [Finset.sum_Icc_succ_top (by omega : Y + 1 ≤ M + 1)]
          have hp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
          have hstep : (1 : ℝ) / ((M : ℝ) + 1)^2 ≤ 1 / (M : ℝ) - 1 / ((M : ℝ) + 1) := by
            have : (0 : ℝ) < (M : ℝ) + 1 := by linarith
            field_simp
            linarith
          push_cast
          linarith only [ih, hstep]
    exact ht.trans (sub_le_self _ (by positivity))
  · rw [Finset.Icc_eq_empty (by omega : ¬Y + 1 ≤ M), Finset.sum_empty]
    positivity

set_option maxRecDepth 8192 in
private theorem reciprocal_square_coprime_thirty (M : ℕ) :
    ∑ d ∈ (Finset.Icc 5401 M).filter (Nat.Coprime 30), (1 : ℝ) / (d : ℝ)^2 ≤
      8 / (900 * 179) := by
  let D := (Finset.Icc 5401 M).filter (Nat.Coprime 30)
  let R := (Finset.range 30).filter (Nat.Coprime 30)
  let f (d : ℕ) : ℕ × ℕ := (d / 30, d % 30)
  let w (a : ℕ × ℕ) : ℝ := (1 / (a.1 : ℝ)^2) / 900
  have hR : R.card = 8 := by decide
  have hsub : D.image f ⊆ (Finset.Icc 180 M) ×ˢ R := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hd', hcop⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd'
    change (d / 30, d % 30) ∈ (Finset.Icc 180 M) ×ˢ R
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    change Nat.Coprime 30 (d % 30)
    rw [Nat.Coprime, Nat.gcd_comm 30 (d % 30), ← Nat.gcd_rec 30 d]
    exact hcop
  have hinj : Set.InjOn f D := by
    intro a _ b _ h
    have hq := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    change a / 30 = b / 30 at hq
    change a % 30 = b % 30 at hr
    omega
  change ∑ d ∈ D, (1 : ℝ) / (d : ℝ)^2 ≤ _
  calc
    _ ≤ ∑ d ∈ D, w (f d) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hq : (0 : ℝ) < ((d / 30 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d / 30 by omega)
      have hle : (30 : ℝ) * ((d / 30 : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show 30 * (d / 30) ≤ d by omega)
      change 1 / (d : ℝ)^2 ≤ (1 / ((d / 30 : ℕ) : ℝ)^2) / 900
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [sq_nonneg ((d : ℝ) - 30 * ((d / 30 : ℕ) : ℝ)),
        mul_nonneg hq.le (sub_nonneg.mpr hle)]
    _ = ∑ a ∈ D.image f, w a := (Finset.sum_image hinj).symm
    _ ≤ ∑ a ∈ (Finset.Icc 180 M) ×ˢ R, w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by dsimp [w]; positivity)
    _ = (8 / 900) * ∑ k ∈ Finset.Icc 180 M, (1 : ℝ) / (k : ℝ)^2 := by
      rw [Finset.sum_product, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [w, Finset.sum_const, nsmul_eq_mul, hR, Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      have htail := reciprocal_square_window (M := M) (Y := 179) (by decide)
      calc
        _ ≤ (8 / 900 : ℝ) * (1 / (179 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left htail (by norm_num)
        _ = _ := by norm_num

def badMultipliers (P M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun m => Nat.Coprime P m ∧ m ≤ 144 * (divisorSum m - m)

/-- Uniform Markov bound for the exceptional rough multipliers. -/
theorem bad_multipliers_upper (P M : ℕ) (h30 : 30 ∣ P)
    (hcover : ∀ d : ℕ, 2 ≤ d → d ≤ 5400 → ¬ Nat.Coprime P d) :
    ((badMultipliers P M).card : ℝ) ≤ (144 * 8 / (900 * 179) : ℝ) * (M : ℝ) := by
  classical
  let B := badMultipliers P M
  let D := (Finset.Icc 5401 M).filter (Nat.Coprime 30)
  have hweight : ((B.card : ℝ) / 144) ≤
      ∑ m ∈ B, ∑ d ∈ D, if d ∣ m then (1 : ℝ) / (d : ℝ) else 0 := by
    rw [show (B.card : ℝ) / 144 = ∑ _ ∈ B, (1 : ℝ) / 144 by simp [div_eq_mul_inv]]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn, hcop, hbad⟩ := Finset.mem_filter.mp hn
    have hfull :
        (∑ d ∈ D, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0) =
          ∑ d ∈ Finset.Icc 5401 M, if d ∣ n then (1 : ℝ) / (d : ℝ) else 0 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hdnot
      have hnd : ¬d ∣ n := fun hdvd => hdnot (Finset.mem_filter.mpr
        ⟨hd, (hcop.coprime_dvd_right hdvd).coprime_dvd_left h30⟩)
      simp only [ite_eq_right hnd]
    rw [hfull, ← sum_large_divisors_eq (by decide : 1 ≤ 5400) hcover hn hcop]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast ((Finset.mem_Icc.mp hn).1)
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 144) hn0).2
    have hc : (n : ℝ) ≤ 144 * ((divisorSum n - n : ℕ) : ℝ) := by exact_mod_cast hbad
    simpa only [one_mul, mul_one, mul_comm] using hc
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have htotal :
      (∑ m ∈ B, ∑ d ∈ D, if d ∣ m then (1 : ℝ) / (d : ℝ) else 0)
        ≤ (M : ℝ) * (8 / (900 * 179)) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ d ∈ D, (M : ℝ) * (1 / (d : ℝ)^2) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
        have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
        have hBsub : B ⊆ Finset.Icc 1 M := fun _ hm => (Finset.mem_filter.mp hm).1
        calc
          _ ≤ ∑ m ∈ Finset.Icc 1 M, if d ∣ m then (1 : ℝ) / (d : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun m _ _ => by split <;> positivity)
          _ = (((Finset.Icc 1 M).filter (fun n => d ∣ n)).card : ℝ) * (1 / (d : ℝ)) := by
            rw [← Finset.sum_filter]
            simp [div_eq_mul_inv]
          _ ≤ ((M / d : ℕ) : ℝ) * (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_multiples_le_div M d hd0) (by positivity)
          _ ≤ (M : ℝ) * (1 / (d : ℝ)^2) := by
            rw [show (M : ℝ) * (1 / (d : ℝ)^2) =
                ((M : ℝ) / (d : ℝ)) * (1 / (d : ℝ)) by ring]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply (le_div_iff₀ hdR).2
            exact_mod_cast Nat.div_mul_le_self M d
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (reciprocal_square_coprime_thirty M) hM
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ ((M : ℝ) * (8 / (900 * 179))) * 144 :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 144)).mp (hweight.trans htotal)
    _ = _ := by ring

private def rough (P M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun m => Nat.Coprime P m)

private theorem rough_period_lower (P M : ℕ) (hP : 1 < P) :
    (M / P) * P.totient ≤ (rough P M).card := by
  let R := (Finset.range P).filter (fun r => Nat.Coprime P r)
  have hR : R.card = P.totient := (Nat.totient_eq_card_coprime P).symm
  have hPP : 0 < P := by omega
  rw [← Finset.card_range (M / P), ← hR, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a : ℕ × ℕ => a.1 * P + a.2)
  · rintro ⟨i, r⟩ h
    obtain ⟨hi, hr⟩ := Finset.mem_product.mp h
    have hi' := Finset.mem_range.mp hi
    change i < M / P at hi'
    obtain ⟨hr, hcop⟩ := Finset.mem_filter.mp hr
    have hrlo : 0 < r := by
      by_contra! h
      have hr0 : r = 0 := by omega
      simp [hr0, Nat.Coprime] at hcop
      omega
    have hrhi : r < P := Finset.mem_range.mp hr
    have hmul : (i + 1) * P ≤ M :=
      (Nat.mul_le_mul_right P (Nat.succ_le_iff.mpr hi')).trans (Nat.div_mul_le_self M P)
    change i * P + r ∈ rough P M
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · rw [Nat.add_mul] at hmul
      omega
    · simpa only [Nat.add_comm r] using (Nat.coprime_add_mul_right_right P r i).mpr hcop
  · rintro ⟨i, a⟩ ha ⟨j, b⟩ hb he
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).1
    change i * P + a = j * P + b at he
    have hmod (i a : ℕ) (ha : a < P) : (i * P + a) % P = a := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
    have hab : a = b := (hmod i a ha').symm.trans ((congrArg (· % P) he).trans (hmod j b hb'))
    subst b
    have hij : i = j := Nat.eq_of_mul_eq_mul_right hPP (Nat.add_right_cancel he)
    subst j
    rfl

/-- The density argument separated from the finite totient calculation for the
chosen roughness modulus. -/
theorem weird_density_from_rough_modulus (P : ℕ) (hP : 1 < P)
    (h70 : 70 ∣ P) (h30 : 30 ∣ P) (hphi : (6527 / 100000 : ℝ) * (P : ℝ) ≤ (P.totient : ℝ))
    (hcover : ∀ d : ℕ, 2 ≤ d → d ≤ 5400 → ¬ Nat.Coprime P d) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (83 / 100000 : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n => IsWeird n)).card : ℝ) / (N : ℝ) := by
  classical
  refine ⟨100000000 * P, ?_⟩
  intro N hN
  let M := N / 70
  let G := (rough P M).filter (fun m => 144 * (divisorSum m - m) < m)
  have hPP : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hNP : (100000000 : ℝ) * (P : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hR := rough_period_lower P M hP
  have hR' : ((M / P : ℕ) : ℝ) * (P.totient : ℝ) ≤ ((rough P M).card : ℝ) := by
    exact_mod_cast hR
  have hMP : (M : ℝ) ≤ ((M / P : ℕ) : ℝ) * (P : ℝ) + P := by
    have hmod := Nat.mod_lt M (show 0 < P by omega)
    have heq := Nat.mod_add_div M P
    have hn : M ≤ (M / P) * P + P := by rw [Nat.mul_comm]; omega
    exact_mod_cast hn
  have hrough : (6527 / 100000 : ℝ) * (M : ℝ) - P ≤ ((rough P M).card : ℝ) := by
    have hphim := mul_le_mul_of_nonneg_left hphi (Nat.cast_nonneg (M / P))
    have hMP' := mul_le_mul_of_nonneg_left hMP (by norm_num : (0 : ℝ) ≤ 3/50)
    linarith only [hR', hphim, hMP', hPP]
  have hcard :
      G.card + (badMultipliers P M).card = (rough P M).card := by
    have he : badMultipliers P M =
        (rough P M).filter (fun m => ¬144 * (divisorSum m - m) < m) := by
      ext m
      simp only [badMultipliers, rough, Finset.mem_filter, not_lt]
      tauto
    rw [he]
    exact Finset.card_filter_add_card_filter_not _
  have hcast : (G.card : ℝ) + ((badMultipliers P M).card : ℝ) = ((rough P M).card : ℝ) := by
    exact_mod_cast hcard
  have hbad := bad_multipliers_upper P M h30 hcover
  have hG : (58119 / 1000000 : ℝ) * (M : ℝ) - (P : ℝ) ≤ (G.card : ℝ) := by
    linarith only [hrough, hcast, hbad]
  have hcount :
      G.card ≤ ((Finset.Icc 1 N).filter fun n => IsWeird n).card := by
    apply Finset.card_le_card_of_injOn (fun m : ℕ => 70 * m)
    · intro m hm
      obtain ⟨hm0, hsmall⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hcop⟩ := Finset.mem_filter.mp hm0
      obtain ⟨hmp, hmM⟩ := Finset.mem_Icc.mp hm1
      change (70 * m) ∈ (Finset.Icc 1 N).filter (fun n => IsWeird n)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩,
        seventy_mul_weird hmp (hcop.coprime_dvd_left h70) hsmall⟩
      exact (Nat.mul_le_mul_left 70 hmM).trans (by simpa [Nat.mul_comm] using Nat.div_mul_le_self N 70)
    · intro a _ b _ h
      change 70 * a = 70 * b at h
      omega
  have hNle : (N : ℝ) ≤ 70 * ((M : ℝ) + 1) := by
    exact_mod_cast (show N ≤ 70 * (M + 1) by
      have hmod := Nat.mod_lt N (by decide : 0 < 70)
      have heq := Nat.mod_add_div N 70
      dsimp only [M]
      omega)
  apply (le_div_iff₀ hN0).2
  have hcount' : (G.card : ℝ) ≤ (((Finset.Icc 1 N).filter fun n => IsWeird n).card : ℝ) := by
    exact_mod_cast hcount
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  linarith only [hNle, hcount', hNP, hG, hP1]

#print axioms weird_mul_of_small_divisor_excess
#print axioms seventy_mul_weird
#print axioms bad_multipliers_upper
#print axioms weird_density_from_rough_modulus

end WeirdRoughMultiples


namespace WeirdRoughMultiples

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def candidateList : List ℕ :=
  (List.range 5401).filter
    (fun d => Nat.ble 2 d && (smallPrimes.contains d || (d.gcd 40729680599249024150621323470 == 1)))

private theorem candidate_mem (d : ℕ) :
    d ∈ candidateList ↔ d < 5401 ∧ 2 ≤ d ∧ (d ∈ smallPrimes ∨ Nat.Coprime d 40729680599249024150621323470) := by
  simp [candidateList, Nat.Coprime]

private theorem candidate_nodup : candidateList.Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem prime_factors_subset_candidates :
    (Nat.factorial 5400).primeFactors ⊆ candidateList.toFinset := by
  intro d hd
  have hp := Nat.prime_of_mem_primeFactors hd
  have hle := hp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hd)
  rw [List.mem_toFinset, candidate_mem]
  refine ⟨by omega, hp.two_le, ?_⟩
  by_cases h : d ∣ 40729680599249024150621323470
  · left
    have hm : d ∈ (40729680599249024150621323470 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, by decide⟩
    have hprod : (∏ p ∈ smallPrimes.toFinset, p) = 40729680599249024150621323470 := by decide
    rw [← hprod, Nat.primeFactors_prod] at hm
    · exact List.mem_toFinset.mp hm
    · intro p hp
      have hmem := List.mem_toFinset.mp hp
      simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact Or.inr (hp.coprime_iff_not_dvd.mpr h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3200000 in
private theorem candidate_product_certificate :
    6527 * candidateList.prod ≤ 100000 * (candidateList.map fun d => d - 1).prod := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
private theorem candidate_product_lower :
    (6527 / 100000 : ℚ) ≤ ∏ d ∈ candidateList.toFinset, (1 - (d : ℚ)⁻¹) := by
  have hN :
      6527 * (∏ d ∈ candidateList.toFinset, d) ≤ 100000 * (∏ d ∈ candidateList.toFinset, (d - 1)) := by
    rw [List.prod_toFinset _ candidate_nodup, List.prod_toFinset _ candidate_nodup]
    change 6527 * (List.map id candidateList).prod ≤ 100000 * (candidateList.map fun d => d - 1).prod
    rw [List.map_id]
    exact candidate_product_certificate
  have hprod :
      (∏ d ∈ candidateList.toFinset, (1 - (d : ℚ)⁻¹)) =
        (∏ d ∈ candidateList.toFinset, ((d - 1 : ℕ) : ℚ)) /
          (∏ d ∈ candidateList.toFinset, (d : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro d hd
    have hd2 := ((candidate_mem d).mp (List.mem_toFinset.mp hd)).2.1
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  rw [hprod]
  have hpos : 0 < ∏ d ∈ candidateList.toFinset, (d : ℚ) := by
    apply Finset.prod_pos
    intro d hd
    exact_mod_cast (show 0 < d by have := ((candidate_mem d).mp (List.mem_toFinset.mp hd)).2.1; omega)
  apply (le_div_iff₀ hpos).2
  have hR : (6527 : ℚ) * (∏ d ∈ candidateList.toFinset, (d : ℚ)) ≤
      100000 * (∏ d ∈ candidateList.toFinset, ((d - 1 : ℕ) : ℚ)) := by
    have hcast :
        ((6527 * (∏ d ∈ candidateList.toFinset, d) : ℕ) : ℚ) ≤
        ((100000 * (∏ d ∈ candidateList.toFinset, (d - 1)) : ℕ) : ℚ) := Nat.cast_le.mpr hN
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_ofNat] using hcast
  linarith only [hR]

theorem factorial_totient_lower :
    (6527 / 100000 : ℝ) * (Nat.factorial 5400 : ℝ) ≤ ((Nat.factorial 5400).totient : ℝ) := by
  let P := Nat.factorial 5400
  have hcore :
      (6527 / 100000 : ℚ) ≤ ∏ d ∈ P.primeFactors, (1 - (d : ℚ)⁻¹) := by
    apply candidate_product_lower.trans
    apply Finset.prod_le_prod_of_subset_of_le_one₀ prime_factors_subset_candidates
    · intro d hd
      have hd2 : (1 : ℚ) ≤ d := by
        exact_mod_cast (show 1 ≤ d by have := ((candidate_mem d).mp (List.mem_toFinset.mp hd)).2.1; omega)
      exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr hd2)
    · intro d _ _
      exact sub_le_self _ (by positivity)
  have hb := (mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg P : (0 : ℚ) ≤ P)).trans_eq
    (Nat.totient_eq_mul_prod_factors P).symm
  have hc : (P : ℝ) * (6527 / 100000 : ℝ) ≤ (P.totient : ℝ) := by
    have hcast : (((P : ℚ) * (6527 / 100000 : ℚ)) : ℝ) ≤ ((P.totient : ℚ) : ℝ) :=
      Rat.cast_le.mpr hb
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hcast
  simpa only [mul_comm (P : ℝ)] using hc

#print axioms factorial_totient_lower

end WeirdRoughMultiples

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Benkoski-Erdős (1974) lower bound `c` on the natural density
    of weird numbers (abundant integers `n` that cannot be written as a sum of distinct proper divisors). -/
def B22WeirdNumberDensityLowerBound (c : ℝ) : Prop :=
  let isWeird (n : ℕ) : Prop :=
    2 * n < ∑ d ∈ n.divisors, d ∧
    ∀ S ⊆ n.properDivisors, (∑ d ∈ S, d) ≠ n
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    c - ε ≤ (((Finset.Icc 1 N).filter (fun n => isWeird n)).card : ℝ) / (N : ℝ)


theorem target_bound : B22WeirdNumberDensityLowerBound (83 / 100000) := by
  unfold B22WeirdNumberDensityLowerBound
  dsimp only
  let P := Nat.factorial 5400
  have hP0 : 0 < P := Nat.factorial_pos _
  have hP : 1 < P :=
    Nat.le_of_dvd hP0 (Nat.dvd_factorial (by decide : 0 < 2) (by decide : 2 ≤ 5400))
  have h70 : 70 ∣ P := Nat.dvd_factorial (by decide) (by decide)
  have h30 : 30 ∣ P := Nat.dvd_factorial (by decide) (by decide)
  have hcover (d : ℕ) (hd2 : 2 ≤ d) (hd : d ≤ 5400) : ¬Nat.Coprime P d := by
    intro hc
    have hdP : d ∣ P := Nat.dvd_factorial (by omega : 0 < d) hd
    rw [Nat.Coprime, Nat.gcd_eq_right hdP] at hc
    omega
  obtain ⟨N₀, hN₀⟩ :=
    WeirdRoughMultiples.weird_density_from_rough_modulus P hP h70 h30
      WeirdRoughMultiples.factorial_totient_lower hcover
  intro ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have hbound := (sub_le_self (83 / 100000 : ℝ) hε.le).trans (hN₀ N hN)
  convert hbound using 1
  apply congrArg (fun T : Finset ℕ => (T.card : ℝ) / (N : ℝ))
  ext n
  simp only [Finset.mem_filter, WeirdRoughMultiples.IsWeird, WeirdRoughMultiples.divisorSum]
  exact (@Finset.mem_filter ℕ
    (fun x => 2 * x < ∑ d ∈ x.divisors, d ∧
      ∀ S ⊆ x.properDivisors, (∑ d ∈ S, d) ≠ x)
    (fun _ => Classical.propDecidable _) (Finset.Icc 1 N) n).symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
