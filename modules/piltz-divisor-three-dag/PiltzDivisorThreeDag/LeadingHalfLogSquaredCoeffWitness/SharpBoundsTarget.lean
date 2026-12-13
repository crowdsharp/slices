import PiltzDivisorThreeDag.Specs
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace PiltzDivisorThreeDag.LeadingHalfLogSquaredCoeffWitness

private theorem log_sum_half_square (N : ℕ) (hN : 1 ≤ N) :
    let S := ∑ k ∈ Finset.Icc 1 N, (Real.log (N : ℝ) - Real.log (k : ℝ)) / (k : ℝ)
    (Real.log (N : ℝ)) ^ 2 / 2 ≤ S ∧ S ≤ (Real.log (N : ℝ)) ^ 2 / 2 + Real.log N := by
  let f (x : ℝ) := (Real.log N - Real.log x) / x
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hxPos {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) N) : 0 < x := zero_lt_one.trans_le hx.1
  have hnonneg {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) N) : 0 ≤ f x :=
    div_nonneg (sub_nonneg.mpr (Real.log_le_log (hxPos hx) hx.2)) (hxPos hx).le
  have hanti : AntitoneOn f (Set.Icc (1 : ℝ) N) := by
    intro x hx y hy hxy
    calc
      f y ≤ (Real.log N - Real.log y) / x :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.log_le_log (hxPos hy) hy.2))
          (hxPos hx) hxy
      _ ≤ f x :=
        div_le_div_of_nonneg_right (sub_le_sub_left (Real.log_le_log (hxPos hx) hxy) _)
          (hxPos hx).le
  have hcont : ContinuousOn Real.log (Set.Icc (1 : ℝ) N) :=
    fun x hx => (Real.continuousAt_log (hxPos hx).ne').continuousWithinAt
  have hint : IntervalIntegrable f MeasureTheory.volume 1 (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hNr
    exact (continuousOn_const.sub hcont).div continuousOn_id (fun x hx => (hxPos hx).ne')
  have hval : (∫ x in (1 : ℝ)..(N : ℝ), f x) = (Real.log (N : ℝ)) ^ 2 / 2 := by
    let F (x : ℝ) := Real.log N * Real.log x - (Real.log x)^2 / 2
    have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (1 : ℝ) N) : HasDerivAt F (f x) x := by
      rw [Set.uIcc_of_le hNr] at hx
      have hg := Real.hasDerivAt_log (hxPos hx).ne'
      convert (hg.const_mul (Real.log N)).sub ((hg.pow 2).div_const 2) using 1
      simp [f, div_eq_mul_inv]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F]
    ring
  have hl := AntitoneOn.integral_le_sum_Ico hN (by simpa using hanti)
  have hu := AntitoneOn.sum_le_integral_Ico hN (by simpa using hanti)
  simp only [Nat.cast_one] at hl hu
  rw [hval] at hl hu
  change _ ≤ (∑ k ∈ Finset.Icc 1 N, f k) ∧ _ ≤ _
  constructor
  · refine hl.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
    · intro k hk _
      have hr := Finset.mem_Icc.mp hk
      exact hnonneg ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
  · have hs : ∑ k ∈ Finset.Ico 1 N, f (↑(k + 1) : ℝ) = ∑ k ∈ Finset.Icc 2 N, f k := by
      rw [Finset.sum_Ico_add' (fun k : ℕ => f (k : ℝ)) 1 N 1, Finset.Ico_add_one_right_eq_Icc]
    have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hzero : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    rw [hset, Finset.sum_insert hzero, ← hs]
    simp only [Nat.cast_one, Real.log_one, sub_zero, div_one]
    linarith only [hu]

private theorem hyperbola : Specs.TernaryHyperbolaOrderedTriplesWitnessSpec := by
  intro N _
  let P (n : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ab => n % (ab.1 * ab.2) = 0)
  let D := (Finset.Icc 1 N).sigma P
  let T := (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
    (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2 ≤ N)
  change ∑ n ∈ Finset.Icc 1 N, (P n).card = T.card
  rw [← Finset.card_sigma]
  change D.card = T.card
  have hdata {q : Σ _ : ℕ, ℕ × ℕ} (hq : q ∈ D) :
      (1 ≤ q.1 ∧ q.1 ≤ N) ∧
        (1 ≤ q.2.1 ∧ q.2.1 ≤ q.1) ∧
        (1 ≤ q.2.2 ∧ q.2.2 ≤ q.1) ∧ q.2.1 * q.2.2 ∣ q.1 := by
    have hd := Finset.mem_sigma.mp hq
    have hp := Finset.mem_filter.mp hd.2
    have hab := Finset.mem_product.mp hp.1
    exact ⟨Finset.mem_Icc.mp hd.1, Finset.mem_Icc.mp hab.1, Finset.mem_Icc.mp hab.2,
      Nat.dvd_of_mod_eq_zero hp.2⟩
  let f (q : Σ _ : ℕ, ℕ × ℕ) : ℕ × ℕ × ℕ :=
    (q.2.1, q.2.2, q.1 / (q.2.1 * q.2.2))
  refine Finset.card_bij (fun q _ => f q) ?_ ?_ ?_
  · intro q hq
    obtain ⟨⟨hn, hnN⟩, ⟨ha, han⟩, ⟨hb, hbn⟩, hd⟩ := hdata hq
    have hp : 0 < q.2.1 * q.2.2 := Nat.mul_pos (by omega) (by omega)
    have hle := Nat.le_of_dvd (by omega : 0 < q.1) hd
    have hc : 1 ≤ q.1 / (q.2.1 * q.2.2) := Nat.div_pos hle hp
    have hcN := (Nat.div_le_self q.1 (q.2.1 * q.2.2)).trans hnN
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha, han.trans hnN⟩, Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hb, hbn.trans hnN⟩, Finset.mem_Icc.mpr ⟨hc, hcN⟩⟩⟩, ?_⟩
    change q.2.1 * q.2.2 * (q.1 / (q.2.1 * q.2.2)) ≤ N
    rwa [Nat.mul_div_cancel' hd]
  · rintro ⟨n,a,b⟩ hq ⟨m,c,d⟩ hr he
    have ha : a = c := congrArg Prod.fst he
    have hb : b = d := congrArg (fun p => p.2.1) he
    subst c
    subst d
    have hdiv : n / (a * b) = m / (a * b) := congrArg (fun p => p.2.2) he
    have h₁ : a * b ∣ n := (hdata hq).2.2.2
    have h₂ : a * b ∣ m := (hdata hr).2.2.2
    have hnm : n = m := by
      calc
        n = a * b * (n / (a * b)) := (Nat.mul_div_cancel' h₁).symm
        _ = a * b * (m / (a * b)) := congrArg _ hdiv
        _ = m := Nat.mul_div_cancel' h₂
    subst m
    rfl
  · rintro ⟨a,b,c⟩ hp
    have hm := Finset.mem_filter.mp hp
    obtain ⟨haN, hp'⟩ := Finset.mem_product.mp hm.1
    obtain ⟨hbN, hcN⟩ := Finset.mem_product.mp hp'
    have ha : 0 < a := (Finset.mem_Icc.mp haN).1
    have hb : 0 < b := (Finset.mem_Icc.mp hbN).1
    have hc : 0 < c := (Finset.mem_Icc.mp hcN).1
    let n := a * b * c
    have hn : 0 < n := Nat.mul_pos (Nat.mul_pos ha hb) hc
    have han : a ≤ n := (Nat.le_mul_of_pos_right a hb).trans (Nat.le_mul_of_pos_right _ hc)
    have hbn : b ≤ n := (Nat.le_mul_of_pos_left b ha).trans (Nat.le_mul_of_pos_right _ hc)
    have hmod : n % (a * b) = 0 := Nat.mod_eq_zero_of_dvd ⟨c, rfl⟩
    refine ⟨⟨n,a,b⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hn, hm.2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, han⟩,
          Finset.mem_Icc.mpr ⟨hb, hbn⟩⟩, hmod⟩⟩, ?_⟩
    change (a, b, a * b * c / (a * b)) = (a,b,c)
    rw [Nat.mul_div_cancel_left _ (Nat.mul_pos ha hb)]

private theorem floor_count (N : ℕ) (hN : 1 ≤ N) :
    Specs.ternaryDivisorSum N = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), N / (a * b) := by
  have hboole {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ a ∈ s, if p a then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) p s)
  rw [hyperbola N hN, hboole]
  rw [Finset.sum_product _ _ (fun q : ℕ × ℕ × ℕ => if q.1 * q.2.1 * q.2.2 ≤ N then 1 else 0)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_product _ _ (fun q : ℕ × ℕ => if a * q.1 * q.2 ≤ N then 1 else 0)]
  have h₁ : 0 < a := (Finset.mem_Icc.mp ha).1
  have hsub : Finset.Icc 1 (N / a) ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc (le_refl _) (Nat.div_le_self _ _)
  calc
    _ = ∑ b ∈ Finset.Icc 1 (N / a), ∑ c ∈ Finset.Icc 1 N,
        (if a * b * c ≤ N then 1 else 0 : ℕ) := by
      symm
      refine Finset.sum_subset hsub ?_
      intro b hb hOut
      apply Finset.sum_eq_zero
      intro c hc
      apply ite_eq_right
      intro hle
      have hb' : b ≤ N / a := (Nat.le_div_iff_mul_le h₁).mpr
        (by rw [Nat.mul_comm b a]; exact (Nat.le_mul_of_pos_right _ (Finset.mem_Icc.mp hc).1).trans hle)
      exact hOut (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, hb'⟩)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← hboole]
      have hpos := Nat.mul_pos h₁ (Finset.mem_Icc.mp hb).1
      have hfilter : (Finset.Icc 1 N).filter (fun c => a * b * c ≤ N) =
          Finset.Icc 1 (N / (a * b)) := by
        ext c
        simp only [Finset.mem_Icc, Finset.mem_filter]
        rw [Nat.mul_comm (a * b) c, ← Nat.le_div_iff_mul_le hpos]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Nat.div_le_self _ _)⟩, h.2⟩⟩
      rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel]

private theorem harmonic_Icc (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) = (harmonic n : ℝ) := by
  unfold harmonic
  push_cast
  rw [← Nat.Ico_zero_eq_range]
  simp_rw [← Nat.cast_succ]
  rw [Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ)⁻¹) 0 n 1,
    Finset.Ico_add_one_right_eq_Icc, zero_add]

private theorem div_floor_bounds (N b : ℕ) :
    (N : ℝ) / b - 1 ≤ ((N / b : ℕ) : ℝ) ∧ ((N / b : ℕ) : ℝ) ≤ (N : ℝ) / b := by
  have h := Nat.lt_floor_add_one ((N : ℝ) / b)
  rw [Nat.floor_div_eq_div] at h
  exact ⟨by linarith, Nat.cast_div_le⟩

private theorem floor_row_bounds (N a : ℕ) (ha : 1 ≤ a) (hN : a ≤ N) :
    let x := (N : ℝ) / a
    let D := (∑ b ∈ Finset.Icc 1 (N / a), ((N / (a * b) : ℕ) : ℝ))
    x * (Real.log x - 1) ≤ D ∧ D ≤ x * (1 + Real.log x) := by
  let x := (N : ℝ) / a
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hx : 1 ≤ x := (le_div_iff₀ ha').mpr (by simp; exact_mod_cast hN)
  have hcanon (b : ℕ) : (N : ℝ) / (↑(a * b) : ℝ) = x * (b : ℝ)⁻¹ := by
    simp [x, Nat.cast_mul, div_eq_mul_inv, mul_assoc, mul_comm]
  have hlo :
      x * (harmonic (N / a) : ℝ) - (N / a : ℕ) ≤
        ∑ b ∈ Finset.Icc 1 (N / a), ((N / (a * b) : ℕ) : ℝ) := by
    rw [← harmonic_Icc, Finset.mul_sum]
    have hcard : (∑ _ ∈ Finset.Icc 1 (N / a), (1 : ℝ)) = (N / a : ℕ) := by simp
    rw [← hcard, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun b _ => by rw [← hcanon]; exact (div_floor_bounds N (a*b)).1)
  have hhi :
      (∑ b ∈ Finset.Icc 1 (N / a), ((N / (a * b) : ℕ) : ℝ)) ≤
        x * (harmonic (N / a) : ℝ) := by
    rw [← harmonic_Icc, Finset.mul_sum]
    exact Finset.sum_le_sum (fun b _ => by rw [← hcanon]; exact (div_floor_bounds N (a*b)).2)
  have hlh := log_le_harmonic_floor x (by linarith)
  have huh := harmonic_floor_le_one_add_log x hx
  rw [show ⌊x⌋₊ = N / a from Nat.floor_div_eq_div N a] at hlh huh
  have hc : ((N / a : ℕ) : ℝ) ≤ x := Nat.cast_div_le
  have hx₀ : 0 ≤ x := by linarith
  refine ⟨?_, hhi.trans (mul_le_mul_of_nonneg_left huh hx₀)⟩
  calc
    _ = x * Real.log x - x := by ring
    _ ≤ x * (harmonic (N / a) : ℝ) - (N / a : ℕ) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hlh hx₀) hc
    _ ≤ _ := hlo

private theorem ternary_divisor_band (N : ℕ) (hN : 1 ≤ N) :
    let S := ∑ a ∈ Finset.Icc 1 N, (Real.log (N : ℝ) - Real.log (a : ℝ)) / (a : ℝ)
    (N : ℝ) * (S - (harmonic N : ℝ)) ≤ (Specs.ternaryDivisorSum N : ℝ) ∧
      (Specs.ternaryDivisorSum N : ℝ) ≤ (N : ℝ) * (S + (harmonic N : ℝ)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [floor_count N hN]
  push_cast
  rw [← harmonic_Icc]
  simp only [mul_sub, mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro a ha
    have ha' : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    have h := (floor_row_bounds N a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2).1
    rw [Real.log_div hNp.ne' ha'.ne'] at h
    convert h using 1
    ring
  · apply Finset.sum_le_sum
    intro a ha
    have ha' : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    have h := (floor_row_bounds N a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2).2
    rw [Real.log_div hNp.ne' ha'.ne'] at h
    convert h using 1
    ring

private theorem leading_from_log_error
    (hcoarse : ∀ N : ℕ, 2 ≤ N →
      |(Specs.ternaryDivisorSum N : ℝ) / (N : ℝ) - (Real.log (N : ℝ))^2 / 2| ≤
        2 * (1 + Real.log (N : ℝ))) :
    Specs.LeadingHalfLogSquaredCoeffWitnessSpec := by
  intro c2 c1 c0 C h
  by_contra hne
  let d := c2 - (1 / 2 : ℝ)
  let A := 2 + |C| + |c1| + |c0|
  let T := 2 + 2 * A / |d|
  have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 1 < T := by
    dsimp [T]
    have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) hd.le
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 : ℝ) (Real.exp T))
  have hN₂ : 2 ≤ N := by
    have hh : (2 : ℝ) ≤ N := (le_max_left _ _).trans hN.le
    exact_mod_cast hh
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let l := Real.log (N : ℝ)
  have hl : T < l := by
    exact (Real.lt_log_iff_exp_lt hN₀).mpr ((le_max_right _ _).trans_lt hN)
  have hl₁ : 1 < l := hT.trans hl
  let D : ℝ := Specs.ternaryDivisorSum N
  let P := c2*l^2 + c1*l + c0
  let E₁ := D / (N : ℝ) - P
  let E₂ := D / (N : ℝ) - l^2 / 2
  have hE₂ : |E₂| ≤ 2 * (1 + l) := hcoarse N hN₂
  have hE₁ : |E₁| ≤ |C| := by
    have hr : (N : ℝ) ^ (5 / 6 : ℝ) ≤ (N : ℝ) := by
      have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : (1 : ℕ) ≤ N)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁
        (by norm_num : (5 / 6 : ℝ) ≤ 1)
    have heq : E₁ = (D - N * P) / N := by
      unfold E₁
      field_simp
    rw [heq, abs_div, abs_of_pos hN₀]
    apply (div_le_iff₀ hN₀).mpr
    calc
      |D - ↑N * P| ≤ C * (N : ℝ) ^ (5 / 6 : ℝ) := h N hN₂
      _ ≤ |C| * (N : ℝ) ^ (5 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hN₀.le _)
      _ ≤ |C| * N := mul_le_mul_of_nonneg_left hr (abs_nonneg C)
  have hid : d*l^2 = E₂ - E₁ - c1*l - c0 := by
    dsimp [d, E₂, E₁, P]
    ring
  have hineq : |d| * l^2 ≤ A * (1+l) := by
    calc
      |d| * l^2 = |d*l^2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg l)]
      _ = |E₂ - E₁ - c1*l - c0| := by rw [hid]
      _ ≤ |E₂| + |E₁| + |c1| * l + |c0| := by
        rw [show |c1| * l = |c1*l| by rw [abs_mul, abs_of_pos (by linarith : 0 < l)]]
        simp only [sub_eq_add_neg]
        have h1 := abs_add_le (E₂ + -E₁ + -(c1*l)) (-c0)
        have h2 := abs_add_le (E₂ + -E₁) (-(c1*l))
        have h3 := abs_add_le E₂ (-E₁)
        simp only [abs_neg] at h1 h2 h3
        linarith
      _ ≤ A * (1+l) := by
        dsimp [A]
        nlinarith [mul_nonneg (abs_nonneg C) (show 0 ≤ l by linarith),
          mul_nonneg (abs_nonneg c0) (show 0 ≤ l by linarith), abs_nonneg c1]
  have ha : 2*A < l * |d| := by
    have h₁ : 2*A / |d| < l := by dsimp [T] at hl; linarith
    exact (div_lt_iff₀ hd).mp h₁
  have hbad : A * (1+l) < |d| * l^2 := by
    calc
      _ ≤ A * (2*l) := mul_le_mul_of_nonneg_left (by linarith) hA
      _ = (2*A)*l := by ring
      _ < (l * |d|)*l := mul_lt_mul_of_pos_right ha (by linarith)
      _ = _ := by ring
  exact (not_lt_of_ge hineq) hbad
theorem leading_half_log2_piltz_ok : PiltzDivisorThreeDag.Specs.LeadingHalfLogSquaredCoeffWitnessSpec := by
  apply leading_from_log_error
  intro N hN
  have hN₁ : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN₁)
  have hS := log_sum_half_square N hN₁
  have hD := ternary_divisor_band N hN₁
  have hH := harmonic_le_one_add_log N
  dsimp only at hS hD
  let S : ℝ := ∑ a ∈ Finset.Icc 1 N, (Real.log (N : ℝ) - Real.log (a : ℝ)) / (a : ℝ)
  have hl : S - (harmonic N : ℝ) ≤ (Specs.ternaryDivisorSum N : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hNp).mpr (by rw [mul_comm]; exact hD.1)
  have hu : (Specs.ternaryDivisorSum N : ℝ) / (N : ℝ) ≤ S + (harmonic N : ℝ) :=
    (div_le_iff₀ hNp).mpr (by rw [mul_comm]; exact hD.2)
  change (Real.log (N : ℝ)) ^ 2 / 2 ≤ S ∧
    S ≤ (Real.log (N : ℝ)) ^ 2 / 2 + Real.log (N : ℝ) at hS
  exact abs_le.mpr ⟨by linarith [hS.1], by linarith [hS.2]⟩

end PiltzDivisorThreeDag.LeadingHalfLogSquaredCoeffWitness
