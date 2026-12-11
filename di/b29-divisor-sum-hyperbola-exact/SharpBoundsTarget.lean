import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors

/- @donor: dirichlet-harmonic-log-remainders | Two-sided logarithm, harmonic, and natural-division remainder bounds for arbitrary cutoffs -/
section CrowdSharpDonor

namespace CrowdSharpDivisorRemainder

open Finset Real Filter

noncomputable def harmonicReal (s : ℕ) : ℝ := ∑ k ∈ Icc 1 s, (k : ℝ)⁻¹

theorem harmonicReal_eq (s : ℕ) : harmonicReal s = (harmonic s : ℝ) := by
  simp only [harmonicReal, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem log_le_trapezoid {v : ℝ} (hv : 1 ≤ v) :
    log v ≤ (v - v⁻¹) / 2 := by
  let f : ℝ → ℝ := fun x => (x - x⁻¹) / 2 - log x
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((1 + x⁻¹ ^ 2) / 2 - x⁻¹) x := by
    have hh := (((hasDerivAt_id x).sub ((hasDerivAt_id x).inv hx.ne')).div_const 2).sub
      (hasDerivAt_log hx.ne')
    convert hh using 1
    · rfl
    · simp [div_eq_mul_inv, inv_pow, sub_eq_add_neg]
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun x hx => (hderiv x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : (1 : ℝ) ≤ x := interior_subset hx
      exact (hderiv x (zero_lt_one.trans_le hx')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (1 : ℝ) ≤ x := interior_subset hx
      rw [(hderiv x (zero_lt_one.trans_le hx')).deriv]
      nlinarith [sq_nonneg (x⁻¹ - 1)]
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  simpa [f, sub_nonneg] using h

theorem harmonicError (s : ℕ) (hs : 0 < s) :
    0 ≤ harmonicReal s - log (s : ℝ) - eulerMascheroniConstant ∧
      harmonicReal s - log (s : ℝ) - eulerMascheroniConstant ≤ 1 / (2 * (s : ℝ)) := by
  rw [harmonicReal_eq]
  have hlo := eulerMascheroniConstant_lt_eulerMascheroniSeq' s
  rw [eulerMascheroniSeq', ite_eq_right hs.ne'] at hlo
  refine ⟨by linarith, ?_⟩
  let a : ℕ → ℝ := fun n => harmonic (n + 1) - log ((n : ℝ) + 1) - 1 / (2 * ((n : ℝ) + 1))
  have hstep (n : ℕ) : a n ≤ a (n + 1) := by
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x + 1 := by positivity
    have hratio : 1 ≤ (x + 1) / x := (le_div_iff₀ hx).2 (by linarith)
    have hlog := log_le_trapezoid hratio
    rw [log_div hx'.ne' hx.ne', inv_div] at hlog
    have heq : ((x + 1) / x - x / (x + 1)) / 2 =
        1 / (2 * x) + 1 / (2 * (x + 1)) := by field_simp; ring
    rw [heq] at hlog
    have hcast : ((harmonic (n + 2) : ℚ) : ℝ) =
        (harmonic (n + 1) : ℝ) + 1 / (x + 1) := by
      rw [show n+2 = (n+1)+1 by omega, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast
      simp [x, one_div, add_assoc]
    change (harmonic (n+1) : ℝ) - log x - 1 / (2*x) ≤
      (harmonic (n+2) : ℝ) - log ((↑(n+1) : ℝ) + 1) - 1 / (2*((↑(n+1) : ℝ)+1))
    rw [hcast, Nat.cast_add, Nat.cast_one]
    change (harmonic (n+1) : ℝ) - log x - 1 / (2*x) ≤
      (harmonic (n+1) : ℝ) + 1 / (x+1) - log (x+1) - 1 / (2*(x+1))
    have hinv : 1 / (x+1) = 2 * (1 / (2*(x+1))) := by field_simp
    linarith
  have hlim : Tendsto a atTop (nhds eulerMascheroniConstant) := by
    have hbase := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have hzero := (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [a, div_eq_mul_inv, div_div, mul_comm] using hbase.sub hzero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hk := (monotone_nat_of_le_succ hstep).ge_of_tendsto hlim k
  simp only [a, Nat.cast_succ] at hk ⊢
  linarith

noncomputable def floorError (N d : ℕ) : ℝ := (N : ℝ) / d - ((N / d : ℕ) : ℝ)

theorem floorError_bounds (N d : ℕ) (hd : 0 < d) :
    0 ≤ floorError N d ∧ floorError N d ≤ 1 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdiv : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.div_add_mod N d
  have hmod : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
  have hmod₀ : 0 ≤ ((N % d : ℕ) : ℝ) := by positivity
  have hE : floorError N d = ((N % d : ℕ) : ℝ) / d := by
    unfold floorError
    apply (eq_div_iff hdR.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hdR.ne']
    linarith
  rw [hE]
  exact ⟨div_nonneg hmod₀ hdR.le, (div_le_one hdR).2 hmod.le⟩

theorem sum_floorError (N s : ℕ) (hs : 1 ≤ s) :
    0 ≤ ∑ d ∈ Icc 1 s, floorError N d ∧
      ∑ d ∈ Icc 1 s, floorError N d ≤ (s : ℝ) - 1 := by
  have h1 : 1 ∈ Icc 1 s := mem_Icc.mpr ⟨le_rfl, hs⟩
  have he := sum_erase_add (Icc 1 s) (floorError N) h1
  have hz : floorError N 1 = 0 := by simp [floorError]
  rw [hz, add_zero, Icc_erase_left] at he
  rw [← he]
  constructor
  · exact sum_nonneg fun d hd => (floorError_bounds N d (by have := (mem_Ioc.mp hd).1; omega)).1
  · calc
      _ ≤ ∑ _ ∈ Ioc 1 s, (1 : ℝ) := by
        exact sum_le_sum fun d hd => (floorError_bounds N d (by have := (mem_Ioc.mp hd).1; omega)).2
      _ = (s : ℝ) - 1 := by
        simp [Nat.cast_sub hs]

theorem logError {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    0 ≤ x * log (x / y) - (x - y) ∧
      x * log (x / y) - (x - y) ≤ (x - y)^2 / (2 * y) := by
  have hx := hy.trans_le hxy
  have hlo := log_le_sub_one_of_pos (div_pos hy hx)
  have hhi := log_le_trapezoid ((le_div_iff₀ hy).2 (by simpa using hxy))
  rw [inv_div] at hhi
  have hinv : log (y / x) = -log (x / y) := by
    rw [log_div hy.ne' hx.ne', log_div hx.ne' hy.ne']
    ring
  rw [hinv] at hlo
  have ha := mul_le_mul_of_nonneg_right hlo hx.le
  rw [sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at ha
  constructor
  · linarith
  · have hb := mul_le_mul_of_nonneg_left hhi hx.le
    calc
      _ ≤ x * ((x / y - y / x) / 2) - (x - y) := sub_le_sub_right hb _
      _ = _ := by field_simp; ring

theorem log_ge_midpoint {v : ℝ} (hv : 1 ≤ v) :
    2 * (v - 1) / (v + 1) ≤ log v := by
  let f : ℝ → ℝ := fun x => log x - 2 * (x - 1) / (x + 1)
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (x⁻¹ - 4 / (x + 1)^2) x := by
    have hpos : 0 < x + 1 := by positivity
    have hnum := ((hasDerivAt_id x).sub_const 1).const_mul 2
    have hden := (hasDerivAt_id x).add_const 1
    convert (hasDerivAt_log hx.ne').sub (hnum.div hden hpos.ne') using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun x hx => (hderiv x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : (1 : ℝ) ≤ x := interior_subset hx
      exact (hderiv x (zero_lt_one.trans_le hx')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (1 : ℝ) ≤ x := interior_subset hx
      have hp : 0 < x := zero_lt_one.trans_le hx'
      have hden : 0 < (x+1)^2 := by positivity
      rw [(hderiv x hp).deriv, sub_nonneg, inv_eq_one_div]
      apply (div_le_div_iff₀ hden hp).mpr
      nlinarith [sq_nonneg (x-1)]
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  simpa [f, sub_nonneg] using h

theorem logError_lower {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    (x-y)^2 / (x+y) ≤ x * log (x/y) - (x-y) := by
  have hx := hy.trans_le hxy
  have hr : (1 : ℝ) ≤ x/y := (le_div_iff₀ hy).mpr (by simpa using hxy)
  have h := mul_le_mul_of_nonneg_left (log_ge_midpoint hr) hx.le
  calc
    _ = x * (2 * (x/y-1) / (x/y+1)) - (x-y) := by
      have hpos : 0 < x/y+1 := by positivity
      field_simp
      ring
    _ ≤ _ := sub_le_sub_right h _

theorem harmonicError_lower (s : ℕ) (hs : 0 < s) :
    1 / (2 * ((s : ℝ) + 1)) ≤ harmonicReal s - log (s : ℝ) - eulerMascheroniConstant := by
  rw [harmonicReal_eq]
  let a : ℕ → ℝ := fun n => harmonic (n+1) - log ((n : ℝ)+1) - 1 / (2*((n : ℝ)+2))
  have hstep (n : ℕ) : a (n+1) ≤ a n := by
    let x : ℝ := (n : ℝ)+1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x+1 := by positivity
    have hx'' : 0 < x+2 := by positivity
    have hhalf : 0 < 2*x+1 := by positivity
    have hr : 1 ≤ (x+1)/x := (le_div_iff₀ hx).2 (by linarith)
    have hlog := log_ge_midpoint hr
    rw [log_div hx'.ne' hx.ne'] at hlog
    have heq : 2*((x+1)/x-1)/((x+1)/x+1) = 2/(2*x+1) := by
      have hden : 0 < (x+1)/x+1 := by positivity
      field_simp
      ring
    rw [heq] at hlog
    have hrat : 1/(x+1) + 1/(2*(x+1)) - 1/(2*(x+2)) ≤ 2/(2*x+1) := by
      have hid : 2/(2*x+1) - (1/(x+1)+1/(2*(x+1))-1/(2*(x+2))) =
          3/(2*(2*x+1)*(x+1)*(x+2)) := by field_simp; ring
      have hnon : 0 ≤ 3/(2*(2*x+1)*(x+1)*(x+2)) := by positivity
      linarith
    have hcast : ((harmonic (n+2) : ℚ) : ℝ) =
        (harmonic (n+1) : ℝ) + 1/(x+1) := by
      rw [show n+2 = (n+1)+1 by omega, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast
      simp [x, one_div, add_assoc]
    dsimp only [a]
    rw [hcast]
    push_cast
    change (harmonic (n+1) : ℝ) + 1/(x+1) - log (x+1) - 1/(2*((n:ℝ)+1+2)) ≤
      (harmonic (n+1) : ℝ) - log x - 1/(2*((n:ℝ)+2))
    rw [show (n:ℝ)+1+2 = x+2 by rfl, show (n:ℝ)+2 = x+1 by dsimp [x]; ring]
    linarith [hrat.trans hlog]
  have hlim : Tendsto a atTop (nhds eulerMascheroniConstant) := by
    have hbase := tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have hzero := (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa [a, div_eq_mul_inv, div_div, mul_comm] using hbase.sub hzero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hk := (antitone_nat_of_succ_le hstep).le_of_tendsto hlim k
  simp only [a, Nat.cast_succ] at hk ⊢
  rw [show (k : ℝ)+1+1 = (k:ℝ)+2 by ring]
  linarith

theorem gamma_gt_0576 : (576 / 1000 : ℝ) < eulerMascheroniConstant := by
  have h := (harmonicError 16 (by decide)).2
  rw [harmonicReal_eq] at h
  have hh : harmonic 16 = 2436559 / 720720 := by decide +kernel
  rw [hh] at h
  have he : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem floorError_eq_mod (N d : ℕ) (hd : 0 < d) :
    floorError N d = ((N % d : ℕ) : ℝ) / d := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdiv : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.div_add_mod N d
  unfold floorError
  apply (eq_div_iff hdR.ne').2
  rw [sub_mul, div_mul_cancel₀ _ hdR.ne']
  linarith

theorem sum_floorError_ge {N s d : ℕ} (hd : 1 ≤ d) (hds : d ≤ s) :
    ((N % d : ℕ) : ℝ) / d ≤ ∑ a ∈ Icc 1 s, floorError N a := by
  rw [← floorError_eq_mod _ _ (by omega)]
  exact single_le_sum (fun a ha => (floorError_bounds N a (by have := (mem_Icc.mp ha).1; omega)).1)
    (mem_Icc.mpr ⟨hd, hds⟩)

example :
    1 / (2 * ((10 : ℝ) + 1)) ≤
      harmonicReal 10 - Real.log 10 - Real.eulerMascheroniConstant :=
  harmonicError_lower 10 (by norm_num)

end CrowdSharpDivisorRemainder
end CrowdSharpDonor
/- @end_donor -/

namespace CrowdSharpDivisorHyperbola

open Finset

def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 * p.2 ≤ N

theorem mem_pairs {N : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs N ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ N := by
  rw [pairs, mem_filter, mem_product, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩, h⟩
    exact ⟨h₁, h₂, h⟩
  · rintro ⟨h₁, h₂, h⟩
    have hp₁ : p.1 ≤ p.1 * p.2 := by simpa using Nat.mul_le_mul_left p.1 h₂
    have hp₂ : p.2 ≤ p.1 * p.2 := by simpa using Nat.mul_le_mul_right p.2 h₁
    exact ⟨⟨⟨h₁, hp₁.trans h⟩, ⟨h₂, hp₂.trans h⟩⟩, h⟩

theorem card_pairs (N : ℕ) :
    (pairs N).card = ∑ n ∈ Icc 1 N, n.divisors.card := by
  have hf : ∀ p ∈ pairs N, p.1 * p.2 ∈ Icc 1 N := by
    intro p hp
    obtain ⟨h₁, h₂, h⟩ := mem_pairs.mp hp
    exact mem_Icc.mpr ⟨by simpa using Nat.mul_le_mul h₁ h₂, h⟩
  rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 * p.2) hf]
  apply sum_congr rfl
  intro n hn
  have hn' := mem_Icc.mp hn
  have hset : (pairs N).filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal := by
    ext p
    rw [mem_filter, mem_pairs, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨rfl, by omega⟩
    · rintro ⟨h, hn0⟩
      refine ⟨⟨?_, ?_, h ▸ hn'.2⟩, h⟩
      · by_contra! hp
        have : p.1 = 0 := by omega
        simp_all
      · by_contra! hp
        have : p.2 = 0 := by omega
        simp_all
  rw [hset, ← Nat.map_div_right_divisors, card_map]

theorem card_left (N y : ℕ) :
    ((pairs N).filter (fun p => p.1 ≤ y)).card = ∑ a ∈ Icc 1 y, N / a := by
  let L := (pairs N).filter (fun p => p.1 ≤ y)
  have hf : ∀ p ∈ L, p.1 ∈ Icc 1 y := by
    intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_pairs.mp hp).1, h⟩
  change L.card = _
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) hf]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_Icc.mp ha
  have hset : L.filter (fun p => p.1 = a) = ({a} : Finset ℕ) ×ˢ Icc 1 (N / a) := by
    ext p
    simp only [L, mem_filter, mem_pairs, mem_product, mem_singleton, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, h₂, hp⟩, _⟩, hpa⟩
      refine ⟨hpa, h₂, (Nat.le_div_iff_mul_le (by omega : 0 < a)).2 ?_⟩
      simpa [hpa, Nat.mul_comm] using hp
    · rintro ⟨hpa, h₂, hdiv⟩
      have hm := (Nat.le_div_iff_mul_le (by omega : 0 < a)).1 hdiv
      exact ⟨⟨⟨hpa.symm ▸ ha'.1, h₂, by simpa [hpa, Nat.mul_comm] using hm⟩,
        hpa.symm ▸ ha'.2⟩, hpa⟩
  rw [hset, card_product, card_singleton, one_mul, Nat.card_Icc]
  exact Nat.add_sub_cancel (N / a) 1

theorem hyperbola (N : ℕ) :
    (∑ n ∈ Icc 1 N, n.divisors.card) + N.sqrt ^ 2 = 2 * ∑ a ∈ Icc 1 N.sqrt, N / a := by
  let y := N.sqrt
  let L := (pairs N).filter (fun p => p.1 ≤ y)
  let R := (pairs N).filter (fun p => p.2 ≤ y)
  have hswap : L.map (Equiv.prodComm ℕ ℕ).toEmbedding = R := by
    ext p
    simp [L, R, mem_pairs, and_assoc, and_left_comm, Nat.mul_comm]
  have hunion : L ∪ R = pairs N := by
    ext p
    simp only [L, R, mem_union, mem_filter, mem_pairs]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h₁ : p.1 ≤ y
      · exact Or.inl ⟨h, h₁⟩
      · refine Or.inr ⟨h, ?_⟩
        by_contra! h₂
        have hmul : (y + 1) * (y + 1) ≤ p.1 * p.2 := Nat.mul_le_mul (by omega) (by omega)
        exact (Nat.lt_succ_sqrt N).not_ge (hmul.trans h.2.2)
  have hinter : L ∩ R = Icc 1 y ×ˢ Icc 1 y := by
    ext p
    simp only [L, R, mem_inter, mem_filter, mem_pairs, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h₁, h₂, _⟩, h₃⟩, _, h₄⟩
      exact ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩⟩
    · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      have hp := (Nat.mul_le_mul h₂ h₄).trans (Nat.sqrt_le N)
      exact ⟨⟨⟨h₁, h₃, hp⟩, h₂⟩, ⟨⟨h₁, h₃, hp⟩, h₄⟩⟩
  have h := card_union_add_card_inter L R
  rw [hunion, hinter, card_product, Nat.card_Icc, Nat.add_sub_cancel, card_pairs, ← hswap, card_map,
    card_left] at h
  simpa only [pow_two, two_mul] using h

end CrowdSharpDivisorHyperbola

namespace CrowdSharpDivisorRemainder

open Finset Real Filter

set_option maxHeartbeats 400000 in
theorem remainder (N : ℕ) (hN : 1 ≤ N) :
    |(∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) -
      (N : ℝ) * (log (N : ℝ) + 2 * eulerMascheroniConstant - 1)| ≤
        Real.sqrt (N : ℝ) := by
  let s := N.sqrt
  have hs : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  let z := Real.sqrt (N : ℝ)
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = (N : ℝ) := Real.sq_sqrt hN₀.le
  have hsq : (s : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hsq' : (N : ℝ) < ((s : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' N
  have hdist : (N : ℝ) - (s : ℝ)^2 ≤ 2 * s := by
    have h := Nat.sqrt_le_add N
    have hr : (N : ℝ) ≤ (s : ℝ) * s + s + s := by exact_mod_cast h
    linarith [show (s : ℝ)^2 = (s : ℝ)*s by ring]
  have hsz : (s : ℝ) ≤ z := by nlinarith [sq_nonneg (z - (s : ℝ))]
  have hzs : z ≤ (s : ℝ) + 1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < z + (s : ℝ) + 1 by positivity)]
  let H := harmonicReal s - log (s : ℝ) - eulerMascheroniConstant
  let F := ∑ d ∈ Icc 1 s, floorError N d
  let E := (N : ℝ) * log ((N : ℝ) / (s : ℝ)^2) - ((N : ℝ) - (s : ℝ)^2)
  have hH := harmonicError s (by omega)
  change 0 ≤ H ∧ H ≤ 1 / (2 * (s : ℝ)) at hH
  have hF : 0 ≤ F ∧ F ≤ (s : ℝ) - 1 := sum_floorError N s hs
  have hE : 0 ≤ E ∧ E ≤ 2 := by
    have h := logError (sq_pos_of_pos hsR) hsq
    refine ⟨h.1, h.2.trans ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 2 * (s : ℝ)^2)).2
    nlinarith [mul_nonneg
      (show 0 ≤ 2*(s : ℝ) - ((N : ℝ) - (s : ℝ)^2) by linarith)
      (show 0 ≤ 2*(s : ℝ) + ((N : ℝ) - (s : ℝ)^2) by linarith)]
  have hsum : (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) + (s : ℝ)^2 =
      2 * ∑ d ∈ Icc 1 s, ((N / d : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using
      congrArg (fun n : ℕ => (n : ℝ)) (CrowdSharpDivisorHyperbola.hyperbola N)
  have hF_eq : F = (N : ℝ) * harmonicReal s - ∑ d ∈ Icc 1 s, ((N / d : ℕ) : ℝ) := by
    simp only [F, floorError, harmonicReal, sum_sub_distrib, mul_sum, div_eq_mul_inv]
  have hE_eq : E = (N : ℝ) * (log (N : ℝ) - 2 * log (s : ℝ)) -
      ((N : ℝ) - (s : ℝ)^2) := by
    dsimp [E]
    rw [log_div hN₀.ne' (pow_ne_zero 2 hsR.ne'), log_pow]
    norm_num
  have hdecomp : (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) -
      (N : ℝ) * (log (N : ℝ) + 2 * eulerMascheroniConstant - 1) =
        2 * N * H - 2 * F - E := by
    rw [hE_eq, hF_eq]
    dsimp [H]
    linear_combination hsum
  rw [hdecomp, abs_le]
  let t := N - s^2
  let u : ℝ := s
  let v : ℝ := t
  have hu : 0 < u := hsR
  have hu1 : 1 ≤ u := by dsimp [u]; exact_mod_cast hs
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have htn : t ≤ 2*s := by
    have h := Nat.sqrt_le_add N
    change N ≤ s*s+s+s at h
    dsimp [t]
    rw [pow_two]
    omega
  have hv2 : v ≤ 2*u := by dsimp [v,u]; exact_mod_cast htn
  have htN : N = s^2+t := by
    have h := Nat.sqrt_le' N
    change s^2 ≤ N at h
    dsimp [t]
    omega
  have hNv : (N:ℝ) = u^2+v := by dsimp [u,v]; exact_mod_cast htN
  have hxe : (N:ℝ)-u^2 = v := by linarith
  have hzu : u ≤ z := hsz
  have hzu' : z ≤ u+1 := hzs
  have hup : 0 < u+1 := by positivity
  have hElo : v^2 / ((N:ℝ)+u^2) ≤ E := by
    have h := logError_lower (sq_pos_of_pos hu) hsq
    change ((N:ℝ)-u^2)^2 / ((N:ℝ)+u^2) ≤ E at h
    rwa [hxe] at h
  have hErat : E ≤ v/u := by
    have h := (logError (sq_pos_of_pos hu) hsq).2
    change E ≤ ((N:ℝ)-u^2)^2 / (2*u^2) at h
    rw [hxe] at h
    refine h.trans ((div_le_div_iff₀ (by positivity : 0 < 2*u^2) hu).2 ?_)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv2) (mul_nonneg hv hu.le)]
  constructor
  · have hl := harmonicError_lower s (by omega)
    change 1/(2*(u+1)) ≤ H at hl
    have hp := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(N:ℝ) by positivity)
    have hid : 2*(N:ℝ)*(1/(2*(u+1))) = (N:ℝ)/(u+1) := by field_simp
    rw [hid] at hp
    have he : (N:ℝ)/(u+1)-v/u-(u-2) = (u^2+2*u-v)/(u*(u+1)) := by
      rw [hNv]
      field_simp
      ring
    have hnon : 0 ≤ (u^2+2*u-v)/(u*(u+1)) :=
      div_nonneg (by nlinarith only [sq_nonneg u, hv2]) (by positivity)
    have hFhi : F ≤ u-1 := hF.2
    linarith only [he, hnon, hFhi, hErat, hp, hzu]
  · have hp := mul_le_mul_of_nonneg_left hH.2 (show 0 ≤ 2*(N:ℝ) by positivity)
    change 2*(N:ℝ)*H ≤ 2*(N:ℝ)*(1/(2*u)) at hp
    have hid : 2*(N:ℝ)*(1/(2*u)) = (N:ℝ)/u := by field_simp
    rw [hid] at hp
    have hh : 0 < z+u := by positivity
    have hgap : (N:ℝ)/u-z ≤ (v/u)*(1/2+1/(4*u)) := by
      have hr : z/(z+u) ≤ 1/2+1/(4*u) := by
        apply (div_le_iff₀ hh).2
        have he : 4*u*(1/2+1/(4*u)) = 2*u+1 := by field_simp; ring
        apply le_of_mul_le_mul_left (a := 4*u) _ (by positivity)
        rw [← mul_assoc, he]
        nlinarith only [mul_nonneg (show 0 ≤ 2*u-1 by linarith)
          (show 0 ≤ 1-(z-u) by linarith)]
      have he : (N:ℝ)/u-z = (v/u)*(z/(z+u)) := by
        field_simp
        linear_combination z * hNv - u * hz2
      exact he.trans_le (mul_le_mul_of_nonneg_left hr (by positivity))
    have hsmod : N % s = t % s := by
      rw [htN, pow_two, Nat.add_mod]
      simp
    have htF := sum_floorError_ge (N := N) hs (le_refl s)
    change (↑(N % s) : ℝ)/u ≤ F at htF
    by_cases hlow : t < s
    · rw [hsmod, Nat.mod_eq_of_lt hlow] at htF
      change v/u ≤ F at htF
      have he : (N:ℝ)/u = u+v/u := by rw [hNv, add_div]; congr 1; field_simp
      linarith only [hF.1, hE.1, hzu, htF, he, hp]
    have hvu : u ≤ v := by dsimp [u,v]; exact_mod_cast (show s ≤ t by omega)
    have hmedium : 3/(2*u) ≤ 2*F → (N:ℝ)/u-z ≤ E+2*F := by
      intro hf
      have hd : (N:ℝ)+u^2 ≤ 2*u*(u+1) := by nlinarith only [hNv,hv2]
      have hlowE : v/(2*(u+1)) ≤ E := by
        have he : v/(2*(u+1)) = v*u/(2*u*(u+1)) := by field_simp
        rw [he]
        refine le_trans ?_ hElo
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hD : 0 ≤ v*u*(2*u*(u+1)-((N:ℝ)+u^2)) :=
          mul_nonneg (mul_nonneg hv hu.le) (sub_nonneg.mpr hd)
        have hd' : 0 ≤ v*(v-u)*(2*u*(u+1)) :=
          mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hvu)) (by positivity)
        nlinarith only [hD, hd']
      have hG : (v/u)*(1/2+1/(4*u)) - v/(2*(u+1)) ≤ 3/(2*u) := by
        have he : (v/u)*(1/2+1/(4*u)) - v/(2*(u+1)) =
            v*(3*u+1)/(4*u^2*(u+1)) := by field_simp; ring
        rw [he]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith only [mul_nonneg (sub_nonneg.mpr hv2) (show 0 ≤ 2*u*(3*u+1) by positivity), mul_nonneg (sq_nonneg u) hu.le]
      linarith only [hG, hlowE, hgap, hf]
    by_cases hmid : s < t ∧ t < 2*s
    · have hm : N % s = t-s := by
        rw [hsmod, show t = (t-s)+s by omega, Nat.add_mod]
        simp [Nat.mod_eq_of_lt (show t-s<s by omega)]
      rw [hm] at htF
      have hsub : (1:ℝ) ≤ (↑(t-s) : ℝ) := by exact_mod_cast (show 1≤t-s by omega)
      have hsave : 3/(2*u) ≤ 2*F := by
        have h1 := (div_le_div_iff_of_pos_right hu).mpr hsub
        have h2 : (3:ℝ)/(2*u) ≤ 2*(1/u) := by
          apply (div_le_iff₀ (by positivity : 0 < 2*u)).2
          have hc : 2*(1/u)*(2*u) = 4 := by field_simp; norm_num
          linarith
        linarith only [h1, h2, htF]
      linarith only [hmedium hsave, hp]
    by_cases heq : t = s ∧ 4 ≤ s
    · have hm : N % (s-1) = 2 := by
        rw [htN, heq.1, show s = (s-1)+1 by omega, pow_two]
        have hid : (s-1+1)*(s-1+1)+(s-1+1) =
            ((s-1)+3)*(s-1)+2 := by ring
        rw [hid, Nat.add_mod]
        simp [Nat.mod_eq_of_lt (show 2 < s-1 by omega)]
      have hf := sum_floorError_ge (N := N) (show 1 ≤ s-1 by omega) (show s-1≤s by omega)
      rw [hm, Nat.cast_ofNat, Nat.cast_sub (show 1≤s by omega), Nat.cast_one] at hf
      change 2/(u-1) ≤ F at hf
      have hpos : 0 < u-1 := by
        have : (4:ℝ) ≤ u := by dsimp [u]; exact_mod_cast heq.2
        linarith
      have hg : (3:ℝ)/(2*u) ≤ 2*(2/(u-1)) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) hpos).2
        linarith
      linarith only [hmedium (by linarith only [hg, hf]), hp]
    by_cases htop : t = 2*s ∧ 2 ≤ s
    · have hvtop : v = 2*u := by dsimp [v,u]; exact_mod_cast htop.1
      have hu2 : 2 ≤ u := by dsimp [u]; exact_mod_cast htop.2
      have hg : (v/u)*(1/2+1/(4*u)) ≤ 5/4 := by
        have he : v/u = 2 := by rw [hvtop, mul_div_cancel_right₀ _ hu.ne']
        have hf : (1:ℝ)/(4*u) ≤ 1/8 := by
          apply (div_le_iff₀ (by positivity : 0 < 4*u)).2
          linarith
        rw [he]
        linarith
      have he : (4:ℝ)/3 ≤ v^2 / ((N:ℝ)+u^2) := by
        apply (le_div_iff₀ (by positivity : 0 < (N:ℝ)+u^2)).2
        rw [hNv, hvtop]
        nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hu2)]
      linarith only [hgap.trans hg, he.trans hElo, hF.1, hp]
    have hc : (s=1 ∧ t=1) ∨ (s=1 ∧ t=2) ∨ (s=2 ∧ t=2) ∨ (s=3 ∧ t=3) := by omega
    have hg := gamma_gt_0576
    have hlog2 := Real.log_two_gt_d9
    have hlog3 := Real.log_three_gt_d9
    rcases hc with ⟨hsc, htc⟩ | ⟨hsc, htc⟩ | ⟨hsc, htc⟩ | ⟨hsc, htc⟩
    all_goals
      have hn' := htN
      rw [hsc, htc] at hn'
      norm_num at hn'
      have hH' := show H = harmonicReal s - log (s:ℝ) - eulerMascheroniConstant from rfl
      rw [hsc, harmonicReal_eq] at hH'
      have he := hElo
      dsimp [v,u] at he
      rw [hn', hsc, htc] at he
      norm_num [harmonic, Finset.sum_range_succ] at he hH'
      change 2*(N:ℝ)*H-2*F-E ≤ z
      conv_lhs => rw [hn']; norm_num only [Nat.cast_ofNat]
      first
      | have hzb : (7/5:ℝ) ≤ z := by
          dsimp [z]
          rw [hn']
          exact Real.le_sqrt_of_sq_le (by norm_num)
        linarith only [hF.1, hH', he, hzb, hg]
      | have hzb : (17/10:ℝ) ≤ z := by
          dsimp [z]
          rw [hn']
          exact Real.le_sqrt_of_sq_le (by norm_num)
        linarith only [hF.1, hH', he, hzb, hg]
      | have hzb : (12/5:ℝ) ≤ z := by
          dsimp [z]
          rw [hn']
          exact Real.le_sqrt_of_sq_le (by norm_num)
        linarith only [hF.1, hH', he, hzb, hg, hlog2]
      | have hzb : (17/5:ℝ) ≤ z := by
          dsimp [z]
          rw [hn']
          exact Real.le_sqrt_of_sq_le (by norm_num)
        linarith only [hF.1, hH', he, hzb, hg, hlog3]

end CrowdSharpDivisorRemainder

namespace SharpBounds

/-- All-`x` explicit Dirichlet hyperbola remainder `|∑_{n ≤ x} d(n) - x(log x + 2γ - 1)| ≤ C · √x`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ γ : ℝ,
    Filter.Tendsto (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹) - Real.log (m : ℝ)) Filter.atTop (nhds γ) ∧
    ∀ x : ℕ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 x, (n.divisors.card : ℝ)) - (x : ℝ) * (Real.log (x : ℝ) + 2 * γ - 1)| ≤
        C * Real.sqrt (x : ℝ)

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, Real.eulerMascheroniConstant, ?_, ?_⟩
  · change Filter.Tendsto (fun m => CrowdSharpDivisorRemainder.harmonicReal m - Real.log (m : ℝ)) _ _
    simpa only [CrowdSharpDivisorRemainder.harmonicReal_eq] using Real.tendsto_harmonic_sub_log

  · intro n hn
    simpa only [one_mul] using CrowdSharpDivisorRemainder.remainder n hn

#print axioms target_bound

end SharpBounds
