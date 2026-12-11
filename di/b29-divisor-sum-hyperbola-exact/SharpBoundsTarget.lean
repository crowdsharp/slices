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

/- @donor: integer-divisor-hyperbola-remainder | All-integer Dirichlet hyperbola identity, harmonic remainder and divisor-sum bound -/
section CrowdSharpDonor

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

theorem remainder (N : ℕ) (hN : 1 ≤ N) :
    |(∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) -
      (N : ℝ) * (log (N : ℝ) + 2 * eulerMascheroniConstant - 1)| ≤
        2 * Real.sqrt (N : ℝ) := by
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
  have hH : 0 ≤ H ∧ H ≤ 1 / (2 * (s : ℝ)) := harmonicError s (by omega)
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
  have ht₀ : 0 ≤ 2 * (N : ℝ) * H := mul_nonneg (by positivity) hH.1
  refine ⟨by linarith [hF.2, hE.2], ?_⟩
  have ht := mul_le_mul_of_nonneg_left hH.2 (show 0 ≤ 2 * (N : ℝ) by positivity)
  have hratio : 2 * (N : ℝ) * (1 / (2 * (s : ℝ))) ≤ 2 * z := by
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (s : ℝ))).2
    have hs1 : 1 ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith [mul_nonneg hz₀ (show 0 ≤ 2*(s : ℝ) - z by linarith)]
  linarith [ht.trans hratio, hF.1, hE.1]

end CrowdSharpDivisorRemainder

example :
    |(∑ n ∈ Finset.Icc 1 100, (n.divisors.card : ℝ)) -
      100 * (Real.log 100 + 2 * Real.eulerMascheroniConstant - 1)| ≤
        2 * Real.sqrt 100 :=
  CrowdSharpDivisorRemainder.remainder 100 (by norm_num)

end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- All-`x` explicit Dirichlet hyperbola remainder `|∑_{n ≤ x} d(n) - x(log x + 2γ - 1)| ≤ C · √x`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ γ : ℝ,
    Filter.Tendsto (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹) - Real.log (m : ℝ)) Filter.atTop (nhds γ) ∧
    ∀ x : ℕ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 x, (n.divisors.card : ℝ)) - (x : ℝ) * (Real.log (x : ℝ) + 2 * γ - 1)| ≤
        C * Real.sqrt (x : ℝ)

theorem target_bound : target_pred 2 := by
  refine ⟨by norm_num, Real.eulerMascheroniConstant, ?_, CrowdSharpDivisorRemainder.remainder⟩
  change Filter.Tendsto (fun m => CrowdSharpDivisorRemainder.harmonicReal m - Real.log (m : ℝ)) _ _
  simpa only [CrowdSharpDivisorRemainder.harmonicReal_eq] using Real.tendsto_harmonic_sub_log

#print axioms target_bound

end SharpBounds
