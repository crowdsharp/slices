import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b26-littlewood-badly-approx-c/ (exclude .lake/) -/


namespace SharpBounds

/-- Explicit Littlewood simultaneous approximation upper constant C: ∀ α β, ∀ N₀, ∃ n ≥ N₀, n ‖nα‖ ‖nβ‖ ≤ C. -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (α β : ℝ) (N₀ : ℕ), ∃ n : ℕ, 1 ≤ n ∧ N₀ ≤ n ∧
    (n : ℝ) * min (Int.fract ((n : ℝ) * α)) (1 - Int.fract ((n : ℝ) * α)) *
      min (Int.fract ((n : ℝ) * β)) (1 - Int.fract ((n : ℝ) * β)) ≤ C

private noncomputable def distZ (x : ℝ) := min (Int.fract x) (1-Int.fract x)

private theorem distZ_nonneg (x : ℝ) : 0 ≤ distZ x := by
  rw [distZ, ← abs_sub_round_eq_min]
  exact abs_nonneg _

private theorem distZ_le_int (x : ℝ) (p : ℤ) : distZ x ≤ |x-(p:ℝ)| := by
  rw [distZ, ← abs_sub_round_eq_min]
  exact round_le x p

private theorem distZ_double (x : ℝ) :
    distZ (2*x) ≤ 2*distZ x ∧ distZ (2*x) ≤ 1-2*distZ x := by
  have hdist : distZ x = |x-(round x : ℝ)| := (abs_sub_round_eq_min x).symm
  have hhalf := abs_sub_round x
  constructor
  · have hb := distZ_le_int (2*x) (2*round x)
    rw [show 2*x-((2*round x : ℤ):ℝ) = 2*(x-(round x:ℝ)) by push_cast; ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← hdist] at hb
    exact hb
  · by_cases hsg : 0 ≤ x-(round x : ℝ)
    · have hb := distZ_le_int (2*x) (2*round x+1)
      rw [show 2*x-((2*round x+1 : ℤ):ℝ) = 2*(x-(round x:ℝ))-1 by push_cast; ring,
        abs_of_nonpos (by rw [abs_of_nonneg hsg] at hhalf; linarith only [hhalf])] at hb
      rw [hdist, abs_of_nonneg hsg]
      linarith only [hb]
    · have hsg := le_of_not_ge hsg
      have hb := distZ_le_int (2*x) (2*round x-1)
      rw [show 2*x-((2*round x-1 : ℤ):ℝ) = 2*(x-(round x:ℝ))+1 by push_cast; ring,
        abs_of_nonneg (by rw [abs_of_nonpos hsg] at hhalf; linarith only [hhalf])] at hb
      rw [hdist, abs_of_nonpos hsg]
      linarith only [hb]

private theorem good_large_denominator (a : ℝ) (ha : Irrational a) (N : ℕ) :
    ∃ z : ℚ, N ≤ z.den ∧ |a-(z:ℝ)| < 1/(Real.sqrt 5*(z.den:ℝ)^2) := by
  classical
  let S : Set ℚ := {z | |a-(z:ℝ)| < 1/(Real.sqrt 5*(z.den:ℝ)^2)}
  have hS : S.Infinite := Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational ha
  by_contra h
  have hN (z : ℚ) (hz : z ∈ S) : z.den < N := lt_of_not_ge (fun he => h ⟨z,he,hz⟩)
  obtain ⟨B,hB⟩ := exists_int_gt ((|a|+1)*(N:ℝ))
  apply hS
  apply Set.Finite.of_injOn
    (t := (Set.Icc (-B) B : Set ℤ).prod (Set.Icc 0 N : Set ℕ))
    (f := fun z : ℚ => (z.num,z.den))
  · intro z hz
    have hZd : (1 : ℝ) ≤ z.den := by exact_mod_cast z.pos
    have hs : (1 : ℝ) ≤ Real.sqrt 5 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]
    have hden : (1 : ℝ) ≤ Real.sqrt 5*(z.den:ℝ)^2 := by
      have hp : (1 : ℝ) ≤ (z.den:ℝ)^2 := by nlinarith only [hZd]
      nlinarith only [mul_le_mul hs hp (by norm_num : (0:ℝ) ≤ 1) (by positivity)]
    have hz' : |a-(z:ℝ)| < 1/(Real.sqrt 5*(z.den:ℝ)^2) := hz
    have hsmall := hz'.trans_le ((div_le_one (by linarith only [hden])).2 hden)
    have habs : |(z:ℝ)| ≤ |a|+1 := by
      have he := abs_sub_le (z:ℝ) a 0
      rw [sub_zero,sub_zero,abs_sub_comm (z:ℝ) a] at he
      linarith only [he,hsmall]
    have hzr : (z.num : ℝ) = (z:ℝ)*(z.den:ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (by positivity)]
    have hn : |(z.num : ℝ)| ≤ (|a|+1)*(N:ℝ) := by
      rw [hzr, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (z.den:ℝ))]
      exact mul_le_mul habs (by exact_mod_cast (hN z hz).le) (by positivity) (by positivity)
    have hnb : |z.num| ≤ B := by exact_mod_cast (hn.trans hB.le)
    exact ⟨abs_le.mp hnb, ⟨Nat.zero_le _, (hN z hz).le⟩⟩
  · intro x _ y _ he
    have hnum : x.num = y.num := congrArg Prod.fst he
    have hden : x.den = y.den := congrArg Prod.snd he
    calc
      x = (x.num : ℚ)/x.den := x.num_div_den.symm
      _ = (y.num : ℚ)/y.den := by rw [hnum,hden]
      _ = y := y.num_div_den
  · exact (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)

private theorem denominator_distZ (a : ℝ) (N : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ N ≤ n ∧ (n:ℝ)*distZ ((n:ℝ)*a) ≤ 0.4472136 := by
  by_cases ha : Irrational a
  · obtain ⟨z,hz,he⟩ := good_large_denominator a ha N
    have hd : (0 : ℝ) < z.den := by exact_mod_cast z.pos
    have hs : (2.23606797749978 : ℝ) ≤ Real.sqrt 5 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]
    have hp : (0:ℝ) < Real.sqrt 5 := by linarith only [hs]
    refine ⟨z.den,z.pos,hz,?_⟩
    have hdif : (z.den:ℝ)*a-(z.num:ℝ) = (z.den:ℝ)*(a-(z:ℝ)) := by
      rw [Rat.cast_def]
      field_simp [hd.ne'] <;> ring
    have hmin := distZ_le_int ((z.den:ℝ)*a) z.num
    rw [hdif,abs_mul,abs_of_pos hd] at hmin
    have hmin' := mul_le_mul_of_nonneg_left hmin hd.le
    have ht := (lt_div_iff₀ (mul_pos hp (sq_pos_of_pos hd))).1 he
    have hres : (z.den:ℝ)*distZ ((z.den:ℝ)*a) ≤ 1/Real.sqrt 5 := by
      apply (le_div_iff₀ hp).2
      have hh := mul_le_mul_of_nonneg_right hmin' hp.le
      nlinarith only [ht,hh]
    apply hres.trans
    apply (div_le_iff₀ hp).2
    nlinarith only [hs]
  · have ha' : a ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp ha
    obtain ⟨z, rfl⟩ := ha' 
    let n : ℕ := (N+1)*z.den
    have hn : N+1 ≤ n := by
      have hh := Nat.mul_le_mul_left (N+1) (show 1 ≤ z.den from z.pos)
      simpa only [mul_one] using hh
    have hq : (z.den:ℝ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    have he : (n:ℝ)*(z:ℝ)-((((N:ℤ)+1)*z.num : ℤ):ℝ) = 0 := by
      unfold n
      rw [Rat.cast_def]
      push_cast
      field_simp [hq]
      ring
    have hd := distZ_le_int ((n:ℝ)*(z:ℝ)) (((N:ℤ)+1)*z.num)
    rw [he,abs_zero] at hd
    have h := le_antisymm hd (distZ_nonneg _)
    refine ⟨n,by omega,by omega,?_⟩
    rw [h,mul_zero]
    norm_num

theorem target_bound : target_pred (62113/312500) := by
  refine ⟨by norm_num, ?_⟩
  intro α β N
  obtain ⟨n,hn,hN,hα⟩ := denominator_distZ α N
  let u := (n:ℝ)*α
  let v := (n:ℝ)*β
  have hu := distZ_nonneg u
  have hv := distZ_nonneg v
  have hnR : (0:ℝ) ≤ n := Nat.cast_nonneg _
  change (n:ℝ)*distZ u ≤ (0.4472136:ℝ) at hα
  by_cases hβ : distZ v ≤ (4/9 : ℝ)
  · refine ⟨n,hn,hN,?_⟩
    change (n:ℝ)*distZ u*distZ v ≤ _
    calc
      _ ≤ (0.4472136:ℝ)*(4/9) := mul_le_mul hα hβ hv (by norm_num)
      _ = _ := by norm_num
  · have hβ2 := (distZ_double v).2
    have hβ' : distZ (2*v) ≤ (1/9 : ℝ) := by linarith only [hβ2,lt_of_not_ge hβ]
    have hα2 := mul_le_mul_of_nonneg_left (distZ_double u).1 (by positivity : 0 ≤ 2*(n:ℝ))
    have hα' : (2*(n:ℝ))*distZ (2*u) ≤ 4*(0.4472136:ℝ) := by nlinarith only [hα2,hα]
    refine ⟨2*n,by omega,by omega,?_⟩
    push_cast
    change (2*(n:ℝ))*distZ ((2*(n:ℝ))*α)*distZ ((2*(n:ℝ))*β) ≤ _
    rw [mul_assoc (2:ℝ) (n:ℝ) α,mul_assoc (2:ℝ) (n:ℝ) β]
    change (2*(n:ℝ))*distZ (2*u)*distZ (2*v) ≤ _
    calc
      _ ≤ (4*(0.4472136:ℝ))*(1/9) := mul_le_mul hα' hβ' (distZ_nonneg _) (by norm_num)
      _ = _ := by norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
