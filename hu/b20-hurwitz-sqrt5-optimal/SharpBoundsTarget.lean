module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B20HurwitzSqrt5OptimalBound (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B20HurwitzSqrt5OptimalBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hu/b20-hurwitz-sqrt5-optimal/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Hurwitz's theorem (1891) — for every irrational `α`,
    there are infinitely many rational approximations `p/q` with `|α - p/q| < 1 / (c * q²)`
    (sharp optimal `c = √5 ≈ 2.236067977...`). -/
def B20HurwitzSqrt5OptimalBound (c : ℝ) : Prop :=
  0 < c ∧ ∀ α : ℝ, Irrational α → ∀ N : ℕ,
    ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ 0 < q ∧ |α - (p : ℝ) / (q : ℝ)| < 1 / (c * (q : ℝ) ^ 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B20HurwitzSqrt5OptimalBound (2236067977499789 / 1000000000000000) := by
  unfold B20HurwitzSqrt5OptimalBound
  let C : ℝ := 2236067977499789/1000000000000000
  have hc : 0 < C := by norm_num [C]
  have hcS : C ≤ Real.sqrt 5 := by
    apply Real.le_sqrt_of_sq_le
    norm_num [C]
  refine ⟨hc,?_⟩
  intro a ha N
  let T : Set ℚ := {q | |a-(q:ℝ)| < 1/(Real.sqrt 5*(q.den:ℝ)^2)}
  have hInf : T.Infinite := Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational ha
  have hExists : ∃ q ∈ T, N < q.den := by
    by_contra! hbad
    let e : ℚ → ℤ × ℕ := fun q => (q.num,q.den)
    have hE : Function.Injective e := by
      intro x y h
      have hn : x.num=y.num := congrArg Prod.fst h
      have hd : x.den=y.den := congrArg Prod.snd h
      rw [← Rat.num_div_den x,← Rat.num_div_den y,hn,hd]
    let B := ⌈(|a|+1)*(N:ℝ)⌉
    have hSub : e '' T ⊆ (Set.Icc (-B) B).prod (Set.Icc 0 N) := by
      rintro _ ⟨q,hq,rfl⟩
      have q1 : (1:ℝ) ≤ q.den := by exact_mod_cast q.pos
      have hq0 : (0:ℝ) < q.den := by linarith only [q1]
      have qs : (1:ℝ) ≤ (q.den:ℝ)^2 := by nlinarith only [q1,sq_nonneg ((q.den:ℝ)-1)]
      have hp : 1 ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
      have hErr : |a-(q:ℝ)| < 1 := by
        have hden : 0 < Real.sqrt 5 * (q.den:ℝ)^2 := mul_pos (Real.sqrt_pos.2 (by norm_num)) (sq_pos_of_pos hq0)
        have hpdt : (1:ℝ)*1 ≤ Real.sqrt 5 * (q.den:ℝ)^2 := mul_le_mul hp qs zero_le_one (Real.sqrt_nonneg _)
        have hge : (1:ℝ) ≤ Real.sqrt 5 * (q.den:ℝ)^2 := by simpa only [one_mul,mul_one] using hpdt
        have hi := one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num) hge
        have hr : (1:ℝ)/(Real.sqrt 5 * (q.den:ℝ)^2) ≤ 1 := by simpa only [one_div_one] using hi
        exact lt_of_lt_of_le hq hr
      have hAbs : |(q:ℝ)| ≤ |a|+1 := by
        have hh := abs_sub_le (q:ℝ) a 0
        rw [sub_zero,sub_zero,abs_sub_comm (q:ℝ) a] at hh
        linarith only [hh,hErr]
      have hD : (q.den:ℝ) ≤ N := by exact_mod_cast hbad q hq
      have hb : |(q.num:ℝ)| ≤ (B:ℝ) := by
        have hF : (q.num:ℝ) = (q:ℝ) * (q.den:ℝ) := by
          rw [Rat.cast_def]
          field_simp [hq0.ne'] <;> ring
        rw [hF,abs_mul,abs_of_pos hq0]
        exact (mul_le_mul hAbs hD hq0.le (by positivity)).trans (Int.le_ceil _)
      have hj : |q.num| ≤ B := by exact_mod_cast hb
      exact ⟨⟨(abs_le.mp hj).1,(abs_le.mp hj).2⟩,⟨Nat.zero_le _,hbad q hq⟩⟩
    exact hInf (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hSub |>.of_finite_image hE.injOn)
  obtain ⟨q,hq,hN⟩ := hExists
  refine ⟨q.num,q.den,by omega, by omega, ?_⟩
  have hd : (0:ℝ)<q.den := by exact_mod_cast q.pos
  rw [← Rat.cast_def]
  exact hq.trans_le (one_div_le_one_div_of_le (mul_pos hc (sq_pos_of_pos hd))
    (mul_le_mul_of_nonneg_right hcS (sq_nonneg _)))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
