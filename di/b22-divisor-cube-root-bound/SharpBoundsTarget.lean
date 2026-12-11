import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22DivisorCubeRootBoundBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22DivisorCubeRootBoundBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b22-divisor-cube-root-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `n ≥ 1`, `d(n) ≤ C * n^(1/3)`
    (exact global peak `48 / 2520^(1/3) ≈ 3.53205` at `n = 2520`). -/
def B22DivisorCubeRootBoundBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 3)

private noncomputable def cubeFactor (p : ℕ) : ℝ :=
  if p=2 then 8 else if p=3 then 3 else if p=5 then 8/5 else if p=7 then 8/7 else 1

private theorem cubeFactor_ge (p : ℕ) : 1 ≤ cubeFactor p := by
  unfold cubeFactor
  split_ifs <;> norm_num

private theorem power_bound (p b : ℕ) (K : ℝ) (hp : 0 ≤ (p:ℝ))
    (hq : (((b:ℝ)+2)/((b:ℝ)+1))^3 ≤ (p:ℝ))
    (hinit : ∀ k≤b, ((k:ℝ)+1)^3 ≤ K*(p:ℝ)^k) (a : ℕ) :
    ((a:ℝ)+1)^3 ≤ K*(p:ℝ)^a := by
  induction a with
  | zero => exact hinit 0 (Nat.zero_le _)
  | succ a ih =>
    by_cases ha : a+1≤b
    · exact hinit _ ha
    · have hb : (b:ℝ) ≤ a := by exact_mod_cast (show b≤a by omega)
      have hr : (a:ℝ)+2 ≤ (((b:ℝ)+2)/((b:ℝ)+1))*((a:ℝ)+1) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith only [hb]
      rw [Nat.cast_succ,pow_succ]
      calc
        ((a:ℝ)+1+1)^3 ≤ ((((b:ℝ)+2)/((b:ℝ)+1))*((a:ℝ)+1))^3 := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
        _ ≤ (p:ℝ)*(((a:ℝ)+1)^3) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hq (by positivity)
        _ ≤ K*((p:ℝ)^a*p) := by
          calc
            _ ≤ (p:ℝ)*(K*(p:ℝ)^a) := mul_le_mul_of_nonneg_left ih hp
            _ = _ := by ring

private theorem prime_power_cube (p a : ℕ) (hp : Nat.Prime p) :
    ((a:ℝ)+1)^3 ≤ cubeFactor p*(p:ℝ)^a := by
  rcases eq_or_ne p 2 with rfl|h2
  · apply power_bound 2 3 _ (by norm_num) (by norm_num) _ a
    intro k hk
    interval_cases k <;> norm_num [cubeFactor]
  rcases eq_or_ne p 3 with rfl|h3
  · apply power_bound 3 2 _ (by norm_num) (by norm_num) _ a
    intro k hk
    interval_cases k <;> norm_num [cubeFactor]
  rcases eq_or_ne p 5 with rfl|h5
  · apply power_bound 5 1 _ (by norm_num) (by norm_num) _ a
    intro k hk
    interval_cases k <;> norm_num [cubeFactor]
  rcases eq_or_ne p 7 with rfl|h7
  · apply power_bound 7 1 _ (by norm_num) (by norm_num) _ a
    intro k hk
    interval_cases k <;> norm_num [cubeFactor]
  · have hsmall : ∀ i : Fin 8, Nat.Prime i.val → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 := by decide
    have h8 : 8≤p := by
      by_contra hn
      rcases hsmall ⟨p,by omega⟩ hp with h|h|h|h <;> contradiction
    apply power_bound p 0 _ (by positivity) _ _ a
    · have h : (8:ℝ) ≤ p := by exact_mod_cast h8
      norm_num
      exact h8
    · intro k hk
      have h : k=0 := by omega
      subst k
      simp only [Nat.cast_zero,zero_add,one_pow,pow_zero,mul_one]
      exact cubeFactor_ge p

private theorem divisor_cube (n : ℕ) (hn : n≠0) : (n.divisors.card:ℝ)^3 ≤ (1536/35:ℝ)*n := by
  let small : Finset ℕ := {2,3,5,7}
  let S := n.primeFactors ∪ small
  let a := n.factorization
  have hfac : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact Nat.prime_of_mem_primeFactors hp
    · have hs : p=2∨p=3∨p=5∨p=7 := by
        simpa only [small,Finset.mem_insert,Finset.mem_singleton] using hp
      rcases hs with rfl|rfl|rfl|rfl <;> decide
  have hD : (n.divisors.card:ℝ)^3 = ∏ p ∈ S, ((a p:ℝ)+1)^3 := by
    rw [Nat.card_divisors hn,Nat.cast_prod,← Finset.prod_pow]
    simp only [Nat.cast_add,Nat.cast_one]
    apply Finset.prod_subset Finset.subset_union_left
    intro p _ h
    rw [show a p=0 from by
      change n.factorization p=0
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using h]
    norm_num
  have hN : (n:ℝ) = ∏ p ∈ S, (p:ℝ)^a p := by
    have hh := congrArg (fun k : ℕ => (k:ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
    push_cast at hh
    rw [hh]
    apply Finset.prod_subset Finset.subset_union_left
    intro p _ h
    rw [show a p=0 from by
      change n.factorization p=0
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using h,pow_zero]
  have hK : (∏ p ∈ S, cubeFactor p) = 1536/35 := by
    have he : (∏ p ∈ small,cubeFactor p) = ∏ p ∈ S,cubeFactor p := by
      apply Finset.prod_subset Finset.subset_union_right
      intro p _ hp
      have h2 : p≠2 := by intro h; subst p; exact hp (by decide)
      have h3 : p≠3 := by intro h; subst p; exact hp (by decide)
      have h5 : p≠5 := by intro h; subst p; exact hp (by decide)
      have h7 : p≠7 := by intro h; subst p; exact hp (by decide)
      simp only [cubeFactor,h2,h3,h5,h7,ite_false]
    rw [← he]
    norm_num [small,cubeFactor,Finset.prod_insert]
  rw [hD]
  calc
    _ ≤ ∏ p ∈ S, (cubeFactor p*(p:ℝ)^a p) :=
      Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p h => prime_power_cube p _ (hfac p h))
    _ = _ := by rw [Finset.prod_mul_distrib,hK,← hN]

theorem target_bound : B22DivisorCubeRootBoundBound (3527289106467/1000000000000) := by
  intro n hn
  have hn' : 0 ≤ (n:ℝ) := by positivity
  let y := (n:ℝ)^((1:ℝ)/3)
  have hy : y^3 = n := by
    unfold y
    rw [← Real.rpow_natCast,← Real.rpow_mul hn']
    rw [show ((1:ℝ)/3)*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  have hc := divisor_cube n (by omega)
  change (n.divisors.card:ℝ) ≤ (3527289106467/1000000000000)*y
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [mul_pow,hy]
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ hn')
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
