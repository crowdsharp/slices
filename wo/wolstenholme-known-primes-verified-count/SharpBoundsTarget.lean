/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.WolstenholmeKnownPrimesVerifiedCountBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : WolstenholmeKnownPrimesVerifiedCountBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wo/wolstenholme-known-primes-verified-count/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Verified Distinct Wolstenholme Primes Count (#{p ≥ 5 prime : p⁴ | (C(2p, p) − 2)} ≥ C) (`wolstenholme-known-primes-verified-count`):
    Largest certified count C of distinct primes p >= 5 satisfying Wolstenholme's mod-p^4 congruence. -/
def WolstenholmeKnownPrimesVerifiedCountBound (C : ℝ) : Prop :=
  ∃ S : Finset ℕ,
    C ≤ (S.card : ℝ) ∧
    ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ (p ^ 4) ∣ (Nat.choose (2 * p) p - 2)

private def pr (m a : ℕ) : ℕ → ℕ
  | 0 => 1%m
  | k+1 => (pr m a k*(a+k))%m

private theorem pr_eq (m a n : ℕ) : pr m a n = a.ascFactorial n % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pr, ih, Nat.ascFactorial_succ, Nat.mul_comm (a+n),
      Nat.mul_mod (a.ascFactorial n) (a+n) m, Nat.mul_mod (a.ascFactorial n % m) (a+n) m,
      Nat.mod_mod]

private def prTree (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => pr m a n
  | f+1, a, n =>
    (prTree m f a (n/2)*prTree m f (a+n/2) (n-n/2))%m

private theorem prTree_eq (m f a n : ℕ) : prTree m f a n = a.ascFactorial n % m := by
  induction f generalizing a n with
  | zero => exact pr_eq _ _ _
  | succ f ih =>
    rw [prTree, ih, ih, ← Nat.mul_mod, Nat.ascFactorial_mul_ascFactorial]
    congr 2
    omega

private theorem choose_identity (n : ℕ) :
    (2*(n+1)).choose (n+1) * n.factorial = 2 * (n+2).ascFactorial n := by
  have hpos : 0 < (n+1)*(n+1).factorial := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  apply Nat.mul_right_cancel hpos
  have hc := Nat.choose_mul_factorial_mul_factorial (n := 2*(n+1)) (k := n+1) (by omega)
  rw [show 2*(n+1)-(n+1)=n+1 by omega] at hc
  calc
    _ = (2*(n+1)).choose (n+1) * (n+1).factorial * (n+1).factorial := by
      simp only [show (n+1).factorial=(n+1)*n.factorial from Nat.factorial_succ n]
      ring
    _ = (2*(n+1)).factorial := hc
    _ = _ := by
      rw [show 2*(n+1)=(n+1+n)+1 by omega, Nat.factorial_succ,
        ← Nat.factorial_mul_ascFactorial (n+1) n]
      ring

private theorem from_products (n p : ℕ) (hpn : p = n+1) (hp : p.Prime)
    (h : (n+2).ascFactorial n % p^4 = n.factorial % p^4) :
    p^4 ∣ ((2*p).choose p - 2) := by
  subst p
  have hmod : (n+2).ascFactorial n ≡ n.factorial [MOD (n+1)^4] := h
  have hmul := hmod.mul_left 2
  rw [← choose_identity] at hmul
  have hcop : Nat.Coprime ((n+1)^4) n.factorial :=
    (Nat.coprime_pow_left_iff (by decide : 0 < 4) _ _).2 (hp.coprime_factorial_of_lt (by omega))
  exact (Nat.ModEq.cancel_right_of_coprime hcop hmul).symm.dvd'

private theorem prime16843 : Nat.Prime 16843 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2,1), (3,1), (7,1), (401,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5711 : Nat.Prime 5711 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 19)
    (factorization := [(2,1), (5,1), (571,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11423 : Nat.Prime 11423 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2,1), (5711,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · norm_num
    · exact prime5711
  · decide +kernel

private theorem prime2124679 : Nat.Prime 2124679 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2,1), (3,1), (31,1), (11423,1)])
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime11423
  · decide +kernel

private theorem congruence_of_trees (n p depth r : ℕ) (hp : p.Prime) (hpn : p = n+1)
    (h₁ : prTree (p^4) depth (n+2) n = r)
    (h₂ : prTree (p^4) depth 1 n = r) :
    p^4 ∣ ((2*p).choose p - 2) := by
  refine from_products n p hpn hp ?_
  rw [← prTree_eq _ depth, ← Nat.one_ascFactorial, ← prTree_eq _ depth]
  exact h₁.trans h₂.symm

private theorem merge {m depth a n r s : ℕ}
    (hl : prTree m depth a (n/2) = r)
    (hr : prTree m depth (a+n/2) (n-n/2) = s) :
    prTree m (depth+1) a n = (r*s)%m := by
  simp only [prTree, hl, hr]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem first_wolstenholme : 16843^4 ∣ (Nat.choose (2*16843) 16843 - 2) :=
  congruence_of_trees 16842 16843 9 57610133467800119 prime16843 rfl
    (by decide +kernel) (by decide +kernel)


private abbrev wolstenholmeModulus : ℕ := 20378551049298456998947681

section Products

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

private theorem shiftedLLLLLLL : prTree wolstenholmeModulus 9 2124680 16599 = 6308186770651147361349030 := by decide +kernel

private theorem shiftedLLLLLLR : prTree wolstenholmeModulus 9 2141279 16599 = 7439697485670141477387416 := by decide +kernel

private theorem shiftedLLLLLL : prTree wolstenholmeModulus 10 2124680 33198 = 9625480685934202152567433 :=
  @merge wolstenholmeModulus 9 2124680 33198 6308186770651147361349030 7439697485670141477387416 shiftedLLLLLLL shiftedLLLLLLR

private theorem shiftedLLLLLRL : prTree wolstenholmeModulus 9 2157878 16599 = 4005293677407634445053967 := by decide +kernel

private theorem shiftedLLLLLRR : prTree wolstenholmeModulus 9 2174477 16599 = 3816004828458139502393628 := by decide +kernel

private theorem shiftedLLLLLR : prTree wolstenholmeModulus 10 2157878 33198 = 20002698457469585710053804 :=
  @merge wolstenholmeModulus 9 2157878 33198 4005293677407634445053967 3816004828458139502393628 shiftedLLLLLRL shiftedLLLLLRR

private theorem shiftedLLLLL : prTree wolstenholmeModulus 11 2124680 66396 = 15266196637749781770566900 :=
  @merge wolstenholmeModulus 10 2124680 66396 9625480685934202152567433 20002698457469585710053804 shiftedLLLLLL shiftedLLLLLR

private theorem shiftedLLLLRLL : prTree wolstenholmeModulus 9 2191076 16599 = 20059875151055378337379238 := by decide +kernel

private theorem shiftedLLLLRLR : prTree wolstenholmeModulus 9 2207675 16599 = 12878202052280513002883077 := by decide +kernel

private theorem shiftedLLLLRL : prTree wolstenholmeModulus 10 2191076 33198 = 20220400949013416738938796 :=
  @merge wolstenholmeModulus 9 2191076 33198 20059875151055378337379238 12878202052280513002883077 shiftedLLLLRLL shiftedLLLLRLR

private theorem shiftedLLLLRRL : prTree wolstenholmeModulus 9 2224274 16599 = 2816380535574660276947074 := by decide +kernel

private theorem shiftedLLLLRRR : prTree wolstenholmeModulus 9 2240873 16599 = 17630544628701036874202924 := by decide +kernel

private theorem shiftedLLLLRR : prTree wolstenholmeModulus 10 2224274 33198 = 16619742354393731258197164 :=
  @merge wolstenholmeModulus 9 2224274 33198 2816380535574660276947074 17630544628701036874202924 shiftedLLLLRRL shiftedLLLLRRR

private theorem shiftedLLLLR : prTree wolstenholmeModulus 11 2191076 66396 = 12077212166160293411354967 :=
  @merge wolstenholmeModulus 10 2191076 66396 20220400949013416738938796 16619742354393731258197164 shiftedLLLLRL shiftedLLLLRR

private theorem shiftedLLLL : prTree wolstenholmeModulus 12 2124680 132792 = 4396321231567588600600941 :=
  @merge wolstenholmeModulus 11 2124680 132792 15266196637749781770566900 12077212166160293411354967 shiftedLLLLL shiftedLLLLR

private theorem shiftedLLLRLLL : prTree wolstenholmeModulus 9 2257472 16599 = 931911059083765862473326 := by decide +kernel

private theorem shiftedLLLRLLR : prTree wolstenholmeModulus 9 2274071 16599 = 2256911010801157382187703 := by decide +kernel

private theorem shiftedLLLRLL : prTree wolstenholmeModulus 10 2257472 33198 = 14704141224719302512263880 :=
  @merge wolstenholmeModulus 9 2257472 33198 931911059083765862473326 2256911010801157382187703 shiftedLLLRLLL shiftedLLLRLLR

private theorem shiftedLLLRLRL : prTree wolstenholmeModulus 9 2290670 16599 = 18861284029089966012717904 := by decide +kernel

private theorem shiftedLLLRLRR : prTree wolstenholmeModulus 9 2307269 16599 = 8261152011026488185670523 := by decide +kernel

private theorem shiftedLLLRLR : prTree wolstenholmeModulus 10 2290670 33198 = 5139779238087981328096011 :=
  @merge wolstenholmeModulus 9 2290670 33198 18861284029089966012717904 8261152011026488185670523 shiftedLLLRLRL shiftedLLLRLRR

private theorem shiftedLLLRL : prTree wolstenholmeModulus 11 2257472 66396 = 11761090113455161936268303 :=
  @merge wolstenholmeModulus 10 2257472 66396 14704141224719302512263880 5139779238087981328096011 shiftedLLLRLL shiftedLLLRLR

private theorem shiftedLLLRRLL : prTree wolstenholmeModulus 9 2323868 16599 = 15483333737768292188900854 := by decide +kernel

private theorem shiftedLLLRRLR : prTree wolstenholmeModulus 9 2340467 16599 = 11876364496530099719942636 := by decide +kernel

private theorem shiftedLLLRRL : prTree wolstenholmeModulus 10 2323868 33198 = 14277462666701925136082631 :=
  @merge wolstenholmeModulus 9 2323868 33198 15483333737768292188900854 11876364496530099719942636 shiftedLLLRRLL shiftedLLLRRLR

private theorem shiftedLLLRRRL : prTree wolstenholmeModulus 9 2357066 16599 = 13012566298359420217462544 := by decide +kernel

private theorem shiftedLLLRRRR : prTree wolstenholmeModulus 9 2373665 16599 = 8497669020356968575769881 := by decide +kernel

private theorem shiftedLLLRRR : prTree wolstenholmeModulus 10 2357066 33198 = 5046872893845732917527002 :=
  @merge wolstenholmeModulus 9 2357066 33198 13012566298359420217462544 8497669020356968575769881 shiftedLLLRRRL shiftedLLLRRRR

private theorem shiftedLLLRR : prTree wolstenholmeModulus 11 2323868 66396 = 18366707302234368589510616 :=
  @merge wolstenholmeModulus 10 2323868 66396 14277462666701925136082631 5046872893845732917527002 shiftedLLLRRL shiftedLLLRRR

private theorem shiftedLLLR : prTree wolstenholmeModulus 12 2257472 132792 = 12599455545516694811585245 :=
  @merge wolstenholmeModulus 11 2257472 132792 11761090113455161936268303 18366707302234368589510616 shiftedLLLRL shiftedLLLRR

private theorem shiftedLLL : prTree wolstenholmeModulus 13 2124680 265584 = 3274939624097382930340368 :=
  @merge wolstenholmeModulus 12 2124680 265584 4396321231567588600600941 12599455545516694811585245 shiftedLLLL shiftedLLLR

private theorem shiftedLLRLLLL : prTree wolstenholmeModulus 9 2390264 16599 = 12625556905452947883465925 := by decide +kernel

private theorem shiftedLLRLLLR : prTree wolstenholmeModulus 9 2406863 16599 = 5878956582867930471359509 := by decide +kernel

private theorem shiftedLLRLLL : prTree wolstenholmeModulus 10 2390264 33198 = 2337569556237938443206657 :=
  @merge wolstenholmeModulus 9 2390264 33198 12625556905452947883465925 5878956582867930471359509 shiftedLLRLLLL shiftedLLRLLLR

private theorem shiftedLLRLLRL : prTree wolstenholmeModulus 9 2423462 16599 = 5492471471768844666417220 := by decide +kernel

private theorem shiftedLLRLLRR : prTree wolstenholmeModulus 9 2440061 16599 = 8889072359767027183487883 := by decide +kernel

private theorem shiftedLLRLLR : prTree wolstenholmeModulus 10 2423462 33198 = 17497604658419935170693801 :=
  @merge wolstenholmeModulus 9 2423462 33198 5492471471768844666417220 8889072359767027183487883 shiftedLLRLLRL shiftedLLRLLRR

private theorem shiftedLLRLL : prTree wolstenholmeModulus 11 2390264 66396 = 16501793411449312190026388 :=
  @merge wolstenholmeModulus 10 2390264 66396 2337569556237938443206657 17497604658419935170693801 shiftedLLRLLL shiftedLLRLLR

private theorem shiftedLLRLRLL : prTree wolstenholmeModulus 9 2456660 16599 = 3461054445928592815169097 := by decide +kernel

private theorem shiftedLLRLRLR : prTree wolstenholmeModulus 9 2473259 16599 = 14483908318663241628233499 := by decide +kernel

private theorem shiftedLLRLRL : prTree wolstenholmeModulus 10 2456660 33198 = 8004604875287485822306683 :=
  @merge wolstenholmeModulus 9 2456660 33198 3461054445928592815169097 14483908318663241628233499 shiftedLLRLRLL shiftedLLRLRLR

private theorem shiftedLLRLRRL : prTree wolstenholmeModulus 9 2489858 16599 = 9654514487598757054108906 := by decide +kernel

private theorem shiftedLLRLRRR : prTree wolstenholmeModulus 9 2506457 16599 = 11787350424780120918278436 := by decide +kernel

private theorem shiftedLLRLRR : prTree wolstenholmeModulus 10 2489858 33198 = 17191598377625714720125957 :=
  @merge wolstenholmeModulus 9 2489858 33198 9654514487598757054108906 11787350424780120918278436 shiftedLLRLRRL shiftedLLRLRRR

private theorem shiftedLLRLR : prTree wolstenholmeModulus 11 2456660 66396 = 3653182846344065198660824 :=
  @merge wolstenholmeModulus 10 2456660 66396 8004604875287485822306683 17191598377625714720125957 shiftedLLRLRL shiftedLLRLRR

private theorem shiftedLLRL : prTree wolstenholmeModulus 12 2390264 132792 = 2214547859732962750453000 :=
  @merge wolstenholmeModulus 11 2390264 132792 16501793411449312190026388 3653182846344065198660824 shiftedLLRLL shiftedLLRLR

private theorem shiftedLLRRLLL : prTree wolstenholmeModulus 9 2523056 16599 = 7264309718558068148210487 := by decide +kernel

private theorem shiftedLLRRLLR : prTree wolstenholmeModulus 9 2539655 16599 = 16347873472342176369125289 := by decide +kernel

private theorem shiftedLLRRLL : prTree wolstenholmeModulus 10 2523056 33198 = 16386638191849302815537812 :=
  @merge wolstenholmeModulus 9 2523056 33198 7264309718558068148210487 16347873472342176369125289 shiftedLLRRLLL shiftedLLRRLLR

private theorem shiftedLLRRLRL : prTree wolstenholmeModulus 9 2556254 16599 = 4279280635148404041844978 := by decide +kernel

private theorem shiftedLLRRLRR : prTree wolstenholmeModulus 9 2572853 16599 = 18606446973840411722474924 := by decide +kernel

private theorem shiftedLLRRLR : prTree wolstenholmeModulus 10 2556254 33198 = 2514590197346962509817627 :=
  @merge wolstenholmeModulus 9 2556254 33198 4279280635148404041844978 18606446973840411722474924 shiftedLLRRLRL shiftedLLRRLRR

private theorem shiftedLLRRL : prTree wolstenholmeModulus 11 2523056 66396 = 6688450035658002994924819 :=
  @merge wolstenholmeModulus 10 2523056 66396 16386638191849302815537812 2514590197346962509817627 shiftedLLRRLL shiftedLLRRLR

private theorem shiftedLLRRRLL : prTree wolstenholmeModulus 9 2589452 16599 = 15144702430898306704333389 := by decide +kernel

private theorem shiftedLLRRRLR : prTree wolstenholmeModulus 9 2606051 16599 = 11300571282464771320024054 := by decide +kernel

private theorem shiftedLLRRRL : prTree wolstenholmeModulus 10 2589452 33198 = 20301989813869539158051545 :=
  @merge wolstenholmeModulus 9 2589452 33198 15144702430898306704333389 11300571282464771320024054 shiftedLLRRRLL shiftedLLRRRLR

private theorem shiftedLLRRRRL : prTree wolstenholmeModulus 9 2622650 16599 = 14668254449762208832494139 := by decide +kernel

private theorem shiftedLLRRRRR : prTree wolstenholmeModulus 9 2639249 16600 = 10180312085276519351257980 := by decide +kernel

private theorem shiftedLLRRRR : prTree wolstenholmeModulus 10 2622650 33199 = 10813099259677451809062325 :=
  @merge wolstenholmeModulus 9 2622650 33199 14668254449762208832494139 10180312085276519351257980 shiftedLLRRRRL shiftedLLRRRRR

private theorem shiftedLLRRR : prTree wolstenholmeModulus 11 2589452 66397 = 14296364844071997194514765 :=
  @merge wolstenholmeModulus 10 2589452 66397 20301989813869539158051545 10813099259677451809062325 shiftedLLRRRL shiftedLLRRRR

private theorem shiftedLLRR : prTree wolstenholmeModulus 12 2523056 132793 = 10611288388220847761595966 :=
  @merge wolstenholmeModulus 11 2523056 132793 6688450035658002994924819 14296364844071997194514765 shiftedLLRRL shiftedLLRRR

private theorem shiftedLLR : prTree wolstenholmeModulus 13 2390264 265585 = 20125914959534206992472802 :=
  @merge wolstenholmeModulus 12 2390264 265585 2214547859732962750453000 10611288388220847761595966 shiftedLLRL shiftedLLRR

private theorem shiftedLL : prTree wolstenholmeModulus 14 2124680 531169 = 6906383511957026292754338 :=
  @merge wolstenholmeModulus 13 2124680 531169 3274939624097382930340368 20125914959534206992472802 shiftedLLL shiftedLLR

private theorem shiftedLRLLLLL : prTree wolstenholmeModulus 9 2655849 16599 = 16174372544744861647732159 := by decide +kernel

private theorem shiftedLRLLLLR : prTree wolstenholmeModulus 9 2672448 16599 = 16328499136624582138462379 := by decide +kernel

private theorem shiftedLRLLLL : prTree wolstenholmeModulus 10 2655849 33198 = 2780120763135034715210826 :=
  @merge wolstenholmeModulus 9 2655849 33198 16174372544744861647732159 16328499136624582138462379 shiftedLRLLLLL shiftedLRLLLLR

private theorem shiftedLRLLLRL : prTree wolstenholmeModulus 9 2689047 16599 = 20364976392509253187777989 := by decide +kernel

private theorem shiftedLRLLLRR : prTree wolstenholmeModulus 9 2705646 16599 = 4187893576472090722830587 := by decide +kernel

private theorem shiftedLRLLLR : prTree wolstenholmeModulus 10 2689047 33198 = 18040775800549037353306367 :=
  @merge wolstenholmeModulus 9 2689047 33198 20364976392509253187777989 4187893576472090722830587 shiftedLRLLLRL shiftedLRLLLRR

private theorem shiftedLRLLL : prTree wolstenholmeModulus 11 2655849 66396 = 18115433014875737641584263 :=
  @merge wolstenholmeModulus 10 2655849 66396 2780120763135034715210826 18040775800549037353306367 shiftedLRLLLL shiftedLRLLLR

private theorem shiftedLRLLRLL : prTree wolstenholmeModulus 9 2722245 16599 = 20248397993669864923802414 := by decide +kernel

private theorem shiftedLRLLRLR : prTree wolstenholmeModulus 9 2738844 16599 = 8188298578580257512448796 := by decide +kernel

private theorem shiftedLRLLRL : prTree wolstenholmeModulus 10 2722245 33198 = 11537304651095679724645336 :=
  @merge wolstenholmeModulus 9 2722245 33198 20248397993669864923802414 8188298578580257512448796 shiftedLRLLRLL shiftedLRLLRLR

private theorem shiftedLRLLRRL : prTree wolstenholmeModulus 9 2755443 16599 = 8464552496001505260129977 := by decide +kernel

private theorem shiftedLRLLRRR : prTree wolstenholmeModulus 9 2772042 16599 = 18442974882096642429448471 := by decide +kernel

private theorem shiftedLRLLRR : prTree wolstenholmeModulus 10 2755443 33198 = 9588566676596345089555923 :=
  @merge wolstenholmeModulus 9 2755443 33198 8464552496001505260129977 18442974882096642429448471 shiftedLRLLRRL shiftedLRLLRRR

private theorem shiftedLRLLR : prTree wolstenholmeModulus 11 2722245 66396 = 944768385296953708999470 :=
  @merge wolstenholmeModulus 10 2722245 66396 11537304651095679724645336 9588566676596345089555923 shiftedLRLLRL shiftedLRLLRR

private theorem shiftedLRLL : prTree wolstenholmeModulus 12 2655849 132792 = 10617344770293185344999696 :=
  @merge wolstenholmeModulus 11 2655849 132792 18115433014875737641584263 944768385296953708999470 shiftedLRLLL shiftedLRLLR

private theorem shiftedLRLRLLL : prTree wolstenholmeModulus 9 2788641 16599 = 8347257303793627023826055 := by decide +kernel

private theorem shiftedLRLRLLR : prTree wolstenholmeModulus 9 2805240 16599 = 712030246717119914351050 := by decide +kernel

private theorem shiftedLRLRLL : prTree wolstenholmeModulus 10 2788641 33198 = 19530137102110190048459922 :=
  @merge wolstenholmeModulus 9 2788641 33198 8347257303793627023826055 712030246717119914351050 shiftedLRLRLLL shiftedLRLRLLR

private theorem shiftedLRLRLRL : prTree wolstenholmeModulus 9 2821839 16599 = 3263661355997924001323463 := by decide +kernel

private theorem shiftedLRLRLRR : prTree wolstenholmeModulus 9 2838438 16599 = 5432679798019366208456373 := by decide +kernel

private theorem shiftedLRLRLR : prTree wolstenholmeModulus 10 2821839 33198 = 1445354357280546630362265 :=
  @merge wolstenholmeModulus 9 2821839 33198 3263661355997924001323463 5432679798019366208456373 shiftedLRLRLRL shiftedLRLRLRR

private theorem shiftedLRLRL : prTree wolstenholmeModulus 11 2788641 66396 = 7516854870550372170039199 :=
  @merge wolstenholmeModulus 10 2788641 66396 19530137102110190048459922 1445354357280546630362265 shiftedLRLRLL shiftedLRLRLR

private theorem shiftedLRLRRLL : prTree wolstenholmeModulus 9 2855037 16599 = 2967084598438323759482087 := by decide +kernel

private theorem shiftedLRLRRLR : prTree wolstenholmeModulus 9 2871636 16599 = 828482381582036163736196 := by decide +kernel

private theorem shiftedLRLRRL : prTree wolstenholmeModulus 10 2855037 33198 = 11760801193364188739877977 :=
  @merge wolstenholmeModulus 9 2855037 33198 2967084598438323759482087 828482381582036163736196 shiftedLRLRRLL shiftedLRLRRLR

private theorem shiftedLRLRRRL : prTree wolstenholmeModulus 9 2888235 16599 = 9986529703441787185465255 := by decide +kernel

private theorem shiftedLRLRRRR : prTree wolstenholmeModulus 9 2904834 16600 = 6356254482294319035800519 := by decide +kernel

private theorem shiftedLRLRRR : prTree wolstenholmeModulus 10 2888235 33199 = 17153288812858991168843962 :=
  @merge wolstenholmeModulus 9 2888235 33199 9986529703441787185465255 6356254482294319035800519 shiftedLRLRRRL shiftedLRLRRRR

private theorem shiftedLRLRR : prTree wolstenholmeModulus 11 2855037 66397 = 18451169822738800757409300 :=
  @merge wolstenholmeModulus 10 2855037 66397 11760801193364188739877977 17153288812858991168843962 shiftedLRLRRL shiftedLRLRRR

private theorem shiftedLRLR : prTree wolstenholmeModulus 12 2788641 132793 = 9437726211830186500319008 :=
  @merge wolstenholmeModulus 11 2788641 132793 7516854870550372170039199 18451169822738800757409300 shiftedLRLRL shiftedLRLRR

private theorem shiftedLRL : prTree wolstenholmeModulus 13 2655849 265585 = 18892638428509236937128671 :=
  @merge wolstenholmeModulus 12 2655849 265585 10617344770293185344999696 9437726211830186500319008 shiftedLRLL shiftedLRLR

private theorem shiftedLRRLLLL : prTree wolstenholmeModulus 9 2921434 16599 = 19623093266909618821434045 := by decide +kernel

private theorem shiftedLRRLLLR : prTree wolstenholmeModulus 9 2938033 16599 = 1740806440967210749473238 := by decide +kernel

private theorem shiftedLRRLLL : prTree wolstenholmeModulus 10 2921434 33198 = 4629920560921455075305591 :=
  @merge wolstenholmeModulus 9 2921434 33198 19623093266909618821434045 1740806440967210749473238 shiftedLRRLLLL shiftedLRRLLLR

private theorem shiftedLRRLLRL : prTree wolstenholmeModulus 9 2954632 16599 = 5370146629047873030540482 := by decide +kernel

private theorem shiftedLRRLLRR : prTree wolstenholmeModulus 9 2971231 16599 = 14551453500160392003065436 := by decide +kernel

private theorem shiftedLRRLLR : prTree wolstenholmeModulus 10 2954632 33198 = 1139884586331965534683366 :=
  @merge wolstenholmeModulus 9 2954632 33198 5370146629047873030540482 14551453500160392003065436 shiftedLRRLLRL shiftedLRRLLRR

private theorem shiftedLRRLL : prTree wolstenholmeModulus 11 2921434 66396 = 16192242099656793778325328 :=
  @merge wolstenholmeModulus 10 2921434 66396 4629920560921455075305591 1139884586331965534683366 shiftedLRRLLL shiftedLRRLLR

private theorem shiftedLRRLRLL : prTree wolstenholmeModulus 9 2987830 16599 = 5631591181707985296189422 := by decide +kernel

private theorem shiftedLRRLRLR : prTree wolstenholmeModulus 9 3004429 16599 = 7843248883200688478200426 := by decide +kernel

private theorem shiftedLRRLRL : prTree wolstenholmeModulus 10 2987830 33198 = 5043112050575340611755964 :=
  @merge wolstenholmeModulus 9 2987830 33198 5631591181707985296189422 7843248883200688478200426 shiftedLRRLRLL shiftedLRRLRLR

private theorem shiftedLRRLRRL : prTree wolstenholmeModulus 9 3021028 16599 = 8147354769902034277937769 := by decide +kernel

private theorem shiftedLRRLRRR : prTree wolstenholmeModulus 9 3037627 16599 = 16085716067268179796820494 := by decide +kernel

private theorem shiftedLRRLRR : prTree wolstenholmeModulus 10 3021028 33198 = 3037044910171966775736171 :=
  @merge wolstenholmeModulus 9 3021028 33198 8147354769902034277937769 16085716067268179796820494 shiftedLRRLRRL shiftedLRRLRRR

private theorem shiftedLRRLR : prTree wolstenholmeModulus 11 2987830 66396 = 9072509247421551458092335 :=
  @merge wolstenholmeModulus 10 2987830 66396 5043112050575340611755964 3037044910171966775736171 shiftedLRRLRL shiftedLRRLRR

private theorem shiftedLRRL : prTree wolstenholmeModulus 12 2921434 132792 = 36625313054239684534218 :=
  @merge wolstenholmeModulus 11 2921434 132792 16192242099656793778325328 9072509247421551458092335 shiftedLRRLL shiftedLRRLR

private theorem shiftedLRRRLLL : prTree wolstenholmeModulus 9 3054226 16599 = 15832233068325600041347521 := by decide +kernel

private theorem shiftedLRRRLLR : prTree wolstenholmeModulus 9 3070825 16599 = 5230949802908326949730507 := by decide +kernel

private theorem shiftedLRRRLL : prTree wolstenholmeModulus 10 3054226 33198 = 14844569467330458607202928 :=
  @merge wolstenholmeModulus 9 3054226 33198 15832233068325600041347521 5230949802908326949730507 shiftedLRRRLLL shiftedLRRRLLR

private theorem shiftedLRRRLRL : prTree wolstenholmeModulus 9 3087424 16599 = 11801774799285659916524948 := by decide +kernel

private theorem shiftedLRRRLRR : prTree wolstenholmeModulus 9 3104023 16599 = 17399871361556787998169019 := by decide +kernel

private theorem shiftedLRRRLR : prTree wolstenholmeModulus 10 3087424 33198 = 12667071396303275414278422 :=
  @merge wolstenholmeModulus 9 3087424 33198 11801774799285659916524948 17399871361556787998169019 shiftedLRRRLRL shiftedLRRRLRR

private theorem shiftedLRRRL : prTree wolstenholmeModulus 11 3054226 66396 = 40611156878988414455997 :=
  @merge wolstenholmeModulus 10 3054226 66396 14844569467330458607202928 12667071396303275414278422 shiftedLRRRLL shiftedLRRRLR

private theorem shiftedLRRRRLL : prTree wolstenholmeModulus 9 3120622 16599 = 16815320708900006524005919 := by decide +kernel

private theorem shiftedLRRRRLR : prTree wolstenholmeModulus 9 3137221 16599 = 11631587809483243120776326 := by decide +kernel

private theorem shiftedLRRRRL : prTree wolstenholmeModulus 10 3120622 33198 = 6063505619043184272662577 :=
  @merge wolstenholmeModulus 9 3120622 33198 16815320708900006524005919 11631587809483243120776326 shiftedLRRRRLL shiftedLRRRRLR

private theorem shiftedLRRRRRL : prTree wolstenholmeModulus 9 3153820 16599 = 14396911840756681492941300 := by decide +kernel

private theorem shiftedLRRRRRR : prTree wolstenholmeModulus 9 3170419 16600 = 11334505038864104130047844 := by decide +kernel

private theorem shiftedLRRRRR : prTree wolstenholmeModulus 10 3153820 33199 = 12773235296092459493141972 :=
  @merge wolstenholmeModulus 9 3153820 33199 14396911840756681492941300 11334505038864104130047844 shiftedLRRRRRL shiftedLRRRRRR

private theorem shiftedLRRRR : prTree wolstenholmeModulus 11 3120622 66397 = 9740268571824306461595523 :=
  @merge wolstenholmeModulus 10 3120622 66397 6063505619043184272662577 12773235296092459493141972 shiftedLRRRRL shiftedLRRRRR

private theorem shiftedLRRR : prTree wolstenholmeModulus 12 3054226 132793 = 3961034214118156212999913 :=
  @merge wolstenholmeModulus 11 3054226 132793 40611156878988414455997 9740268571824306461595523 shiftedLRRRL shiftedLRRRR

private theorem shiftedLRR : prTree wolstenholmeModulus 13 2921434 265585 = 17704512642381282657341870 :=
  @merge wolstenholmeModulus 12 2921434 265585 36625313054239684534218 3961034214118156212999913 shiftedLRRL shiftedLRRR

private theorem shiftedLR : prTree wolstenholmeModulus 14 2655849 531170 = 14484871529769663799099118 :=
  @merge wolstenholmeModulus 13 2655849 531170 18892638428509236937128671 17704512642381282657341870 shiftedLRL shiftedLRR

private theorem shiftedL : prTree wolstenholmeModulus 15 2124680 1062339 = 1698474539289815619896656 :=
  @merge wolstenholmeModulus 14 2124680 1062339 6906383511957026292754338 14484871529769663799099118 shiftedLL shiftedLR

private theorem shiftedRLLLLLL : prTree wolstenholmeModulus 9 3187019 16599 = 17998032271095369599832514 := by decide +kernel

private theorem shiftedRLLLLLR : prTree wolstenholmeModulus 9 3203618 16599 = 14474593206271413970298369 := by decide +kernel

private theorem shiftedRLLLLL : prTree wolstenholmeModulus 10 3187019 33198 = 13592353355774465606923914 :=
  @merge wolstenholmeModulus 9 3187019 33198 17998032271095369599832514 14474593206271413970298369 shiftedRLLLLLL shiftedRLLLLLR

private theorem shiftedRLLLLRL : prTree wolstenholmeModulus 9 3220217 16599 = 13800883494407770686252444 := by decide +kernel

private theorem shiftedRLLLLRR : prTree wolstenholmeModulus 9 3236816 16599 = 4548934965409849553786634 := by decide +kernel

private theorem shiftedRLLLLR : prTree wolstenholmeModulus 10 3220217 33198 = 6363377703927327362541379 :=
  @merge wolstenholmeModulus 9 3220217 33198 13800883494407770686252444 4548934965409849553786634 shiftedRLLLLRL shiftedRLLLLRR

private theorem shiftedRLLLL : prTree wolstenholmeModulus 11 3187019 66396 = 15719227823377945517901554 :=
  @merge wolstenholmeModulus 10 3187019 66396 13592353355774465606923914 6363377703927327362541379 shiftedRLLLLL shiftedRLLLLR

private theorem shiftedRLLLRLL : prTree wolstenholmeModulus 9 3253415 16599 = 6720828117208990987761142 := by decide +kernel

private theorem shiftedRLLLRLR : prTree wolstenholmeModulus 9 3270014 16599 = 681231977769364980847871 := by decide +kernel

private theorem shiftedRLLLRL : prTree wolstenholmeModulus 10 3253415 33198 = 10917110404443724912455292 :=
  @merge wolstenholmeModulus 9 3253415 33198 6720828117208990987761142 681231977769364980847871 shiftedRLLLRLL shiftedRLLLRLR

private theorem shiftedRLLLRRL : prTree wolstenholmeModulus 9 3286613 16599 = 162099752910900644906841 := by decide +kernel

private theorem shiftedRLLLRRR : prTree wolstenholmeModulus 9 3303212 16599 = 8822348674725191478237347 := by decide +kernel

private theorem shiftedRLLLRR : prTree wolstenholmeModulus 10 3286613 33198 = 17442843916597476393686854 :=
  @merge wolstenholmeModulus 9 3286613 33198 162099752910900644906841 8822348674725191478237347 shiftedRLLLRRL shiftedRLLLRRR

private theorem shiftedRLLLR : prTree wolstenholmeModulus 11 3253415 66396 = 7961277910753640387644393 :=
  @merge wolstenholmeModulus 10 3253415 66396 10917110404443724912455292 17442843916597476393686854 shiftedRLLLRL shiftedRLLLRR

private theorem shiftedRLLL : prTree wolstenholmeModulus 12 3187019 132792 = 11647093202188909195364333 :=
  @merge wolstenholmeModulus 11 3187019 132792 15719227823377945517901554 7961277910753640387644393 shiftedRLLLL shiftedRLLLR

private theorem shiftedRLLRLLL : prTree wolstenholmeModulus 9 3319811 16599 = 1677628011048551874344123 := by decide +kernel

private theorem shiftedRLLRLLR : prTree wolstenholmeModulus 9 3336410 16599 = 5697801965919360613056352 := by decide +kernel

private theorem shiftedRLLRLL : prTree wolstenholmeModulus 10 3319811 33198 = 5531720682434452175282185 :=
  @merge wolstenholmeModulus 9 3319811 33198 1677628011048551874344123 5697801965919360613056352 shiftedRLLRLLL shiftedRLLRLLR

private theorem shiftedRLLRLRL : prTree wolstenholmeModulus 9 3353009 16599 = 19016381696372665189430496 := by decide +kernel

private theorem shiftedRLLRLRR : prTree wolstenholmeModulus 9 3369608 16599 = 19911193183788980481675372 := by decide +kernel

private theorem shiftedRLLRLR : prTree wolstenholmeModulus 10 3353009 33198 = 20154429922729922408650776 :=
  @merge wolstenholmeModulus 9 3353009 33198 19016381696372665189430496 19911193183788980481675372 shiftedRLLRLRL shiftedRLLRLRR

private theorem shiftedRLLRL : prTree wolstenholmeModulus 11 3319811 66396 = 17756206878207763042696585 :=
  @merge wolstenholmeModulus 10 3319811 66396 5531720682434452175282185 20154429922729922408650776 shiftedRLLRLL shiftedRLLRLR

private theorem shiftedRLLRRLL : prTree wolstenholmeModulus 9 3386207 16599 = 1110531571718722158912323 := by decide +kernel

private theorem shiftedRLLRRLR : prTree wolstenholmeModulus 9 3402806 16599 = 5419339741263102646925855 := by decide +kernel

private theorem shiftedRLLRRL : prTree wolstenholmeModulus 10 3386207 33198 = 5203659837146260095489539 :=
  @merge wolstenholmeModulus 9 3386207 33198 1110531571718722158912323 5419339741263102646925855 shiftedRLLRRLL shiftedRLLRRLR

private theorem shiftedRLLRRRL : prTree wolstenholmeModulus 9 3419405 16599 = 6480202498106911086308344 := by decide +kernel

private theorem shiftedRLLRRRR : prTree wolstenholmeModulus 9 3436004 16599 = 11094764624541447003020330 := by decide +kernel

private theorem shiftedRLLRRR : prTree wolstenholmeModulus 10 3419405 33198 = 15228492506211236336577843 :=
  @merge wolstenholmeModulus 9 3419405 33198 6480202498106911086308344 11094764624541447003020330 shiftedRLLRRRL shiftedRLLRRRR

private theorem shiftedRLLRR : prTree wolstenholmeModulus 11 3386207 66396 = 19985223231487944008558390 :=
  @merge wolstenholmeModulus 10 3386207 66396 5203659837146260095489539 15228492506211236336577843 shiftedRLLRRL shiftedRLLRRR

private theorem shiftedRLLR : prTree wolstenholmeModulus 12 3319811 132792 = 18797861348860534290524279 :=
  @merge wolstenholmeModulus 11 3319811 132792 17756206878207763042696585 19985223231487944008558390 shiftedRLLRL shiftedRLLRR

private theorem shiftedRLL : prTree wolstenholmeModulus 13 3187019 265584 = 10906025269525451636767456 :=
  @merge wolstenholmeModulus 12 3187019 265584 11647093202188909195364333 18797861348860534290524279 shiftedRLLL shiftedRLLR

private theorem shiftedRLRLLLL : prTree wolstenholmeModulus 9 3452603 16599 = 19162882539698184147490429 := by decide +kernel

private theorem shiftedRLRLLLR : prTree wolstenholmeModulus 9 3469202 16599 = 417348180970758509314349 := by decide +kernel

private theorem shiftedRLRLLL : prTree wolstenholmeModulus 10 3452603 33198 = 3654460471788742584929382 :=
  @merge wolstenholmeModulus 9 3452603 33198 19162882539698184147490429 417348180970758509314349 shiftedRLRLLLL shiftedRLRLLLR

private theorem shiftedRLRLLRL : prTree wolstenholmeModulus 9 3485801 16599 = 6914076848556437580559923 := by decide +kernel

private theorem shiftedRLRLLRR : prTree wolstenholmeModulus 9 3502400 16599 = 16006446966998884809261718 := by decide +kernel

private theorem shiftedRLRLLR : prTree wolstenholmeModulus 10 3485801 33198 = 4767495749061473607078851 :=
  @merge wolstenholmeModulus 9 3485801 33198 6914076848556437580559923 16006446966998884809261718 shiftedRLRLLRL shiftedRLRLLRR

private theorem shiftedRLRLL : prTree wolstenholmeModulus 11 3452603 66396 = 8761177202722115691476580 :=
  @merge wolstenholmeModulus 10 3452603 66396 3654460471788742584929382 4767495749061473607078851 shiftedRLRLLL shiftedRLRLLR

private theorem shiftedRLRLRLL : prTree wolstenholmeModulus 9 3518999 16599 = 10429356981804681802733952 := by decide +kernel

private theorem shiftedRLRLRLR : prTree wolstenholmeModulus 9 3535598 16599 = 19418896344409010014720081 := by decide +kernel

private theorem shiftedRLRLRL : prTree wolstenholmeModulus 10 3518999 33198 = 15650437294305538741351472 :=
  @merge wolstenholmeModulus 9 3518999 33198 10429356981804681802733952 19418896344409010014720081 shiftedRLRLRLL shiftedRLRLRLR

private theorem shiftedRLRLRRL : prTree wolstenholmeModulus 9 3552197 16599 = 11233625614576048993135133 := by decide +kernel

private theorem shiftedRLRLRRR : prTree wolstenholmeModulus 9 3568796 16599 = 9649884331932204066077055 := by decide +kernel

private theorem shiftedRLRLRR : prTree wolstenholmeModulus 10 3552197 33198 = 12326552330837090580583446 :=
  @merge wolstenholmeModulus 9 3552197 33198 11233625614576048993135133 9649884331932204066077055 shiftedRLRLRRL shiftedRLRLRRR

private theorem shiftedRLRLR : prTree wolstenholmeModulus 11 3518999 66396 = 18805909821198682553323312 :=
  @merge wolstenholmeModulus 10 3518999 66396 15650437294305538741351472 12326552330837090580583446 shiftedRLRLRL shiftedRLRLRR

private theorem shiftedRLRL : prTree wolstenholmeModulus 12 3452603 132792 = 4908412539221762526884666 :=
  @merge wolstenholmeModulus 11 3452603 132792 8761177202722115691476580 18805909821198682553323312 shiftedRLRLL shiftedRLRLR

private theorem shiftedRLRRLLL : prTree wolstenholmeModulus 9 3585395 16599 = 15816038162739429792769402 := by decide +kernel

private theorem shiftedRLRRLLR : prTree wolstenholmeModulus 9 3601994 16599 = 17095661402285425018925739 := by decide +kernel

private theorem shiftedRLRRLL : prTree wolstenholmeModulus 10 3585395 33198 = 4547516729684590848387234 :=
  @merge wolstenholmeModulus 9 3585395 33198 15816038162739429792769402 17095661402285425018925739 shiftedRLRRLLL shiftedRLRRLLR

private theorem shiftedRLRRLRL : prTree wolstenholmeModulus 9 3618593 16599 = 18471096386642241582088618 := by decide +kernel

private theorem shiftedRLRRLRR : prTree wolstenholmeModulus 9 3635192 16599 = 4604477721871611096452147 := by decide +kernel

private theorem shiftedRLRRLR : prTree wolstenholmeModulus 10 3618593 33198 = 12562544686668528911447050 :=
  @merge wolstenholmeModulus 9 3618593 33198 18471096386642241582088618 4604477721871611096452147 shiftedRLRRLRL shiftedRLRRLRR

private theorem shiftedRLRRL : prTree wolstenholmeModulus 11 3585395 66396 = 15322406244291653020119909 :=
  @merge wolstenholmeModulus 10 3585395 66396 4547516729684590848387234 12562544686668528911447050 shiftedRLRRLL shiftedRLRRLR

private theorem shiftedRLRRRLL : prTree wolstenholmeModulus 9 3651791 16599 = 1968491333431956836897118 := by decide +kernel

private theorem shiftedRLRRRLR : prTree wolstenholmeModulus 9 3668390 16599 = 14795711707122377736363213 := by decide +kernel

private theorem shiftedRLRRRL : prTree wolstenholmeModulus 10 3651791 33198 = 6464704429540900909931904 :=
  @merge wolstenholmeModulus 9 3651791 33198 1968491333431956836897118 14795711707122377736363213 shiftedRLRRRLL shiftedRLRRRLR

private theorem shiftedRLRRRRL : prTree wolstenholmeModulus 9 3684989 16599 = 16089948864491732029649750 := by decide +kernel

private theorem shiftedRLRRRRR : prTree wolstenholmeModulus 9 3701588 16600 = 7927846364320952834978533 := by decide +kernel

private theorem shiftedRLRRRR : prTree wolstenholmeModulus 10 3684989 33199 = 9964302469069922439926782 :=
  @merge wolstenholmeModulus 9 3684989 33199 16089948864491732029649750 7927846364320952834978533 shiftedRLRRRRL shiftedRLRRRRR

private theorem shiftedRLRRR : prTree wolstenholmeModulus 11 3651791 66397 = 1427458774314041524410847 :=
  @merge wolstenholmeModulus 10 3651791 66397 6464704429540900909931904 9964302469069922439926782 shiftedRLRRRL shiftedRLRRRR

private theorem shiftedRLRR : prTree wolstenholmeModulus 12 3585395 132793 = 12956151199920151644931962 :=
  @merge wolstenholmeModulus 11 3585395 132793 15322406244291653020119909 1427458774314041524410847 shiftedRLRRL shiftedRLRRR

private theorem shiftedRLR : prTree wolstenholmeModulus 13 3452603 265585 = 1670748115656734254597348 :=
  @merge wolstenholmeModulus 12 3452603 265585 4908412539221762526884666 12956151199920151644931962 shiftedRLRL shiftedRLRR

private theorem shiftedRL : prTree wolstenholmeModulus 14 3187019 531169 = 12463671274987004765661577 :=
  @merge wolstenholmeModulus 13 3187019 531169 10906025269525451636767456 1670748115656734254597348 shiftedRLL shiftedRLR

private theorem shiftedRRLLLLL : prTree wolstenholmeModulus 9 3718188 16599 = 18297079410343401302314489 := by decide +kernel

private theorem shiftedRRLLLLR : prTree wolstenholmeModulus 9 3734787 16599 = 11305705282094527148891379 := by decide +kernel

private theorem shiftedRRLLLL : prTree wolstenholmeModulus 10 3718188 33198 = 17138938672499475392419942 :=
  @merge wolstenholmeModulus 9 3718188 33198 18297079410343401302314489 11305705282094527148891379 shiftedRRLLLLL shiftedRRLLLLR

private theorem shiftedRRLLLRL : prTree wolstenholmeModulus 9 3751386 16599 = 14517717930542341134689970 := by decide +kernel

private theorem shiftedRRLLLRR : prTree wolstenholmeModulus 9 3767985 16599 = 16996137941369188085749951 := by decide +kernel

private theorem shiftedRRLLLR : prTree wolstenholmeModulus 10 3751386 33198 = 20178984413891835780301974 :=
  @merge wolstenholmeModulus 9 3751386 33198 14517717930542341134689970 16996137941369188085749951 shiftedRRLLLRL shiftedRRLLLRR

private theorem shiftedRRLLL : prTree wolstenholmeModulus 11 3718188 66396 = 16146792565682993308301898 :=
  @merge wolstenholmeModulus 10 3718188 66396 17138938672499475392419942 20178984413891835780301974 shiftedRRLLLL shiftedRRLLLR

private theorem shiftedRRLLRLL : prTree wolstenholmeModulus 9 3784584 16599 = 19314882997029908277870062 := by decide +kernel

private theorem shiftedRRLLRLR : prTree wolstenholmeModulus 9 3801183 16599 = 9503119060824455035686752 := by decide +kernel

private theorem shiftedRRLLRL : prTree wolstenholmeModulus 10 3784584 33198 = 6164026843978600959321188 :=
  @merge wolstenholmeModulus 9 3784584 33198 19314882997029908277870062 9503119060824455035686752 shiftedRRLLRLL shiftedRRLLRLR

private theorem shiftedRRLLRRL : prTree wolstenholmeModulus 9 3817782 16599 = 1259884324423065506907585 := by decide +kernel

private theorem shiftedRRLLRRR : prTree wolstenholmeModulus 9 3834381 16599 = 18545780295024291184460813 := by decide +kernel

private theorem shiftedRRLLRR : prTree wolstenholmeModulus 10 3817782 33198 = 11570830670921966133120555 :=
  @merge wolstenholmeModulus 9 3817782 33198 1259884324423065506907585 18545780295024291184460813 shiftedRRLLRRL shiftedRRLLRRR

private theorem shiftedRRLLR : prTree wolstenholmeModulus 11 3784584 66396 = 8771945316169833753335920 :=
  @merge wolstenholmeModulus 10 3784584 66396 6164026843978600959321188 11570830670921966133120555 shiftedRRLLRL shiftedRRLLRR

private theorem shiftedRRLL : prTree wolstenholmeModulus 12 3718188 132792 = 10960320999347014924366624 :=
  @merge wolstenholmeModulus 11 3718188 132792 16146792565682993308301898 8771945316169833753335920 shiftedRRLLL shiftedRRLLR

private theorem shiftedRRLRLLL : prTree wolstenholmeModulus 9 3850980 16599 = 13339561811474147330049544 := by decide +kernel

private theorem shiftedRRLRLLR : prTree wolstenholmeModulus 9 3867579 16599 = 10288972381503244543123376 := by decide +kernel

private theorem shiftedRRLRLL : prTree wolstenholmeModulus 10 3850980 33198 = 4051377715631440666234728 :=
  @merge wolstenholmeModulus 9 3850980 33198 13339561811474147330049544 10288972381503244543123376 shiftedRRLRLLL shiftedRRLRLLR

private theorem shiftedRRLRLRL : prTree wolstenholmeModulus 9 3884178 16599 = 2109921362261799043224147 := by decide +kernel

private theorem shiftedRRLRLRR : prTree wolstenholmeModulus 9 3900777 16599 = 1174714380662063074522523 := by decide +kernel

private theorem shiftedRRLRLR : prTree wolstenholmeModulus 10 3884178 33198 = 1122807175264133420205140 :=
  @merge wolstenholmeModulus 9 3884178 33198 2109921362261799043224147 1174714380662063074522523 shiftedRRLRLRL shiftedRRLRLRR

private theorem shiftedRRLRL : prTree wolstenholmeModulus 11 3850980 66396 = 8538859848934946290199701 :=
  @merge wolstenholmeModulus 10 3850980 66396 4051377715631440666234728 1122807175264133420205140 shiftedRRLRLL shiftedRRLRLR

private theorem shiftedRRLRRLL : prTree wolstenholmeModulus 9 3917376 16599 = 16849347538416983597759179 := by decide +kernel

private theorem shiftedRRLRRLR : prTree wolstenholmeModulus 9 3933975 16599 = 9266241561429629645813769 := by decide +kernel

private theorem shiftedRRLRRL : prTree wolstenholmeModulus 10 3917376 33198 = 11452198026050022284497866 :=
  @merge wolstenholmeModulus 9 3917376 33198 16849347538416983597759179 9266241561429629645813769 shiftedRRLRRLL shiftedRRLRRLR

private theorem shiftedRRLRRRL : prTree wolstenholmeModulus 9 3950574 16599 = 16766594448944018249043661 := by decide +kernel

private theorem shiftedRRLRRRR : prTree wolstenholmeModulus 9 3967173 16600 = 3126345043560061568244012 := by decide +kernel

private theorem shiftedRRLRRR : prTree wolstenholmeModulus 10 3950574 33199 = 13822956995083098273378705 :=
  @merge wolstenholmeModulus 9 3950574 33199 16766594448944018249043661 3126345043560061568244012 shiftedRRLRRRL shiftedRRLRRRR

private theorem shiftedRRLRR : prTree wolstenholmeModulus 11 3917376 66397 = 2761175089080617825348806 :=
  @merge wolstenholmeModulus 10 3917376 66397 11452198026050022284497866 13822956995083098273378705 shiftedRRLRRL shiftedRRLRRR

private theorem shiftedRRLR : prTree wolstenholmeModulus 12 3850980 132793 = 16140065595113055029679008 :=
  @merge wolstenholmeModulus 11 3850980 132793 8538859848934946290199701 2761175089080617825348806 shiftedRRLRL shiftedRRLRR

private theorem shiftedRRL : prTree wolstenholmeModulus 13 3718188 265585 = 540532967102738867581093 :=
  @merge wolstenholmeModulus 12 3718188 265585 10960320999347014924366624 16140065595113055029679008 shiftedRRLL shiftedRRLR

private theorem shiftedRRRLLLL : prTree wolstenholmeModulus 9 3983773 16599 = 19504629156993300664480698 := by decide +kernel

private theorem shiftedRRRLLLR : prTree wolstenholmeModulus 9 4000372 16599 = 14171949168428693479328907 := by decide +kernel

private theorem shiftedRRRLLL : prTree wolstenholmeModulus 10 3983773 33198 = 8233006359418185857231957 :=
  @merge wolstenholmeModulus 9 3983773 33198 19504629156993300664480698 14171949168428693479328907 shiftedRRRLLLL shiftedRRRLLLR

private theorem shiftedRRRLLRL : prTree wolstenholmeModulus 9 4016971 16599 = 17100795620967385751228242 := by decide +kernel

private theorem shiftedRRRLLRR : prTree wolstenholmeModulus 9 4033570 16599 = 7970380121307984215095361 := by decide +kernel

private theorem shiftedRRRLLR : prTree wolstenholmeModulus 10 4016971 33198 = 1401442966449222089686097 :=
  @merge wolstenholmeModulus 9 4016971 33198 17100795620967385751228242 7970380121307984215095361 shiftedRRRLLRL shiftedRRRLLRR

private theorem shiftedRRRLL : prTree wolstenholmeModulus 11 3983773 66396 = 680061291449736875946516 :=
  @merge wolstenholmeModulus 10 3983773 66396 8233006359418185857231957 1401442966449222089686097 shiftedRRRLLL shiftedRRRLLR

private theorem shiftedRRRLRLL : prTree wolstenholmeModulus 9 4050169 16599 = 5173693888918239455787459 := by decide +kernel

private theorem shiftedRRRLRLR : prTree wolstenholmeModulus 9 4066768 16599 = 4613495520205289059673806 := by decide +kernel

private theorem shiftedRRRLRL : prTree wolstenholmeModulus 10 4050169 33198 = 18760845966234608592490488 :=
  @merge wolstenholmeModulus 9 4050169 33198 5173693888918239455787459 4613495520205289059673806 shiftedRRRLRLL shiftedRRRLRLR

private theorem shiftedRRRLRRL : prTree wolstenholmeModulus 9 4083367 16599 = 2213723303968714858980554 := by decide +kernel

private theorem shiftedRRRLRRR : prTree wolstenholmeModulus 9 4099966 16599 = 402913156585836225092734 := by decide +kernel

private theorem shiftedRRRLRR : prTree wolstenholmeModulus 10 4083367 33198 = 9085074119408275109795485 :=
  @merge wolstenholmeModulus 9 4083367 33198 2213723303968714858980554 402913156585836225092734 shiftedRRRLRRL shiftedRRRLRRR

private theorem shiftedRRRLR : prTree wolstenholmeModulus 11 4050169 66396 = 18590554610440701104383542 :=
  @merge wolstenholmeModulus 10 4050169 66396 18760845966234608592490488 9085074119408275109795485 shiftedRRRLRL shiftedRRRLRR

private theorem shiftedRRRL : prTree wolstenholmeModulus 12 3983773 132792 = 14678010716744218614485700 :=
  @merge wolstenholmeModulus 11 3983773 132792 680061291449736875946516 18590554610440701104383542 shiftedRRRLL shiftedRRRLR

private theorem shiftedRRRRLLL : prTree wolstenholmeModulus 9 4116565 16599 = 9648515192236876917856988 := by decide +kernel

private theorem shiftedRRRRLLR : prTree wolstenholmeModulus 9 4133164 16599 = 18120630623959078935383754 := by decide +kernel

private theorem shiftedRRRRLL : prTree wolstenholmeModulus 10 4116565 33198 = 17579650970122679590705355 :=
  @merge wolstenholmeModulus 9 4116565 33198 9648515192236876917856988 18120630623959078935383754 shiftedRRRRLLL shiftedRRRRLLR

private theorem shiftedRRRRLRL : prTree wolstenholmeModulus 9 4149763 16599 = 6759012402083534653920551 := by decide +kernel

private theorem shiftedRRRRLRR : prTree wolstenholmeModulus 9 4166362 16599 = 13966328623243459882731176 := by decide +kernel

private theorem shiftedRRRRLR : prTree wolstenholmeModulus 10 4149763 33198 = 14353221303008979525488226 :=
  @merge wolstenholmeModulus 9 4149763 33198 6759012402083534653920551 13966328623243459882731176 shiftedRRRRLRL shiftedRRRRLRR

private theorem shiftedRRRRL : prTree wolstenholmeModulus 11 4116565 66396 = 6042929382724888346588021 :=
  @merge wolstenholmeModulus 10 4116565 66396 17579650970122679590705355 14353221303008979525488226 shiftedRRRRLL shiftedRRRRLR

private theorem shiftedRRRRRLL : prTree wolstenholmeModulus 9 4182961 16599 = 10996583138770514127586687 := by decide +kernel

private theorem shiftedRRRRRLR : prTree wolstenholmeModulus 9 4199560 16599 = 18588439736304461019381557 := by decide +kernel

private theorem shiftedRRRRRL : prTree wolstenholmeModulus 10 4182961 33198 = 294170212983551104400361 :=
  @merge wolstenholmeModulus 9 4182961 33198 10996583138770514127586687 18588439736304461019381557 shiftedRRRRRLL shiftedRRRRRLR

private theorem shiftedRRRRRRL : prTree wolstenholmeModulus 9 4216159 16599 = 16659780684091237336724890 := by decide +kernel

private theorem shiftedRRRRRRR : prTree wolstenholmeModulus 9 4232758 16600 = 11485373702718941902820986 := by decide +kernel

private theorem shiftedRRRRRR : prTree wolstenholmeModulus 10 4216159 33199 = 5711722536806897027348913 :=
  @merge wolstenholmeModulus 9 4216159 33199 16659780684091237336724890 11485373702718941902820986 shiftedRRRRRRL shiftedRRRRRRR

private theorem shiftedRRRRR : prTree wolstenholmeModulus 11 4182961 66397 = 4238302435711179804827865 :=
  @merge wolstenholmeModulus 10 4182961 66397 294170212983551104400361 5711722536806897027348913 shiftedRRRRRL shiftedRRRRRR

private theorem shiftedRRRR : prTree wolstenholmeModulus 12 4116565 132793 = 12770430229924175858876173 :=
  @merge wolstenholmeModulus 11 4116565 132793 6042929382724888346588021 4238302435711179804827865 shiftedRRRRL shiftedRRRRR

private theorem shiftedRRR : prTree wolstenholmeModulus 13 3983773 265585 = 10331990046434972223538886 :=
  @merge wolstenholmeModulus 12 3983773 265585 14678010716744218614485700 12770430229924175858876173 shiftedRRRL shiftedRRRR

private theorem shiftedRR : prTree wolstenholmeModulus 14 3718188 531170 = 6271379642972846706107585 :=
  @merge wolstenholmeModulus 13 3718188 531170 540532967102738867581093 10331990046434972223538886 shiftedRRL shiftedRRR

private theorem shiftedR : prTree wolstenholmeModulus 15 3187019 1062339 = 15376802288235848809214352 :=
  @merge wolstenholmeModulus 14 3187019 1062339 12463671274987004765661577 6271379642972846706107585 shiftedRL shiftedRR

private theorem shifted : prTree wolstenholmeModulus 16 2124680 2124678 = 2124649033085037707030930 :=
  @merge wolstenholmeModulus 15 2124680 2124678 1698474539289815619896656 15376802288235848809214352 shiftedL shiftedR

private theorem ordinaryLLLLLLL : prTree wolstenholmeModulus 9 1 16599 = 15279088591183354690885734 := by decide +kernel

private theorem ordinaryLLLLLLR : prTree wolstenholmeModulus 9 16600 16599 = 14862107885618419764504523 := by decide +kernel

private theorem ordinaryLLLLLL : prTree wolstenholmeModulus 10 1 33198 = 19602127571582068184240246 :=
  @merge wolstenholmeModulus 9 1 33198 15279088591183354690885734 14862107885618419764504523 ordinaryLLLLLLL ordinaryLLLLLLR

private theorem ordinaryLLLLLRL : prTree wolstenholmeModulus 9 33199 16599 = 15369923514725142203494948 := by decide +kernel

private theorem ordinaryLLLLLRR : prTree wolstenholmeModulus 9 49798 16599 = 19598972891364091422422483 := by decide +kernel

private theorem ordinaryLLLLLR : prTree wolstenholmeModulus 10 33199 33198 = 10750610527133382747768378 :=
  @merge wolstenholmeModulus 9 33199 33198 15369923514725142203494948 19598972891364091422422483 ordinaryLLLLLRL ordinaryLLLLLRR

private theorem ordinaryLLLLL : prTree wolstenholmeModulus 11 1 66396 = 11216242256857401171988519 :=
  @merge wolstenholmeModulus 10 1 66396 19602127571582068184240246 10750610527133382747768378 ordinaryLLLLLL ordinaryLLLLLR

private theorem ordinaryLLLLRLL : prTree wolstenholmeModulus 9 66397 16599 = 19838811216812351972571592 := by decide +kernel

private theorem ordinaryLLLLRLR : prTree wolstenholmeModulus 9 82996 16599 = 19161684158744411264679097 := by decide +kernel

private theorem ordinaryLLLLRL : prTree wolstenholmeModulus 10 66397 33198 = 5807386466648208638062975 :=
  @merge wolstenholmeModulus 9 66397 33198 19838811216812351972571592 19161684158744411264679097 ordinaryLLLLRLL ordinaryLLLLRLR

private theorem ordinaryLLLLRRL : prTree wolstenholmeModulus 9 99595 16599 = 9703301191357295814617484 := by decide +kernel

private theorem ordinaryLLLLRRR : prTree wolstenholmeModulus 9 116194 16599 = 10886428891698902537531123 := by decide +kernel

private theorem ordinaryLLLLRR : prTree wolstenholmeModulus 10 99595 33198 = 19344795425344176902128071 :=
  @merge wolstenholmeModulus 9 99595 33198 9703301191357295814617484 10886428891698902537531123 ordinaryLLLLRRL ordinaryLLLLRRR

private theorem ordinaryLLLLR : prTree wolstenholmeModulus 11 66397 66396 = 8506272401640249377841975 :=
  @merge wolstenholmeModulus 10 66397 66396 5807386466648208638062975 19344795425344176902128071 ordinaryLLLLRL ordinaryLLLLRR

private theorem ordinaryLLLL : prTree wolstenholmeModulus 12 1 132792 = 128047581919616279880898 :=
  @merge wolstenholmeModulus 11 1 132792 11216242256857401171988519 8506272401640249377841975 ordinaryLLLLL ordinaryLLLLR

private theorem ordinaryLLLRLLL : prTree wolstenholmeModulus 9 132793 16599 = 10706745420181255523340779 := by decide +kernel

private theorem ordinaryLLLRLLR : prTree wolstenholmeModulus 9 149392 16599 = 8919151653061322059689431 := by decide +kernel

private theorem ordinaryLLLRLL : prTree wolstenholmeModulus 10 132793 33198 = 3423317652449544507216800 :=
  @merge wolstenholmeModulus 9 132793 33198 10706745420181255523340779 8919151653061322059689431 ordinaryLLLRLLL ordinaryLLLRLLR

private theorem ordinaryLLLRLRL : prTree wolstenholmeModulus 9 165991 16599 = 20036026948143890822072443 := by decide +kernel

private theorem ordinaryLLLRLRR : prTree wolstenholmeModulus 9 182590 16599 = 10462680298522469058973863 := by decide +kernel

private theorem ordinaryLLLRLR : prTree wolstenholmeModulus 10 165991 33198 = 18268566033839830408300786 :=
  @merge wolstenholmeModulus 9 165991 33198 20036026948143890822072443 10462680298522469058973863 ordinaryLLLRLRL ordinaryLLLRLRR

private theorem ordinaryLLLRL : prTree wolstenholmeModulus 11 132793 66396 = 8304359503323400971855869 :=
  @merge wolstenholmeModulus 10 132793 66396 3423317652449544507216800 18268566033839830408300786 ordinaryLLLRLL ordinaryLLLRLR

private theorem ordinaryLLLRRLL : prTree wolstenholmeModulus 9 199189 16599 = 19205224485610184727562979 := by decide +kernel

private theorem ordinaryLLLRRLR : prTree wolstenholmeModulus 9 215788 16599 = 9235354359407002310438708 := by decide +kernel

private theorem ordinaryLLLRRL : prTree wolstenholmeModulus 10 199189 33198 = 899297889099959893971695 :=
  @merge wolstenholmeModulus 9 199189 33198 19205224485610184727562979 9235354359407002310438708 ordinaryLLLRRLL ordinaryLLLRRLR

private theorem ordinaryLLLRRRL : prTree wolstenholmeModulus 9 232387 16599 = 4670523256987317380351819 := by decide +kernel

private theorem ordinaryLLLRRRR : prTree wolstenholmeModulus 9 248986 16599 = 4853063988048108746202217 := by decide +kernel

private theorem ordinaryLLLRRR : prTree wolstenholmeModulus 10 232387 33198 = 2858578584073542673900025 :=
  @merge wolstenholmeModulus 9 232387 33198 4670523256987317380351819 4853063988048108746202217 ordinaryLLLRRRL ordinaryLLLRRRR

private theorem ordinaryLLLRR : prTree wolstenholmeModulus 11 199189 66396 = 13663072690436124035308484 :=
  @merge wolstenholmeModulus 10 199189 66396 899297889099959893971695 2858578584073542673900025 ordinaryLLLRRL ordinaryLLLRRR

private theorem ordinaryLLLR : prTree wolstenholmeModulus 12 132793 132792 = 11184877880954422792288180 :=
  @merge wolstenholmeModulus 11 132793 132792 8304359503323400971855869 13663072690436124035308484 ordinaryLLLRL ordinaryLLLRR

private theorem ordinaryLLL : prTree wolstenholmeModulus 13 1 265584 = 16862291645086214223691796 :=
  @merge wolstenholmeModulus 12 1 265584 128047581919616279880898 11184877880954422792288180 ordinaryLLLL ordinaryLLLR

private theorem ordinaryLLRLLLL : prTree wolstenholmeModulus 9 265585 16599 = 1094048381415474790413374 := by decide +kernel

private theorem ordinaryLLRLLLR : prTree wolstenholmeModulus 9 282184 16599 = 18653805684857815010748418 := by decide +kernel

private theorem ordinaryLLRLLL : prTree wolstenholmeModulus 10 265585 33198 = 2932056708119964807610519 :=
  @merge wolstenholmeModulus 9 265585 33198 1094048381415474790413374 18653805684857815010748418 ordinaryLLRLLLL ordinaryLLRLLLR

private theorem ordinaryLLRLLRL : prTree wolstenholmeModulus 9 298783 16599 = 6571786724330757187876937 := by decide +kernel

private theorem ordinaryLLRLLRR : prTree wolstenholmeModulus 9 315382 16599 = 3019433597926947074799225 := by decide +kernel

private theorem ordinaryLLRLLR : prTree wolstenholmeModulus 10 298783 33198 = 13261382305309780490313284 :=
  @merge wolstenholmeModulus 9 298783 33198 6571786724330757187876937 3019433597926947074799225 ordinaryLLRLLRL ordinaryLLRLLRR

private theorem ordinaryLLRLL : prTree wolstenholmeModulus 11 265585 66396 = 11795677421649797270875556 :=
  @merge wolstenholmeModulus 10 265585 66396 2932056708119964807610519 13261382305309780490313284 ordinaryLLRLLL ordinaryLLRLLR

private theorem ordinaryLLRLRLL : prTree wolstenholmeModulus 9 331981 16599 = 13515979875552187500538270 := by decide +kernel

private theorem ordinaryLLRLRLR : prTree wolstenholmeModulus 9 348580 16599 = 3176312416670823321614530 := by decide +kernel

private theorem ordinaryLLRLRL : prTree wolstenholmeModulus 10 331981 33198 = 7162051875931543946915076 :=
  @merge wolstenholmeModulus 9 331981 33198 13515979875552187500538270 3176312416670823321614530 ordinaryLLRLRLL ordinaryLLRLRLR

private theorem ordinaryLLRLRRL : prTree wolstenholmeModulus 9 365179 16599 = 2759573370158130982045519 := by decide +kernel

private theorem ordinaryLLRLRRR : prTree wolstenholmeModulus 9 381778 16599 = 19125494986303552514053941 := by decide +kernel

private theorem ordinaryLLRLRR : prTree wolstenholmeModulus 10 365179 33198 = 9134741568479669837438277 :=
  @merge wolstenholmeModulus 9 365179 33198 2759573370158130982045519 19125494986303552514053941 ordinaryLLRLRRL ordinaryLLRLRRR

private theorem ordinaryLLRLR : prTree wolstenholmeModulus 11 331981 66396 = 18654526715295783321956959 :=
  @merge wolstenholmeModulus 10 331981 66396 7162051875931543946915076 9134741568479669837438277 ordinaryLLRLRL ordinaryLLRLRR

private theorem ordinaryLLRL : prTree wolstenholmeModulus 12 265585 132792 = 9415999279680656531718821 :=
  @merge wolstenholmeModulus 11 265585 132792 11795677421649797270875556 18654526715295783321956959 ordinaryLLRLL ordinaryLLRLR

private theorem ordinaryLLRRLLL : prTree wolstenholmeModulus 9 398377 16599 = 15710511440366641265929493 := by decide +kernel

private theorem ordinaryLLRRLLR : prTree wolstenholmeModulus 9 414976 16599 = 20033864498288147388361172 := by decide +kernel

private theorem ordinaryLLRRLL : prTree wolstenholmeModulus 10 398377 33198 = 15150235305617049292137811 :=
  @merge wolstenholmeModulus 9 398377 33198 15710511440366641265929493 20033864498288147388361172 ordinaryLLRRLLL ordinaryLLRRLLR

private theorem ordinaryLLRRLRL : prTree wolstenholmeModulus 9 431575 16599 = 12441779680460291398055075 := by decide +kernel

private theorem ordinaryLLRRLRR : prTree wolstenholmeModulus 9 448174 16599 = 13422718509528000612322500 := by decide +kernel

private theorem ordinaryLLRRLR : prTree wolstenholmeModulus 10 431575 33198 = 42051908222488805640743 :=
  @merge wolstenholmeModulus 9 431575 33198 12441779680460291398055075 13422718509528000612322500 ordinaryLLRRLRL ordinaryLLRRLRR

private theorem ordinaryLLRRL : prTree wolstenholmeModulus 11 398377 66396 = 5214743357167450654175062 :=
  @merge wolstenholmeModulus 10 398377 66396 15150235305617049292137811 42051908222488805640743 ordinaryLLRRLL ordinaryLLRRLR

private theorem ordinaryLLRRRLL : prTree wolstenholmeModulus 9 464773 16599 = 2639818336743303219824282 := by decide +kernel

private theorem ordinaryLLRRRLR : prTree wolstenholmeModulus 9 481372 16599 = 6940861844249535475556632 := by decide +kernel

private theorem ordinaryLLRRRL : prTree wolstenholmeModulus 10 464773 33198 = 17158666677859939193580879 :=
  @merge wolstenholmeModulus 9 464773 33198 2639818336743303219824282 6940861844249535475556632 ordinaryLLRRRLL ordinaryLLRRRLR

private theorem ordinaryLLRRRRL : prTree wolstenholmeModulus 9 497971 16599 = 15806556970870052185407389 := by decide +kernel

private theorem ordinaryLLRRRRR : prTree wolstenholmeModulus 9 514570 16600 = 9269103326301814814285593 := by decide +kernel

private theorem ordinaryLLRRRR : prTree wolstenholmeModulus 10 497971 33199 = 10690186863353884140309767 :=
  @merge wolstenholmeModulus 9 497971 33199 15806556970870052185407389 9269103326301814814285593 ordinaryLLRRRRL ordinaryLLRRRRR

private theorem ordinaryLLRRR : prTree wolstenholmeModulus 11 464773 66397 = 9765654966588007297142471 :=
  @merge wolstenholmeModulus 10 464773 66397 17158666677859939193580879 10690186863353884140309767 ordinaryLLRRRL ordinaryLLRRRR

private theorem ordinaryLLRR : prTree wolstenholmeModulus 12 398377 132793 = 2183875103073693652092540 :=
  @merge wolstenholmeModulus 11 398377 132793 5214743357167450654175062 9765654966588007297142471 ordinaryLLRRL ordinaryLLRRR

private theorem ordinaryLLR : prTree wolstenholmeModulus 13 265585 265585 = 7001087491937267819793330 :=
  @merge wolstenholmeModulus 12 265585 265585 9415999279680656531718821 2183875103073693652092540 ordinaryLLRL ordinaryLLRR

private theorem ordinaryLL : prTree wolstenholmeModulus 14 1 531169 = 18549875913168689897526403 :=
  @merge wolstenholmeModulus 13 1 531169 16862291645086214223691796 7001087491937267819793330 ordinaryLLL ordinaryLLR

private theorem ordinaryLRLLLLL : prTree wolstenholmeModulus 9 531170 16599 = 4339910404486600327309439 := by decide +kernel

private theorem ordinaryLRLLLLR : prTree wolstenholmeModulus 9 547769 16599 = 752054357149278585144479 := by decide +kernel

private theorem ordinaryLRLLLL : prTree wolstenholmeModulus 10 531170 33198 = 501125453280921174854128 :=
  @merge wolstenholmeModulus 9 531170 33198 4339910404486600327309439 752054357149278585144479 ordinaryLRLLLLL ordinaryLRLLLLR

private theorem ordinaryLRLLLRL : prTree wolstenholmeModulus 9 564368 16599 = 4328368075074613261995795 := by decide +kernel

private theorem ordinaryLRLLLRR : prTree wolstenholmeModulus 9 580967 16599 = 18765141082181786683049985 := by decide +kernel

private theorem ordinaryLRLLLR : prTree wolstenholmeModulus 10 564368 33198 = 12146210985042392120335205 :=
  @merge wolstenholmeModulus 9 564368 33198 4328368075074613261995795 18765141082181786683049985 ordinaryLRLLLRL ordinaryLRLLLRR

private theorem ordinaryLRLLL : prTree wolstenholmeModulus 11 531170 66396 = 1229081124116755863223236 :=
  @merge wolstenholmeModulus 10 531170 66396 501125453280921174854128 12146210985042392120335205 ordinaryLRLLLL ordinaryLRLLLR

private theorem ordinaryLRLLRLL : prTree wolstenholmeModulus 9 597566 16599 = 15713329629763528079795427 := by decide +kernel

private theorem ordinaryLRLLRLR : prTree wolstenholmeModulus 9 614165 16599 = 3834743435867546160443275 := by decide +kernel

private theorem ordinaryLRLLRL : prTree wolstenholmeModulus 10 597566 33198 = 7231321022805898246702224 :=
  @merge wolstenholmeModulus 9 597566 33198 15713329629763528079795427 3834743435867546160443275 ordinaryLRLLRLL ordinaryLRLLRLR

private theorem ordinaryLRLLRRL : prTree wolstenholmeModulus 9 630764 16599 = 12060235949911272577051243 := by decide +kernel

private theorem ordinaryLRLLRRR : prTree wolstenholmeModulus 9 647363 16599 = 14221786089974003580347705 := by decide +kernel

private theorem ordinaryLRLLRR : prTree wolstenholmeModulus 10 630764 33198 = 20092662315797790169581540 :=
  @merge wolstenholmeModulus 9 630764 33198 12060235949911272577051243 14221786089974003580347705 ordinaryLRLLRRL ordinaryLRLLRRR

private theorem ordinaryLRLLR : prTree wolstenholmeModulus 11 597566 66396 = 7609774273764346485653538 :=
  @merge wolstenholmeModulus 10 597566 66396 7231321022805898246702224 20092662315797790169581540 ordinaryLRLLRL ordinaryLRLLRR

private theorem ordinaryLRLL : prTree wolstenholmeModulus 12 531170 132792 = 16807299155931218916724169 :=
  @merge wolstenholmeModulus 11 531170 132792 1229081124116755863223236 7609774273764346485653538 ordinaryLRLLL ordinaryLRLLR

private theorem ordinaryLRLRLLL : prTree wolstenholmeModulus 9 663962 16599 = 12015863928578896665041493 := by decide +kernel

private theorem ordinaryLRLRLLR : prTree wolstenholmeModulus 9 680561 16599 = 14285113879373818603120790 := by decide +kernel

private theorem ordinaryLRLRLL : prTree wolstenholmeModulus 10 663962 33198 = 10539107073642107053470847 :=
  @merge wolstenholmeModulus 9 663962 33198 12015863928578896665041493 14285113879373818603120790 ordinaryLRLRLLL ordinaryLRLRLLR

private theorem ordinaryLRLRLRL : prTree wolstenholmeModulus 9 697160 16599 = 3382431337195965314138915 := by decide +kernel

private theorem ordinaryLRLRLRR : prTree wolstenholmeModulus 9 713759 16599 = 3267696895182496055142287 := by decide +kernel

private theorem ordinaryLRLRLR : prTree wolstenholmeModulus 10 697160 33198 = 18414749468147676701307171 :=
  @merge wolstenholmeModulus 9 697160 33198 3382431337195965314138915 3267696895182496055142287 ordinaryLRLRLRL ordinaryLRLRLRR

private theorem ordinaryLRLRL : prTree wolstenholmeModulus 11 663962 66396 = 13121830285332252725069820 :=
  @merge wolstenholmeModulus 10 663962 66396 10539107073642107053470847 18414749468147676701307171 ordinaryLRLRLL ordinaryLRLRLR

private theorem ordinaryLRLRRLL : prTree wolstenholmeModulus 9 730358 16599 = 4725841512858410673892463 := by decide +kernel

private theorem ordinaryLRLRRLR : prTree wolstenholmeModulus 9 746957 16599 = 5469398944722645791358870 := by decide +kernel

private theorem ordinaryLRLRRL : prTree wolstenholmeModulus 10 730358 33198 = 17065291281595127777404918 :=
  @merge wolstenholmeModulus 9 730358 33198 4725841512858410673892463 5469398944722645791358870 ordinaryLRLRRLL ordinaryLRLRRLR

private theorem ordinaryLRLRRRL : prTree wolstenholmeModulus 9 763556 16599 = 9936413531145509557943814 := by decide +kernel

private theorem ordinaryLRLRRRR : prTree wolstenholmeModulus 9 780155 16600 = 18984695529583437454759829 := by decide +kernel

private theorem ordinaryLRLRRR : prTree wolstenholmeModulus 10 763556 33199 = 17733937243271238659141968 :=
  @merge wolstenholmeModulus 9 763556 33199 9936413531145509557943814 18984695529583437454759829 ordinaryLRLRRRL ordinaryLRLRRRR

private theorem ordinaryLRLRR : prTree wolstenholmeModulus 11 730358 66397 = 12818332970669449941081331 :=
  @merge wolstenholmeModulus 10 730358 66397 17065291281595127777404918 17733937243271238659141968 ordinaryLRLRRL ordinaryLRLRRR

private theorem ordinaryLRLR : prTree wolstenholmeModulus 12 663962 132793 = 1982769801361145281962842 :=
  @merge wolstenholmeModulus 11 663962 132793 13121830285332252725069820 12818332970669449941081331 ordinaryLRLRL ordinaryLRLRR

private theorem ordinaryLRL : prTree wolstenholmeModulus 13 531170 265585 = 3777609832268403693372696 :=
  @merge wolstenholmeModulus 12 531170 265585 16807299155931218916724169 1982769801361145281962842 ordinaryLRLL ordinaryLRLR

private theorem ordinaryLRRLLLL : prTree wolstenholmeModulus 9 796755 16599 = 8322705562214785094160399 := by decide +kernel

private theorem ordinaryLRRLLLR : prTree wolstenholmeModulus 9 813354 16599 = 16579929894853054145516563 := by decide +kernel

private theorem ordinaryLRRLLL : prTree wolstenholmeModulus 10 796755 33198 = 8222815252366899121652310 :=
  @merge wolstenholmeModulus 9 796755 33198 8322705562214785094160399 16579929894853054145516563 ordinaryLRRLLLL ordinaryLRRLLLR

private theorem ordinaryLRRLLRL : prTree wolstenholmeModulus 9 829953 16599 = 8064596179150820003030135 := by decide +kernel

private theorem ordinaryLRRLLRR : prTree wolstenholmeModulus 9 846552 16599 = 7835075733258835668888183 := by decide +kernel

private theorem ordinaryLRRLLR : prTree wolstenholmeModulus 10 829953 33198 = 6020017559495992485659793 :=
  @merge wolstenholmeModulus 9 829953 33198 8064596179150820003030135 7835075733258835668888183 ordinaryLRRLLRL ordinaryLRRLLRR

private theorem ordinaryLRRLL : prTree wolstenholmeModulus 11 796755 66396 = 10776863500976244130905115 :=
  @merge wolstenholmeModulus 10 796755 66396 8222815252366899121652310 6020017559495992485659793 ordinaryLRRLLL ordinaryLRRLLR

private theorem ordinaryLRRLRLL : prTree wolstenholmeModulus 9 863151 16599 = 13652129623213735238559220 := by decide +kernel

private theorem ordinaryLRRLRLR : prTree wolstenholmeModulus 9 879750 16599 = 5336880403640837723580378 := by decide +kernel

private theorem ordinaryLRRLRL : prTree wolstenholmeModulus 10 863151 33198 = 20263525098672623321262541 :=
  @merge wolstenholmeModulus 9 863151 33198 13652129623213735238559220 5336880403640837723580378 ordinaryLRRLRLL ordinaryLRRLRLR

private theorem ordinaryLRRLRRL : prTree wolstenholmeModulus 9 896349 16599 = 2188625334036872109893213 := by decide +kernel

private theorem ordinaryLRRLRRR : prTree wolstenholmeModulus 9 912948 16599 = 6728608233260473730458204 := by decide +kernel

private theorem ordinaryLRRLRR : prTree wolstenholmeModulus 10 896349 33198 = 605548856244642812987629 :=
  @merge wolstenholmeModulus 9 896349 33198 2188625334036872109893213 6728608233260473730458204 ordinaryLRRLRRL ordinaryLRRLRRR

private theorem ordinaryLRRLR : prTree wolstenholmeModulus 11 863151 66396 = 14443327850881720033106614 :=
  @merge wolstenholmeModulus 10 863151 66396 20263525098672623321262541 605548856244642812987629 ordinaryLRRLRL ordinaryLRRLRR

private theorem ordinaryLRRL : prTree wolstenholmeModulus 12 796755 132792 = 1971369548100793849106042 :=
  @merge wolstenholmeModulus 11 796755 132792 10776863500976244130905115 14443327850881720033106614 ordinaryLRRLL ordinaryLRRLR

private theorem ordinaryLRRRLLL : prTree wolstenholmeModulus 9 929547 16599 = 5985865485655595082186252 := by decide +kernel

private theorem ordinaryLRRRLLR : prTree wolstenholmeModulus 9 946146 16599 = 18575739858658874416027244 := by decide +kernel

private theorem ordinaryLRRRLL : prTree wolstenholmeModulus 10 929547 33198 = 2968832531007566795620807 :=
  @merge wolstenholmeModulus 9 929547 33198 5985865485655595082186252 18575739858658874416027244 ordinaryLRRRLLL ordinaryLRRRLLR

private theorem ordinaryLRRRLRL : prTree wolstenholmeModulus 9 962745 16599 = 2892358357351843807410809 := by decide +kernel

private theorem ordinaryLRRRLRR : prTree wolstenholmeModulus 9 979344 16599 = 11643618189815062636450842 := by decide +kernel

private theorem ordinaryLRRRLR : prTree wolstenholmeModulus 10 962745 33198 = 10605985216451065871913659 :=
  @merge wolstenholmeModulus 9 962745 33198 2892358357351843807410809 11643618189815062636450842 ordinaryLRRRLRL ordinaryLRRRLRR

private theorem ordinaryLRRRL : prTree wolstenholmeModulus 11 929547 66396 = 8148104230476570454827287 :=
  @merge wolstenholmeModulus 10 929547 66396 2968832531007566795620807 10605985216451065871913659 ordinaryLRRRLL ordinaryLRRRLR

private theorem ordinaryLRRRRLL : prTree wolstenholmeModulus 9 995943 16599 = 14662374331070621081151761 := by decide +kernel

private theorem ordinaryLRRRRLR : prTree wolstenholmeModulus 9 1012542 16599 = 5035876483097283989614012 := by decide +kernel

private theorem ordinaryLRRRRL : prTree wolstenholmeModulus 10 995943 33198 = 18661586192899803999647531 :=
  @merge wolstenholmeModulus 9 995943 33198 14662374331070621081151761 5035876483097283989614012 ordinaryLRRRRLL ordinaryLRRRRLR

private theorem ordinaryLRRRRRL : prTree wolstenholmeModulus 9 1029141 16599 = 4463595583433731103605057 := by decide +kernel

private theorem ordinaryLRRRRRR : prTree wolstenholmeModulus 9 1045740 16600 = 3230568483031023828159170 := by decide +kernel

private theorem ordinaryLRRRRR : prTree wolstenholmeModulus 10 1029141 33199 = 18825499361417427054771306 :=
  @merge wolstenholmeModulus 9 1029141 33199 4463595583433731103605057 3230568483031023828159170 ordinaryLRRRRRL ordinaryLRRRRRR

private theorem ordinaryLRRRR : prTree wolstenholmeModulus 11 995943 66397 = 5756974669277068880507857 :=
  @merge wolstenholmeModulus 10 995943 66397 18661586192899803999647531 18825499361417427054771306 ordinaryLRRRRL ordinaryLRRRRR

private theorem ordinaryLRRR : prTree wolstenholmeModulus 12 929547 132793 = 9928669645487385111029976 :=
  @merge wolstenholmeModulus 11 929547 132793 8148104230476570454827287 5756974669277068880507857 ordinaryLRRRL ordinaryLRRRR

private theorem ordinaryLRR : prTree wolstenholmeModulus 13 796755 265585 = 11170067311593720552591710 :=
  @merge wolstenholmeModulus 12 796755 265585 1971369548100793849106042 9928669645487385111029976 ordinaryLRRL ordinaryLRRR

private theorem ordinaryLR : prTree wolstenholmeModulus 14 531170 531170 = 16147903195136894135003984 :=
  @merge wolstenholmeModulus 13 531170 531170 3777609832268403693372696 11170067311593720552591710 ordinaryLRL ordinaryLRR

private theorem ordinaryL : prTree wolstenholmeModulus 15 1 1062339 = 11108340294973692355008631 :=
  @merge wolstenholmeModulus 14 1 1062339 18549875913168689897526403 16147903195136894135003984 ordinaryLL ordinaryLR

private theorem ordinaryRLLLLLL : prTree wolstenholmeModulus 9 1062340 16599 = 19590443701954446507937546 := by decide +kernel

private theorem ordinaryRLLLLLR : prTree wolstenholmeModulus 9 1078939 16599 = 20198036594161339203287729 := by decide +kernel

private theorem ordinaryRLLLLL : prTree wolstenholmeModulus 10 1062340 33198 = 6651005387489883685053518 :=
  @merge wolstenholmeModulus 9 1062340 33198 19590443701954446507937546 20198036594161339203287729 ordinaryRLLLLLL ordinaryRLLLLLR

private theorem ordinaryRLLLLRL : prTree wolstenholmeModulus 9 1095538 16599 = 18865345575383069184356852 := by decide +kernel

private theorem ordinaryRLLLLRR : prTree wolstenholmeModulus 9 1112137 16599 = 1597605649468689627605520 := by decide +kernel

private theorem ordinaryRLLLLR : prTree wolstenholmeModulus 10 1095538 33198 = 13881937927502195025974253 :=
  @merge wolstenholmeModulus 9 1095538 33198 18865345575383069184356852 1597605649468689627605520 ordinaryRLLLLRL ordinaryRLLLLRR

private theorem ordinaryRLLLL : prTree wolstenholmeModulus 11 1062340 66396 = 10874610572419104702627934 :=
  @merge wolstenholmeModulus 10 1062340 66396 6651005387489883685053518 13881937927502195025974253 ordinaryRLLLLL ordinaryRLLLLR

private theorem ordinaryRLLLRLL : prTree wolstenholmeModulus 9 1128736 16599 = 8300772196175464812189391 := by decide +kernel

private theorem ordinaryRLLLRLR : prTree wolstenholmeModulus 9 1145335 16599 = 11434044558593232441080228 := by decide +kernel

private theorem ordinaryRLLLRL : prTree wolstenholmeModulus 10 1128736 33198 = 6302122749954155193763116 :=
  @merge wolstenholmeModulus 9 1128736 33198 8300772196175464812189391 11434044558593232441080228 ordinaryRLLLRLL ordinaryRLLLRLR

private theorem ordinaryRLLLRRL : prTree wolstenholmeModulus 9 1161934 16599 = 2203487228955658246508903 := by decide +kernel

private theorem ordinaryRLLLRRR : prTree wolstenholmeModulus 9 1178533 16599 = 19734389411314839330980570 := by decide +kernel

private theorem ordinaryRLLLRR : prTree wolstenholmeModulus 10 1161934 33198 = 13627647910138790676844234 :=
  @merge wolstenholmeModulus 9 1161934 33198 2203487228955658246508903 19734389411314839330980570 ordinaryRLLLRRL ordinaryRLLLRRR

private theorem ordinaryRLLLR : prTree wolstenholmeModulus 11 1128736 66396 = 2780667458180661896798183 :=
  @merge wolstenholmeModulus 10 1128736 66396 6302122749954155193763116 13627647910138790676844234 ordinaryRLLLRL ordinaryRLLLRR

private theorem ordinaryRLLL : prTree wolstenholmeModulus 12 1062340 132792 = 16533625877306752375188565 :=
  @merge wolstenholmeModulus 11 1062340 132792 10874610572419104702627934 2780667458180661896798183 ordinaryRLLLL ordinaryRLLLR

private theorem ordinaryRLLRLLL : prTree wolstenholmeModulus 9 1195132 16599 = 13270437594244143362798681 := by decide +kernel

private theorem ordinaryRLLRLLR : prTree wolstenholmeModulus 9 1211731 16599 = 13257475436215020012594717 := by decide +kernel

private theorem ordinaryRLLRLL : prTree wolstenholmeModulus 10 1195132 33198 = 18563001463432291159512099 :=
  @merge wolstenholmeModulus 9 1195132 33198 13270437594244143362798681 13257475436215020012594717 ordinaryRLLRLLL ordinaryRLLRLLR

private theorem ordinaryRLLRLRL : prTree wolstenholmeModulus 9 1228330 16599 = 14905978677367476421244132 := by decide +kernel

private theorem ordinaryRLLRLRR : prTree wolstenholmeModulus 9 1244929 16599 = 1753685240702676710921887 := by decide +kernel

private theorem ordinaryRLLRLR : prTree wolstenholmeModulus 10 1228330 33198 = 16868806919459659123023269 :=
  @merge wolstenholmeModulus 9 1228330 33198 14905978677367476421244132 1753685240702676710921887 ordinaryRLLRLRL ordinaryRLLRLRR

private theorem ordinaryRLLRL : prTree wolstenholmeModulus 11 1195132 66396 = 18041239047074566469433389 :=
  @merge wolstenholmeModulus 10 1195132 66396 18563001463432291159512099 16868806919459659123023269 ordinaryRLLRLL ordinaryRLLRLR

private theorem ordinaryRLLRRLL : prTree wolstenholmeModulus 9 1261528 16599 = 5384469608615525570064116 := by decide +kernel

private theorem ordinaryRLLRRLR : prTree wolstenholmeModulus 9 1278127 16599 = 2229515054141766160951352 := by decide +kernel

private theorem ordinaryRLLRRL : prTree wolstenholmeModulus 10 1261528 33198 = 10318090738375945957293664 :=
  @merge wolstenholmeModulus 9 1261528 33198 5384469608615525570064116 2229515054141766160951352 ordinaryRLLRRLL ordinaryRLLRRLR

private theorem ordinaryRLLRRRL : prTree wolstenholmeModulus 9 1294726 16599 = 16331418421287964217169322 := by decide +kernel

private theorem ordinaryRLLRRRR : prTree wolstenholmeModulus 9 1311325 16599 = 6357255692592122662881587 := by decide +kernel

private theorem ordinaryRLLRRR : prTree wolstenholmeModulus 10 1294726 33198 = 5194996223944693126024615 :=
  @merge wolstenholmeModulus 9 1294726 33198 16331418421287964217169322 6357255692592122662881587 ordinaryRLLRRRL ordinaryRLLRRRR

private theorem ordinaryRLLRR : prTree wolstenholmeModulus 11 1261528 66396 = 18931806137871683626189635 :=
  @merge wolstenholmeModulus 10 1261528 66396 10318090738375945957293664 5194996223944693126024615 ordinaryRLLRRL ordinaryRLLRRR

private theorem ordinaryRLLR : prTree wolstenholmeModulus 12 1195132 132792 = 4462308244610789571287031 :=
  @merge wolstenholmeModulus 11 1195132 132792 18041239047074566469433389 18931806137871683626189635 ordinaryRLLRL ordinaryRLLRR

private theorem ordinaryRLL : prTree wolstenholmeModulus 13 1062340 265584 = 17882856787438040813761376 :=
  @merge wolstenholmeModulus 12 1062340 265584 16533625877306752375188565 4462308244610789571287031 ordinaryRLLL ordinaryRLLR

private theorem ordinaryRLRLLLL : prTree wolstenholmeModulus 9 1327924 16599 = 2255965172125312684137503 := by decide +kernel

private theorem ordinaryRLRLLLR : prTree wolstenholmeModulus 9 1344523 16599 = 16300443927132348709557407 := by decide +kernel

private theorem ordinaryRLRLLL : prTree wolstenholmeModulus 10 1327924 33198 = 8906718369305403595949989 :=
  @merge wolstenholmeModulus 9 1327924 33198 2255965172125312684137503 16300443927132348709557407 ordinaryRLRLLLL ordinaryRLRLLLR

private theorem ordinaryRLRLLRL : prTree wolstenholmeModulus 9 1361122 16599 = 357585711811890202970761 := by decide +kernel

private theorem ordinaryRLRLLRR : prTree wolstenholmeModulus 9 1377721 16599 = 4918086725578545414331149 := by decide +kernel

private theorem ordinaryRLRLLR : prTree wolstenholmeModulus 10 1361122 33198 = 16724584492336730199138617 :=
  @merge wolstenholmeModulus 9 1361122 33198 357585711811890202970761 4918086725578545414331149 ordinaryRLRLLRL ordinaryRLRLLRR

private theorem ordinaryRLRLL : prTree wolstenholmeModulus 11 1327924 66396 = 10582507963500360326206890 :=
  @merge wolstenholmeModulus 10 1327924 66396 8906718369305403595949989 16724584492336730199138617 ordinaryRLRLLL ordinaryRLRLLR

private theorem ordinaryRLRLRLL : prTree wolstenholmeModulus 9 1394320 16599 = 11662854362549574534698251 := by decide +kernel

private theorem ordinaryRLRLRLR : prTree wolstenholmeModulus 9 1410919 16599 = 7929392177364915116068597 := by decide +kernel

private theorem ordinaryRLRLRL : prTree wolstenholmeModulus 10 1394320 33198 = 8203341927085326399218326 :=
  @merge wolstenholmeModulus 9 1394320 33198 11662854362549574534698251 7929392177364915116068597 ordinaryRLRLRLL ordinaryRLRLRLR

private theorem ordinaryRLRLRRL : prTree wolstenholmeModulus 9 1427518 16599 = 15653143324033186740478241 := by decide +kernel

private theorem ordinaryRLRLRRR : prTree wolstenholmeModulus 9 1444117 16599 = 6396397147070462456870870 := by decide +kernel

private theorem ordinaryRLRLRR : prTree wolstenholmeModulus 10 1427518 33198 = 17154205318919533995679477 :=
  @merge wolstenholmeModulus 9 1427518 33198 15653143324033186740478241 6396397147070462456870870 ordinaryRLRLRRL ordinaryRLRLRRR

private theorem ordinaryRLRLR : prTree wolstenholmeModulus 11 1394320 66396 = 9619849973545541235828649 :=
  @merge wolstenholmeModulus 10 1394320 66396 8203341927085326399218326 17154205318919533995679477 ordinaryRLRLRL ordinaryRLRLRR

private theorem ordinaryRLRL : prTree wolstenholmeModulus 12 1327924 132792 = 13222908583465514225387765 :=
  @merge wolstenholmeModulus 11 1327924 132792 10582507963500360326206890 9619849973545541235828649 ordinaryRLRLL ordinaryRLRLR

private theorem ordinaryRLRRLLL : prTree wolstenholmeModulus 9 1460716 16599 = 16484162660056599983565148 := by decide +kernel

private theorem ordinaryRLRRLLR : prTree wolstenholmeModulus 9 1477315 16599 = 7795113811239296758724156 := by decide +kernel

private theorem ordinaryRLRRLL : prTree wolstenholmeModulus 10 1460716 33198 = 16807718474530933831115393 :=
  @merge wolstenholmeModulus 9 1460716 33198 16484162660056599983565148 7795113811239296758724156 ordinaryRLRRLLL ordinaryRLRRLLR

private theorem ordinaryRLRRLRL : prTree wolstenholmeModulus 9 1493914 16599 = 4294242949233241126616086 := by decide +kernel

private theorem ordinaryRLRRLRR : prTree wolstenholmeModulus 9 1510513 16599 = 16246311708268016057639443 := by decide +kernel

private theorem ordinaryRLRRLR : prTree wolstenholmeModulus 10 1493914 33198 = 12178436889211976194702487 :=
  @merge wolstenholmeModulus 9 1493914 33198 4294242949233241126616086 16246311708268016057639443 ordinaryRLRRLRL ordinaryRLRRLRR

private theorem ordinaryRLRRL : prTree wolstenholmeModulus 11 1460716 66396 = 5920277740652762108603386 :=
  @merge wolstenholmeModulus 10 1460716 66396 16807718474530933831115393 12178436889211976194702487 ordinaryRLRRLL ordinaryRLRRLR

private theorem ordinaryRLRRRLL : prTree wolstenholmeModulus 9 1527112 16599 = 5772614212651889518665230 := by decide +kernel

private theorem ordinaryRLRRRLR : prTree wolstenholmeModulus 9 1543711 16599 = 13545217660864775722199585 := by decide +kernel

private theorem ordinaryRLRRRL : prTree wolstenholmeModulus 10 1527112 33198 = 5374587407120722480580029 :=
  @merge wolstenholmeModulus 9 1527112 33198 5772614212651889518665230 13545217660864775722199585 ordinaryRLRRRLL ordinaryRLRRRLR

private theorem ordinaryRLRRRRL : prTree wolstenholmeModulus 9 1560310 16599 = 2490047405298216165661414 := by decide +kernel

private theorem ordinaryRLRRRRR : prTree wolstenholmeModulus 9 1576909 16600 = 11595220543641620271598497 := by decide +kernel

private theorem ordinaryRLRRRR : prTree wolstenholmeModulus 10 1560310 33199 = 1730344695260002222880774 :=
  @merge wolstenholmeModulus 9 1560310 33199 2490047405298216165661414 11595220543641620271598497 ordinaryRLRRRRL ordinaryRLRRRRR

private theorem ordinaryRLRRR : prTree wolstenholmeModulus 11 1527112 66397 = 8873305405966539577479207 :=
  @merge wolstenholmeModulus 10 1527112 66397 5374587407120722480580029 1730344695260002222880774 ordinaryRLRRRL ordinaryRLRRRR

private theorem ordinaryRLRR : prTree wolstenholmeModulus 12 1460716 132793 = 4844664421344900502481229 :=
  @merge wolstenholmeModulus 11 1460716 132793 5920277740652762108603386 8873305405966539577479207 ordinaryRLRRL ordinaryRLRRR

private theorem ordinaryRLR : prTree wolstenholmeModulus 13 1327924 265585 = 17573453230270922792730694 :=
  @merge wolstenholmeModulus 12 1327924 265585 13222908583465514225387765 4844664421344900502481229 ordinaryRLRL ordinaryRLRR

private theorem ordinaryRL : prTree wolstenholmeModulus 14 1062340 531169 = 4565791293116739889867623 :=
  @merge wolstenholmeModulus 13 1062340 531169 17882856787438040813761376 17573453230270922792730694 ordinaryRLL ordinaryRLR

private theorem ordinaryRRLLLLL : prTree wolstenholmeModulus 9 1593509 16599 = 1241686776964624098770786 := by decide +kernel

private theorem ordinaryRRLLLLR : prTree wolstenholmeModulus 9 1610108 16599 = 2119774048758932023138404 := by decide +kernel

private theorem ordinaryRRLLLL : prTree wolstenholmeModulus 10 1593509 33198 = 16566744269375020351541697 :=
  @merge wolstenholmeModulus 9 1593509 33198 1241686776964624098770786 2119774048758932023138404 ordinaryRRLLLLL ordinaryRRLLLLR

private theorem ordinaryRRLLLRL : prTree wolstenholmeModulus 9 1626707 16599 = 10816741057520191461044067 := by decide +kernel

private theorem ordinaryRRLLLRR : prTree wolstenholmeModulus 9 1643306 16599 = 4410863478258215097767357 := by decide +kernel

private theorem ordinaryRRLLLR : prTree wolstenholmeModulus 10 1626707 33198 = 5576845064999682758893169 :=
  @merge wolstenholmeModulus 9 1626707 33198 10816741057520191461044067 4410863478258215097767357 ordinaryRRLLLRL ordinaryRRLLLRR

private theorem ordinaryRRLLL : prTree wolstenholmeModulus 11 1593509 66396 = 15241891414011246380965582 :=
  @merge wolstenholmeModulus 10 1593509 66396 16566744269375020351541697 5576845064999682758893169 ordinaryRRLLLL ordinaryRRLLLR

private theorem ordinaryRRLLRLL : prTree wolstenholmeModulus 9 1659905 16599 = 12252463393047096655578627 := by decide +kernel

private theorem ordinaryRRLLRLR : prTree wolstenholmeModulus 9 1676504 16599 = 17832685565547607245125164 := by decide +kernel

private theorem ordinaryRRLLRL : prTree wolstenholmeModulus 10 1659905 33198 = 15418669861724792942944334 :=
  @merge wolstenholmeModulus 9 1659905 33198 12252463393047096655578627 17832685565547607245125164 ordinaryRRLLRLL ordinaryRRLLRLR

private theorem ordinaryRRLLRRL : prTree wolstenholmeModulus 9 1693103 16599 = 4980382793713720526727649 := by decide +kernel

private theorem ordinaryRRLLRRR : prTree wolstenholmeModulus 9 1709702 16599 = 673760487725098727640119 := by decide +kernel

private theorem ordinaryRRLLRR : prTree wolstenholmeModulus 10 1693103 33198 = 11740905136914603261729011 :=
  @merge wolstenholmeModulus 9 1693103 33198 4980382793713720526727649 673760487725098727640119 ordinaryRRLLRRL ordinaryRRLLRRR

private theorem ordinaryRRLLR : prTree wolstenholmeModulus 11 1659905 66396 = 19074328222321571778940114 :=
  @merge wolstenholmeModulus 10 1659905 66396 15418669861724792942944334 11740905136914603261729011 ordinaryRRLLRL ordinaryRRLLRR

private theorem ordinaryRRLL : prTree wolstenholmeModulus 12 1593509 132792 = 7488504324220387559035010 :=
  @merge wolstenholmeModulus 11 1593509 132792 15241891414011246380965582 19074328222321571778940114 ordinaryRRLLL ordinaryRRLLR

private theorem ordinaryRRLRLLL : prTree wolstenholmeModulus 9 1726301 16599 = 17196988576856658027655766 := by decide +kernel

private theorem ordinaryRRLRLLR : prTree wolstenholmeModulus 9 1742900 16599 = 11792949519985673272241697 := by decide +kernel

private theorem ordinaryRRLRLL : prTree wolstenholmeModulus 10 1726301 33198 = 18168375802449795737353080 :=
  @merge wolstenholmeModulus 9 1726301 33198 17196988576856658027655766 11792949519985673272241697 ordinaryRRLRLLL ordinaryRRLRLLR

private theorem ordinaryRRLRLRL : prTree wolstenholmeModulus 9 1759499 16599 = 1637936585693232035794579 := by decide +kernel

private theorem ordinaryRRLRLRR : prTree wolstenholmeModulus 9 1776098 16599 = 7120265720635480231313819 := by decide +kernel

private theorem ordinaryRRLRLR : prTree wolstenholmeModulus 10 1759499 33198 = 12426285510561696568900011 :=
  @merge wolstenholmeModulus 9 1759499 33198 1637936585693232035794579 7120265720635480231313819 ordinaryRRLRLRL ordinaryRRLRLRR

private theorem ordinaryRRLRL : prTree wolstenholmeModulus 11 1726301 66396 = 3658232577035529745592378 :=
  @merge wolstenholmeModulus 10 1726301 66396 18168375802449795737353080 12426285510561696568900011 ordinaryRRLRLL ordinaryRRLRLR

private theorem ordinaryRRLRRLL : prTree wolstenholmeModulus 9 1792697 16599 = 6299653838546084883560498 := by decide +kernel

private theorem ordinaryRRLRRLR : prTree wolstenholmeModulus 9 1809296 16599 = 17122326800263324795571207 := by decide +kernel

private theorem ordinaryRRLRRL : prTree wolstenholmeModulus 10 1792697 33198 = 13932605508257362677665788 :=
  @merge wolstenholmeModulus 9 1792697 33198 6299653838546084883560498 17122326800263324795571207 ordinaryRRLRRLL ordinaryRRLRRLR

private theorem ordinaryRRLRRRL : prTree wolstenholmeModulus 9 1825895 16599 = 13898571143278561213798721 := by decide +kernel

private theorem ordinaryRRLRRRR : prTree wolstenholmeModulus 9 1842494 16600 = 5145376643564787609452244 := by decide +kernel

private theorem ordinaryRRLRRR : prTree wolstenholmeModulus 10 1825895 33199 = 15052161929422291696176098 :=
  @merge wolstenholmeModulus 9 1825895 33199 13898571143278561213798721 5145376643564787609452244 ordinaryRRLRRRL ordinaryRRLRRRR

private theorem ordinaryRRLRR : prTree wolstenholmeModulus 11 1792697 66397 = 19951449740763138157564257 :=
  @merge wolstenholmeModulus 10 1792697 66397 13932605508257362677665788 15052161929422291696176098 ordinaryRRLRRL ordinaryRRLRRR

private theorem ordinaryRRLR : prTree wolstenholmeModulus 12 1726301 132793 = 1705467844361094855329256 :=
  @merge wolstenholmeModulus 11 1726301 132793 3658232577035529745592378 19951449740763138157564257 ordinaryRRLRL ordinaryRRLRR

private theorem ordinaryRRL : prTree wolstenholmeModulus 13 1593509 265585 = 11802127374496045838365348 :=
  @merge wolstenholmeModulus 12 1593509 265585 7488504324220387559035010 1705467844361094855329256 ordinaryRRLL ordinaryRRLR

private theorem ordinaryRRRLLLL : prTree wolstenholmeModulus 9 1859094 16599 = 2938160651664298529305466 := by decide +kernel

private theorem ordinaryRRRLLLR : prTree wolstenholmeModulus 9 1875693 16599 = 18841972562085497217627275 := by decide +kernel

private theorem ordinaryRRRLLL : prTree wolstenholmeModulus 10 1859094 33198 = 5708780643966911949091635 :=
  @merge wolstenholmeModulus 9 1859094 33198 2938160651664298529305466 18841972562085497217627275 ordinaryRRRLLLL ordinaryRRRLLLR

private theorem ordinaryRRRLLRL : prTree wolstenholmeModulus 9 1892292 16599 = 12778878141472976716310692 := by decide +kernel

private theorem ordinaryRRRLLRR : prTree wolstenholmeModulus 9 1908891 16599 = 7383739825868625036189123 := by decide +kernel

private theorem ordinaryRRRLLR : prTree wolstenholmeModulus 10 1892292 33198 = 16881500213016292176606884 :=
  @merge wolstenholmeModulus 9 1892292 33198 12778878141472976716310692 7383739825868625036189123 ordinaryRRRLLRL ordinaryRRRLLRR

private theorem ordinaryRRRLL : prTree wolstenholmeModulus 11 1859094 66396 = 8698654916235726881435712 :=
  @merge wolstenholmeModulus 10 1859094 66396 5708780643966911949091635 16881500213016292176606884 ordinaryRRRLLL ordinaryRRRLLR

private theorem ordinaryRRRLRLL : prTree wolstenholmeModulus 9 1925490 16599 = 11098151385428805320766686 := by decide +kernel

private theorem ordinaryRRRLRLR : prTree wolstenholmeModulus 9 1942089 16599 = 18146319142137185370952626 := by decide +kernel

private theorem ordinaryRRRLRL : prTree wolstenholmeModulus 10 1925490 33198 = 5146833450019934979984045 :=
  @merge wolstenholmeModulus 9 1925490 33198 11098151385428805320766686 18146319142137185370952626 ordinaryRRRLRLL ordinaryRRRLRLR

private theorem ordinaryRRRLRRL : prTree wolstenholmeModulus 9 1958688 16599 = 14012634644203998308196736 := by decide +kernel

private theorem ordinaryRRRLRRR : prTree wolstenholmeModulus 9 1975287 16599 = 13045236168324826836487854 := by decide +kernel

private theorem ordinaryRRRLRR : prTree wolstenholmeModulus 10 1958688 33198 = 2212537955918904520185100 :=
  @merge wolstenholmeModulus 9 1958688 33198 14012634644203998308196736 13045236168324826836487854 ordinaryRRRLRRL ordinaryRRRLRRR

private theorem ordinaryRRRLR : prTree wolstenholmeModulus 11 1925490 66396 = 8084432163702507570460720 :=
  @merge wolstenholmeModulus 10 1925490 66396 5146833450019934979984045 2212537955918904520185100 ordinaryRRRLRL ordinaryRRRLRR

private theorem ordinaryRRRL : prTree wolstenholmeModulus 12 1859094 132792 = 5446052676612741618413531 :=
  @merge wolstenholmeModulus 11 1859094 132792 8698654916235726881435712 8084432163702507570460720 ordinaryRRRLL ordinaryRRRLR

private theorem ordinaryRRRRLLL : prTree wolstenholmeModulus 9 1991886 16599 = 6691147267110750407377853 := by decide +kernel

private theorem ordinaryRRRRLLR : prTree wolstenholmeModulus 9 2008485 16599 = 13028427224198517873009718 := by decide +kernel

private theorem ordinaryRRRRLL : prTree wolstenholmeModulus 10 1991886 33198 = 11554420262538558697851211 :=
  @merge wolstenholmeModulus 9 1991886 33198 6691147267110750407377853 13028427224198517873009718 ordinaryRRRRLLL ordinaryRRRRLLR

private theorem ordinaryRRRRLRL : prTree wolstenholmeModulus 9 2025084 16599 = 13228765532455745827857545 := by decide +kernel

private theorem ordinaryRRRRLRR : prTree wolstenholmeModulus 9 2041683 16599 = 12829427887254077006229371 := by decide +kernel

private theorem ordinaryRRRRLR : prTree wolstenholmeModulus 10 2025084 33198 = 5643487138359139783588993 :=
  @merge wolstenholmeModulus 9 2025084 33198 13228765532455745827857545 12829427887254077006229371 ordinaryRRRRLRL ordinaryRRRRLRR

private theorem ordinaryRRRRL : prTree wolstenholmeModulus 11 1991886 66396 = 8453929159073496813052759 :=
  @merge wolstenholmeModulus 10 1991886 66396 11554420262538558697851211 5643487138359139783588993 ordinaryRRRRLL ordinaryRRRRLR

private theorem ordinaryRRRRRLL : prTree wolstenholmeModulus 9 2058282 16599 = 7644914672860303907626407 := by decide +kernel

private theorem ordinaryRRRRRLR : prTree wolstenholmeModulus 9 2074881 16599 = 13417066430933373298614137 := by decide +kernel

private theorem ordinaryRRRRRL : prTree wolstenholmeModulus 10 2058282 33198 = 1523053041776025589486975 :=
  @merge wolstenholmeModulus 9 2058282 33198 7644914672860303907626407 13417066430933373298614137 ordinaryRRRRRLL ordinaryRRRRRLR

private theorem ordinaryRRRRRRL : prTree wolstenholmeModulus 9 2091480 16599 = 12940189914339741729279741 := by decide +kernel

private theorem ordinaryRRRRRRR : prTree wolstenholmeModulus 9 2108079 16600 = 3860734845454450198235396 := by decide +kernel

private theorem ordinaryRRRRRR : prTree wolstenholmeModulus 10 2091480 33199 = 10854181125025812452777116 :=
  @merge wolstenholmeModulus 9 2091480 33199 12940189914339741729279741 3860734845454450198235396 ordinaryRRRRRRL ordinaryRRRRRRR

private theorem ordinaryRRRRR : prTree wolstenholmeModulus 11 2058282 66397 = 3070777210683565741049926 :=
  @merge wolstenholmeModulus 10 2058282 66397 1523053041776025589486975 10854181125025812452777116 ordinaryRRRRRL ordinaryRRRRRR

private theorem ordinaryRRRR : prTree wolstenholmeModulus 12 1991886 132793 = 18377914396697530193439061 :=
  @merge wolstenholmeModulus 11 1991886 132793 8453929159073496813052759 3070777210683565741049926 ordinaryRRRRL ordinaryRRRRR

private theorem ordinaryRRR : prTree wolstenholmeModulus 13 1859094 265585 = 17228756282243981690048158 :=
  @merge wolstenholmeModulus 12 1859094 265585 5446052676612741618413531 18377914396697530193439061 ordinaryRRRL ordinaryRRRR

private theorem ordinaryRR : prTree wolstenholmeModulus 14 1593509 531170 = 1786070284201017620161317 :=
  @merge wolstenholmeModulus 13 1593509 531170 11802127374496045838365348 17228756282243981690048158 ordinaryRRL ordinaryRRR

private theorem ordinaryR : prTree wolstenholmeModulus 15 1062340 1062339 = 14919697397194358431226300 :=
  @merge wolstenholmeModulus 14 1062340 1062339 4565791293116739889867623 1786070284201017620161317 ordinaryRL ordinaryRR

private theorem ordinary : prTree wolstenholmeModulus 16 1 2124678 = 2124649033085037707030930 :=
  @merge wolstenholmeModulus 15 1 2124678 11108340294973692355008631 14919697397194358431226300 ordinaryL ordinaryR

end Products

private theorem second_wolstenholme : 2124679^4 ∣ (Nat.choose (2*2124679) 2124679 - 2) :=
  congruence_of_trees 2124678 2124679 16 2124649033085037707030930 prime2124679 rfl shifted ordinary

theorem target_bound : WolstenholmeKnownPrimesVerifiedCountBound 2 := by
  refine ⟨{16843,2124679}, by norm_num,?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨prime16843,by decide,first_wolstenholme⟩
  · exact ⟨prime2124679,by decide,second_wolstenholme⟩

#print axioms target_bound

end SharpBounds
