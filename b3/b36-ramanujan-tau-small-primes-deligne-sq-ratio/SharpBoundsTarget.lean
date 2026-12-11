/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b36-ramanujan-tau-small-primes-deligne-sq-ratio/ (exclude .lake/) -/

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Deligne Normalized Ramanujan Tau Squared Ratio max_{p∈{2,3,5,7}} τ(p)² / (4 p¹¹) ≤ C (`max_{p in {2, 3, 5, 7}} tau(p)^2 / (4 * p^11) <= C  (233289 / 1953125 = 0.119444... at p = 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, p ∈ ({2, 3, 5, 7} : Finset ℕ) → (((Polynomial.X * ((Finset.Icc 1 7).prod (fun m => (1 - Polynomial.X ^ m : Polynomial ℤ) ^ 24))).coeff p : ℝ) ^ 2) ≤ C * (4 * (p : ℝ) ^ 11)

private def trunc (k : ℕ) (f : ℕ → ℤ) : List ℤ :=
  List.ofFn (fun i : Fin (k+1) => f i.val)

private theorem trunc_get (k i : ℕ) (f : ℕ → ℤ) (hi : i≤k) :
    (trunc k f).getD i 0 = f i := by
  have hlen : i < (trunc k f).length := by simp [trunc]; omega
  change ((trunc k f)[i]?).getD 0 = f i
  rw [List.getElem?_eq_getElem hlen]
  simp only [Option.getD_some,trunc,List.getElem_ofFn]

private def step (k m : ℕ) (L : List ℤ) := trunc k (fun i =>
  L.getD i 0 - if m≤i then L.getD (i-m) 0 else 0)

private theorem step_correct (k m : ℕ) (P : Polynomial ℤ) (L : List ℤ)
    (hL : ∀ i≤k, L.getD i 0 = P.coeff i) (i : ℕ) (hi : i≤k) :
    (step k m L).getD i 0 = (P*(1-Polynomial.X^m)).coeff i := by
  rw [step,trunc_get _ _ _ hi,mul_sub,mul_one,Polynomial.coeff_sub,Polynomial.coeff_mul_X_pow',hL i hi]
  by_cases hm : m≤i
  · simp only [ite_eq_left hm, hL (i-m) (by omega)]
  · simp only [ite_eq_right hm]

private def steps (k m : ℕ) (L : List ℤ) : ℕ → List ℤ
  | 0 => L
  | r+1 => step k m (steps k m L r)

private theorem steps_correct (k m : ℕ) (P : Polynomial ℤ) (L : List ℤ)
    (hL : ∀ i≤k, L.getD i 0 = P.coeff i) (r i : ℕ) (hi : i≤k) :
    (steps k m L r).getD i 0 = (P*(1-Polynomial.X^m)^r).coeff i := by
  induction r generalizing i with
  | zero => simpa only [steps,pow_zero,mul_one] using hL i hi
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    exact step_correct _ _ _ _ ih i hi

private def row (k : ℕ) : ℕ → List ℤ
  | 0 => trunc k (fun i => if i=0 then 1 else 0)
  | n+1 => steps k (n+1) (row k n) 24

private theorem row_correct (k n i : ℕ) (hi : i≤k) :
    (row k n).getD i 0 =
      (∏ m ∈ Finset.Icc 1 n,(1-Polynomial.X^m : Polynomial ℤ)^24).coeff i := by
  induction n generalizing i with
  | zero =>
    rw [row,trunc_get _ _ _ hi]
    simp [Polynomial.coeff_one]
  | succ n ih =>
    have hs : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext m
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [hs,Finset.prod_insert (by simp),mul_comm]
    exact steps_correct k _ _ _ ih 24 i hi

section Coefficients
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
private theorem row1 : row 12 1 = [1,-24,276,-2024,10626,-42504,134596,-346104,735471,-1307504,1961256,-2496144,2704156] := by
  decide +kernel

private theorem row2 : row 12 2 = [1,-24,252,-1448,4278,-552,-46276,163944,-110055,-890560,2841696,-1099584,-12482928] := by
  rw [row,row1]
  decide +kernel

private theorem row3 : row 12 3 = [1,-24,252,-1472,4854,-6600,-11248,54648,-27255,-181608,136344,879336,-940286] := by
  rw [row,row2]
  decide +kernel

private theorem row4 : row 12 4 = [1,-24,252,-1472,4830,-6024,-17296,89976,-143475,-29832,475848,-838488,1051514] := by
  rw [row,row3]
  decide +kernel

private theorem row5 : row 12 5 = [1,-24,252,-1472,4830,-6048,-16720,83928,-108147,-145752,620700,-430008,-1038358] := by
  rw [row,row4]
  decide +kernel

private theorem row6 : row 12 6 = [1,-24,252,-1472,4830,-6048,-16744,84504,-114195,-110424,504780,-284856,-636802] := by
  rw [row,row5]
  decide +kernel

private theorem row7 : row 12 7 = [1,-24,252,-1472,4830,-6048,-16744,84480,-113619,-116472,540108,-400776,-491650] := by
  rw [row,row6]
  decide +kernel
end Coefficients

private theorem coeff2 :
    (Polynomial.X * (∏ m ∈ Finset.Icc 1 7,(1-Polynomial.X^m : Polynomial ℤ)^24)).coeff 2 = -24 := by
  change (Polynomial.X * (∏ m ∈ Finset.Icc 1 7,(1-Polynomial.X^m : Polynomial ℤ)^24)).coeff (1+1) = -24
  rw [Polynomial.coeff_X_mul,← row_correct 12 7 1 (by decide),row7]
  decide +kernel

private theorem coeff3 :
    (Polynomial.X * (∏ m ∈ Finset.Icc 1 7,(1-Polynomial.X^m : Polynomial ℤ)^24)).coeff 3 = 252 := by
  change (Polynomial.X * (∏ m ∈ Finset.Icc 1 7,(1-Polynomial.X^m : Polynomial ℤ)^24)).coeff (2+1) = 252
  rw [Polynomial.coeff_X_mul,← row_correct 12 7 2 (by decide),row7]
  decide +kernel

private theorem coeff5 :
    (Polynomial.X * (∏ m ∈ Finset.Icc 1 7,(1-Polynomial.X^m : Polynomial ℤ)^24)).coeff 5 = 4830 := by
  change (Polynomial.X * (∏ m ∈ Finset.Icc 1 7,(1-Polynomial.X^m : Polynomial ℤ)^24)).coeff (4+1) = 4830
  rw [Polynomial.coeff_X_mul,← row_correct 12 7 4 (by decide),row7]
  decide +kernel

private theorem coeff7 :
    (Polynomial.X * (∏ m ∈ Finset.Icc 1 7,(1-Polynomial.X^m : Polynomial ℤ)^24)).coeff 7 = -16744 := by
  change (Polynomial.X * (∏ m ∈ Finset.Icc 1 7,(1-Polynomial.X^m : Polynomial ℤ)^24)).coeff (6+1) = -16744
  rw [Polynomial.coeff_X_mul,← row_correct 12 7 6 (by decide),row7]
  decide +kernel

theorem target_bound : target_pred (233289/1953125) := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [coeff2]
    norm_num
  · rw [coeff3]
    norm_num
  · rw [coeff5]
    norm_num
  · rw [coeff7]
    norm_num

#print axioms target_bound

end SharpBounds
