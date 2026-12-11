/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under br/b46-brun-twin-prime-reciprocal-prefix-le-5000-lower/ (exclude .lake/) -/

import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- @donor: finite-twin-prime-reciprocal-certificate | Checks twin-prime lists in any natural interval for exact finite reciprocal sums. -/
section CrowdSharpDonor
namespace TwinPrimePrefix

private def smallFactorial : ℕ := 263130836933693530167218012160000000
private theorem smallFactorial_value : (32 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 32 < n < 33².
private def primeTest (n : ℕ) : Bool :=
  if 32 < n ∧ n < 1089 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 32 < n ∧ n < 1089
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 33 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

private def checkedTwin (n : ℕ) : Bool := primeTest n && primeTest (n + 2)

private theorem checkedTwin_spec (n : ℕ) : checkedTwin n = true ↔ n.Prime ∧ (n + 2).Prime := by
  simp only [checkedTwin, Bool.and_eq_true, prime_correct]

private def matching (test : ℕ → Bool) (a k : ℕ) : List ℕ :=
  ((List.range' a k).reverse).filter test

private theorem matching_spec (test : ℕ → Bool) (a k n : ℕ) :
    n ∈ matching test a k ↔ a ≤ n ∧ n < a + k ∧ test n = true := by
  simp only [matching, List.mem_filter, List.mem_reverse, List.mem_range', one_mul]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ht⟩
    exact ⟨by omega, by omega, ht⟩
  · rintro ⟨ha, hk, ht⟩
    exact ⟨⟨n - a, by omega, by omega⟩, ht⟩

private theorem filter_matches {P : ℕ → Prop} [DecidablePred P] (test : ℕ → Bool)
    (a b k : ℕ) (he : a+k=b+1)
    (hs : ∀ n ∈ Finset.Icc a b, test n = true ↔ P n) :
    ((Finset.Icc a b).filter P) = (matching test a k).toFinset := by
  ext n
  rw [Finset.mem_filter,List.mem_toFinset,matching_spec]
  constructor
  · rintro ⟨hn,hP⟩
    have h := Finset.mem_Icc.mp hn
    exact ⟨h.1,by omega,(hs n hn).2 hP⟩
  · rintro ⟨hl,hu,hT⟩
    have hn : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hl,by omega⟩
    exact ⟨hn,(hs n hn).1 hT⟩

theorem filter_eq_list (first last length : ℕ) (h : first + length = last + 1) :
    ((Finset.Icc first last).filter (fun p => p.Prime ∧ (p + 2).Prime)) =
      (matching checkedTwin first length).toFinset :=
  filter_matches checkedTwin first last length h (fun p _ => checkedTwin_spec p)

example :
    ((Finset.Icc 3 7).filter (fun p => p.Prime ∧ (p + 2).Prime)) =
      ([5, 3] : List ℕ).toFinset := by
  rw [filter_eq_list 3 7 5 (by decide)]
  have h : matching checkedTwin 3 5 = [5, 3] := by decide +kernel
  rw [h]

end TwinPrimePrefix
end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Monotone Rational Lower Prefix of Brun's Constant ∑_{p≤5000, p & p+2 Prime} (1/p + 1/(p + 2)) ≥ C (`sum_{2 <= p <= 5000 : p prime and p+2 prime} (1/p + 1/(p+2)) >= C  (3/2 -> sharp 1.5947356...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 2 5000).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).sum (fun p => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)))

set_option maxRecDepth 44000 in
set_option maxHeartbeats 2000000 in
theorem target_bound : target_pred (31867901336547222662133040384444576952929240740169622622296053057981345870525318336826257081540708225693329917343733657320690884004432705450656703363127557340559241379585746071729568007852745674664156567337312406372978715634049404528508021459798502866014804703917777193853209447130260141756218463171483579606609828087974585412140450192632030539460864810062725995615565710272416953275349944611186869968524749435301993047802556704148672075065934951108010635766165006754400327977853226488354158089050994905878655003488046557875378263646901333259733129242109791875060626396187203013311249541834524093481448320955114273620220194249304651440279024735099589943352395039687607598691228523738884541053671448992247177848167131105265700055331512062066406162798601583322304550019953515811678244/19983188007113948229675065206374331459950467195503685397150742371089009085016844922231803057361315185326782005783521278770828682435199095733155263543429396502474644885961291647687163579946602845041238888804225229548225684416770601696615116948074850656337531321839610795121328596391882624699605392251569703251549586730010189871570841970985063007586903204618788843024988584689286633538981281974003003048854322927105461259680036123203305946837864197826956436104840822536106610255756628389927454550529123654032934276885887869127841981878946142639569474927539495434527133826694742067613435274695381097948259763767715572963110019644539760313723236082524597459031169940931992562434264823870124414688422432907772262425309584005213780007391513667274018978631871855185908451334889264763750985) := by
  unfold target_pred
  rw [TwinPrimePrefix.filter_eq_list 2 5000 4999 (by decide)]
  have listed : TwinPrimePrefix.matching TwinPrimePrefix.checkedTwin 2 4999 =
      [4967, 4931, 4799, 4787, 4721, 4649, 4637, 4547, 4517, 4481, 4421, 4337, 4271, 4259, 4241, 4229, 4217, 4157, 4127, 4091, 4049, 4019, 4001, 3929, 3917, 3851, 3821, 3767, 3671, 3581, 3557, 3539, 3527, 3467, 3461, 3389, 3371, 3359, 3329, 3299, 3257, 3251, 3167, 3119, 2999, 2969, 2801, 2789, 2729, 2711, 2687, 2657, 2591, 2549, 2381, 2339, 2309, 2267, 2237, 2141, 2129, 2111, 2087, 2081, 2027, 1997, 1949, 1931, 1877, 1871, 1787, 1721, 1697, 1667, 1619, 1607, 1487, 1481, 1451, 1427, 1319, 1301, 1289, 1277, 1229, 1151, 1091, 1061, 1049, 1031, 1019, 881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := by decide +kernel
  have unique : ([4967, 4931, 4799, 4787, 4721, 4649, 4637, 4547, 4517, 4481, 4421, 4337, 4271, 4259, 4241, 4229, 4217, 4157, 4127, 4091, 4049, 4019, 4001, 3929, 3917, 3851, 3821, 3767, 3671, 3581, 3557, 3539, 3527, 3467, 3461, 3389, 3371, 3359, 3329, 3299, 3257, 3251, 3167, 3119, 2999, 2969, 2801, 2789, 2729, 2711, 2687, 2657, 2591, 2549, 2381, 2339, 2309, 2267, 2237, 2141, 2129, 2111, 2087, 2081, 2027, 1997, 1949, 1931, 1877, 1871, 1787, 1721, 1697, 1667, 1619, 1607, 1487, 1481, 1451, 1427, 1319, 1301, 1289, 1277, 1229, 1151, 1091, 1061, 1049, 1031, 1019, 881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] : List ℕ).Nodup := by decide
  rw [listed, List.sum_toFinset _ unique]
  norm_num [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
