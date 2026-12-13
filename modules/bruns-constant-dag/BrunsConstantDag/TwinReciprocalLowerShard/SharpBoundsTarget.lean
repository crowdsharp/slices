import BrunsConstantDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

open BrunsConstantDag.Specs

namespace BrunsConstantDag.TwinReciprocalLowerShard

private def cutoff : ℕ := 34368
private def scale : ℕ := 100000000

-- A list of lower twin-prime endpoints. The verifier checks every entry.
private def twinTable : List ℕ :=
  [3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149,
   179, 191, 197, 227, 239, 269, 281, 311, 347, 419, 431, 461,
   521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881, 1019,
   1031, 1049, 1061, 1091, 1151, 1229, 1277, 1289, 1301, 1319, 1427, 1451,
   1481, 1487, 1607, 1619, 1667, 1697, 1721, 1787, 1871, 1877, 1931, 1949,
   1997, 2027, 2081, 2087, 2111, 2129, 2141, 2237, 2267, 2309, 2339, 2381,
   2549, 2591, 2657, 2687, 2711, 2729, 2789, 2801, 2969, 2999, 3119, 3167,
   3251, 3257, 3299, 3329, 3359, 3371, 3389, 3461, 3467, 3527, 3539, 3557,
   3581, 3671, 3767, 3821, 3851, 3917, 3929, 4001, 4019, 4049, 4091, 4127,
   4157, 4217, 4229, 4241, 4259, 4271, 4337, 4421, 4481, 4517, 4547, 4637,
   4649, 4721, 4787, 4799, 4931, 4967, 5009, 5021, 5099, 5231, 5279, 5417,
   5441, 5477, 5501, 5519, 5639, 5651, 5657, 5741, 5849, 5867, 5879, 6089,
   6131, 6197, 6269, 6299, 6359, 6449, 6551, 6569, 6659, 6689, 6701, 6761,
   6779, 6791, 6827, 6869, 6947, 6959, 7127, 7211, 7307, 7331, 7349, 7457,
   7487, 7547, 7559, 7589, 7757, 7877, 7949, 8009, 8087, 8219, 8231, 8291,
   8387, 8429, 8537, 8597, 8627, 8819, 8837, 8861, 8969, 8999, 9011, 9041,
   9239, 9281, 9341, 9419, 9431, 9437, 9461, 9629, 9677, 9719, 9767, 9857,
   9929, 10007, 10037, 10067, 10091, 10139, 10271, 10301, 10331, 10427, 10457, 10499,
   10529, 10709, 10859, 10889, 10937, 11057, 11069, 11117, 11159, 11171, 11351, 11489,
   11549, 11699, 11717, 11777, 11831, 11939, 11969, 12041, 12071, 12107, 12161, 12239,
   12251, 12377, 12539, 12611, 12821, 12917, 13001, 13007, 13217, 13337, 13397, 13679,
   13691, 13709, 13721, 13757, 13829, 13877, 13901, 13931, 13997, 14009, 14081, 14249,
   14321, 14387, 14447, 14549, 14561, 14591, 14627, 14867, 15137, 15269, 15287, 15329,
   15359, 15581, 15641, 15647, 15731, 15737, 15887, 15971, 16061, 16067, 16139, 16187,
   16229, 16361, 16451, 16631, 16649, 16691, 16829, 16901, 16979, 17027, 17189, 17207,
   17291, 17387, 17417, 17489, 17579, 17597, 17657, 17681, 17747, 17789, 17837, 17909,
   17921, 17957, 17987, 18041, 18047, 18059, 18119, 18131, 18251, 18287, 18311, 18521,
   18539, 18911, 18917, 19079, 19139, 19181, 19211, 19379, 19421, 19427, 19469, 19541,
   19697, 19751, 19841, 19889, 19961, 19991, 20021, 20147, 20231, 20357, 20441, 20477,
   20507, 20549, 20639, 20717, 20747, 20771, 20807, 20897, 20981, 21011, 21017, 21059,
   21191, 21317, 21377, 21491, 21521, 21557, 21587, 21599, 21611, 21647, 21737, 21839,
   22037, 22091, 22109, 22157, 22271, 22277, 22367, 22481, 22541, 22571, 22619, 22637,
   22697, 22739, 22859, 22961, 23027, 23039, 23057, 23201, 23291, 23369, 23537, 23561,
   23627, 23669, 23687, 23741, 23831, 23909, 24107, 24179, 24371, 24419, 24917, 24977,
   25031, 25169, 25301, 25307, 25409, 25469, 25577, 25601, 25799, 25847, 25931, 25997,
   26111, 26249, 26261, 26681, 26699, 26711, 26729, 26861, 26879, 26891, 26951, 27059,
   27107, 27239, 27281, 27407, 27479, 27527, 27539, 27581, 27689, 27737, 27749, 27791,
   27917, 27941, 28097, 28109, 28181, 28277, 28307, 28349, 28409, 28547, 28571, 28619,
   28661, 28751, 29021, 29129, 29207, 29387, 29399, 29567, 29669, 29759, 29879, 30011,
   30089, 30137, 30269, 30389, 30467, 30491, 30557, 30839, 30851, 30869, 31079, 31121,
   31151, 31181, 31247, 31319, 31391, 31511, 31541, 31721, 31727, 31769, 31847, 32027,
   32057, 32117, 32141, 32189, 32297, 32321, 32369, 32411, 32441, 32531, 32561, 32609,
   32717, 32801, 32831, 32909, 32939, 32969, 33071, 33149, 33179, 33287, 33329, 33347,
   33587, 33599, 33617, 33749, 33767, 33809, 33827, 34031, 34127, 34157, 34211, 34259,
   34301, 34367]

private def trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (n < (k + 2) * (k + 2) ∨ n % (k + 2) ≠ 0) && trial n k

private theorem trial_sound (n : ℕ) (k : ℕ) (h : trial n k = true) (d : ℕ)
    (hd : 2 ≤ d) (hd' : d ≤ k + 1) (hsq : d * d ≤ n) : ¬ d ∣ n := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : d = k + 2
    · subst d
      intro hdiv
      exact h.1.elim (fun hu => (not_lt_of_ge hsq) hu)
        (fun hn => hn (Nat.mod_eq_zero_of_dvd hdiv))
    · exact ih h.2 (by omega)

private theorem prime_of_trial (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ cutoff + 2)
    (h : trial n 184 = true) : Nat.Prime n := by
  have hsqrt : n.sqrt < 186 := Nat.sqrt_lt.mpr (by unfold cutoff at hn'; omega)
  exact Nat.prime_def_le_sqrt.mpr ⟨hn, fun d hd hds =>
    trial_sound n 184 h d hd (by omega) ((Nat.le_sqrt).mp hds)⟩

private def validate : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, p :: rest =>
      decide (prev < p ∧ 2 ≤ p ∧ p < cutoff) &&
      (trial p 184 && (trial (p + 2) 184 && validate p rest))

private theorem validate_sound (ps : List ℕ) (prev : ℕ) (h : validate prev ps = true) :
    ps.Nodup ∧ ∀ p ∈ ps, prev < p ∧ p < cutoff ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  induction ps generalizing prev with
  | nil => simp
  | cons p rest ih =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpprev, hp2, hpmax⟩, hp, hp', hrest⟩ := h
    obtain ⟨hnd, hdata⟩ := ih p hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => (lt_irrefl p) (hdata p hmem).1, hnd⟩, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hpprev, hpmax, prime_of_trial q hp2 (by omega) hp,
        prime_of_trial (q + 2) (by omega) (by omega) hp'⟩
    · obtain ⟨hqp, hqmax, hq1, hq2⟩ := hdata q hq
      exact ⟨hpprev.trans hqp, hqmax, hq1, hq2⟩

private def scaledSum : List ℕ → ℕ
  | [] => 0
  | p :: rest => (scale / p + scale / (p + 2)) + scaledSum rest

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem table_valid : validate 1 twinTable = true := rfl

set_option maxRecDepth 10000 in
private theorem table_value : scaledSum twinTable = 165011119 := rfl

private theorem scaled_reciprocal_le (p : ℕ) (hp : 0 < p) :
    ((scale / p : ℕ) : ℝ) / (scale : ℝ) ≤ 1 / (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hs : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  apply (div_le_iff₀ hs).mpr
  rw [div_mul_eq_mul_div, one_mul]
  apply (le_div_iff₀ hpR).mpr
  exact_mod_cast Nat.div_mul_le_self scale p

private theorem scaledSum_le (ps : List ℕ) (hnd : ps.Nodup)
    (hprime : ∀ p ∈ ps, Nat.Prime p ∧ Nat.Prime (p + 2)) :
    ((scaledSum ps : ℕ) : ℝ) / (scale : ℝ) ≤ ∑ p ∈ ps.toFinset, twinWeight p := by
  classical
  induction ps with
  | nil => simp [scaledSum]
  | cons p rest ih =>
    have hpnot : p ∉ rest.toFinset := by simpa using (List.nodup_cons.mp hnd).1
    rw [List.toFinset_cons, Finset.sum_insert hpnot]
    have hp := hprime p (by simp)
    have htail := ih (List.nodup_cons.mp hnd).2 (fun q hq => hprime q (by simp [hq]))
    have h1 := scaled_reciprocal_le p hp.1.pos
    have h2 := scaled_reciprocal_le (p + 2) hp.2.pos
    simp only [Nat.cast_add] at h2
    have hw : twinWeight p = 1 / (p : ℝ) + 1 / ((p + 2 : ℕ) : ℝ) := by
      unfold twinWeight
      rw [if_pos hp]
    simp only [scaledSum, Nat.cast_add, add_div, hw]
    exact add_le_add (add_le_add h1 h2) htail

theorem twin_reciprocal_lower_ok : TwinReciprocalLowerShardSpec := by
  classical
  have h := validate_sound twinTable 1 table_valid
  refine ⟨cutoff, ?_⟩
  calc
    _ ≤ ((scaledSum twinTable : ℕ) : ℝ) / (scale : ℝ) := by rw [table_value]; norm_num [scale]
    _ ≤ ∑ p ∈ twinTable.toFinset, twinWeight p :=
      scaledSum_le _ h.1 (fun p hp => (h.2 p hp).2.2)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_range.mpr (h.2 p (List.mem_toFinset.mp hp)).2.1
      · intro p _ _
        unfold twinWeight
        split <;> positivity

#print axioms twin_reciprocal_lower_ok

end BrunsConstantDag.TwinReciprocalLowerShard
