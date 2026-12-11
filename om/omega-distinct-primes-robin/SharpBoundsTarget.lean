import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.OmegaDistinctPrimesRobinBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : OmegaDistinctPrimesRobinBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/om/omega-distinct-primes-robin/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `n ≥ 3`, the distinct prime-factor count `ω(n)`
    satisfies `ω(n) ≤ C * log n / log(log n)` (Robin 1983 exact global peak `1.38402` at `n = 26`). -/
def OmegaDistinctPrimesRobinBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (n.primeFactors.card : ℝ) ≤ C * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))

private theorem log_bracket_of_series (q l u : ℝ) (hq : 1 ≤ q)
    (hlo : l ≤ 2*∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1))
    (hhi : 2*((∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1)) +
      ((q-1)/(q+1))^33/(1-((q-1)/(q+1))^2)) ≤ u) :
    l ≤ Real.log q ∧ Real.log q ≤ u := by
  let z := (q-1)/(q+1)
  have hden : 0 < q+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (by linarith) hden.le
  have h1 : z < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have heq : (1+z)/(1-z) = q := by
    have hj : 1-z ≠ 0 := by linarith
    apply (div_eq_iff hj).2
    dsimp only [z]
    field_simp [hden.ne']
    ring
  have hl := Real.sum_range_le_log_div h0 h1 16
  have hu := Real.log_div_le_sum_range_add h0 h1 16
  rw [heq] at hl hu
  constructor <;> linarith only [hl, hu, hlo, hhi]

private theorem log_two_bounds : (0.693147180559945 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (0.693147180559946 : ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])


private noncomputable def robinC : ℝ := 1384012741/1000000000

private def robinPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}

private def robinLast (r : ℕ) : ℕ := (#[0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61][r]?).getD 0

private def robinPrefix (r : ℕ) : Finset ℕ := robinPrimes.filter (fun p => p ≤ robinLast r)

private theorem robinSmallPrime (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 61) : p ∈ robinPrimes :=
  (show ∀ p : Fin 62, Nat.Prime p.val → p.val ∈ robinPrimes by decide) ⟨p,by omega⟩ hp

private theorem robinPrefix_card (r : ℕ) (hr : r≤18) : (robinPrefix r).card = r :=
  (show ∀ r : Fin 19, (robinPrefix r.val).card = r.val by decide) ⟨r,by omega⟩

private theorem robinPrefix_compare (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (r : ℕ) (hr : r ≤ 18) (hc : S.card = r) :
    (∏ p ∈ robinPrefix r, p) ≤ ∏ p ∈ S, p := by
  let F := robinPrefix r
  let L := robinLast r
  have hL : L ≤ 61 :=
    (show ∀ r : Fin 19, robinLast r.val ≤ 61 by decide) ⟨r,by omega⟩
  have hcard : F.card = S.card := (robinPrefix_card r hr).trans hc.symm
  have hsd := Finset.card_sdiff_add_card_inter F S
  have hds := Finset.card_sdiff_add_card_inter S F
  rw [Finset.inter_comm S F] at hds
  have he : (F \ S).card = (S \ F).card := by omega
  have hleft : (∏ p ∈ F \ S, p) ≤ L^(F \ S).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
  have hright : L^(S \ F).card ≤ ∏ p ∈ S \ F, p := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' (fun p hp => ?_)
    obtain ⟨hpS,hpF⟩ := Finset.mem_sdiff.mp hp
    by_contra h
    have hpL : p ≤ L := by omega
    exact hpF (Finset.mem_filter.mpr ⟨robinSmallPrime p (hS p hpS) (hpL.trans hL),hpL⟩)
  rw [he] at hleft
  change (∏ p ∈ F, p) ≤ ∏ p ∈ S, p
  rw [← Finset.prod_inter_mul_prod_sdiff F S, ← Finset.prod_inter_mul_prod_sdiff S F,
    Finset.inter_comm S F]
  exact Nat.mul_le_mul_left _ (hleft.trans hright)

private def robinSlot (p : ℕ) : ℕ :=
  if p=2 then 0 else if p=3 then 1 else (p+2)/3

private theorem robinPrime_cases (p : ℕ) (hp : Nat.Prime p) :
    p=2 ∨ p=3 ∨ (5 ≤ p ∧ (p%6=1 ∨ p%6=5)) := by
  rcases eq_or_ne p 2 with h | h
  · exact Or.inl h
  rcases eq_or_ne p 3 with h' | h'
  · exact Or.inr (Or.inl h')
  have hp2 := (hp.mod_two_eq_one_iff_ne_two).mpr h
  have hp3 : p % 3 ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr he) with h₀ | h₀
    · omega
    · exact h' h₀.symm
  have := hp.two_le
  omega

private theorem robinSlot_injective {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (he : robinSlot p = robinSlot q) : p=q := by
  have hp' := robinPrime_cases p hp
  have hq' := robinPrime_cases q hq
  unfold robinSlot at he
  repeat' (split at he)
  all_goals omega

private theorem robinPrime_card (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (p : ℕ) (hle : ∀ q ∈ S, q≤p) : 3*S.card ≤ p+5 := by
  have hsub : S.image robinSlot ⊆ Finset.range ((p+2)/3+1) := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    have hqp := hle q hq
    rw [Finset.mem_range,robinSlot]
    repeat' split
    all_goals omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun a ha b hb e => robinSlot_injective (hS a ha) (hS b hb) e),
    Finset.card_range] at hcard
  omega

private theorem robinPrefix_pow (r : ℕ) (h₀ : 13≤r) (h₁ : r≤18) :
    r^r ≤ ∏ p ∈ robinPrefix r, p := by
  interval_cases r <;> decide

private theorem robinPower_step (r p : ℕ) (hr : 18≤r) (hp : 3*(r+1)≤p+5) :
    (r+1)^(r+1) ≤ p*r^r := by
  have hrp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hR : (18:ℝ) ≤ r := by exact_mod_cast hr
  have hP : 3*((r:ℝ)+1) ≤ (p:ℝ)+5 := by exact_mod_cast hp
  let z := ((r:ℝ)+1)/r
  have hz : 0 < z := by unfold z; positivity
  have hlog := Real.log_le_sub_one_of_pos hz
  have hmul := mul_le_mul_of_nonneg_left hlog hrp.le
  have he : (r:ℝ)*(z-1)=1 := by
    unfold z
    field_simp <;> ring
  rw [he] at hmul
  have hpow := Real.exp_le_exp.mpr hmul
  rw [Real.exp_nat_mul,Real.exp_log hz] at hpow
  unfold z at hpow
  rw [div_pow] at hpow
  have hpow' := (div_le_iff₀ (pow_pos hrp _)).mp hpow
  have hcoeff : Real.exp 1 * ((r:ℝ)+1) ≤ (p:ℝ) := calc
    _ ≤ 2.7182818286*((r:ℝ)+1) :=
      mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (by positivity)
    _ ≤ _ := by linarith only [hR,hP]
  exact_mod_cast (show ((r:ℝ)+1)^(r+1) ≤ (p:ℝ)*(r:ℝ)^r from calc
    _ = ((r:ℝ)+1)*((r:ℝ)+1)^r := pow_succ' _ _
    _ ≤ ((r:ℝ)+1)*(Real.exp 1*(r:ℝ)^r) := mul_le_mul_of_nonneg_left hpow' (by positivity)
    _ = (Real.exp 1*((r:ℝ)+1))*(r:ℝ)^r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity))

private theorem robinPrime_product (r : ℕ) (hr : 13≤r) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hc : S.card=r) : r^r ≤ ∏ p ∈ S, p := by
  by_cases hsmall : r≤18
  · exact (robinPrefix_pow r hr hsmall).trans (robinPrefix_compare S hS r hsmall hc)
  have hr' : 18 ≤ r := by omega
  clear hr hsmall
  induction r, hr' using Nat.le_induction generalizing S with
  | base =>
    exact (robinPrefix_pow 18 (by decide) (by decide)).trans (robinPrefix_compare S hS 18 (by decide) hc)
  | succ r hr ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let p := S.max' hne
    have hp : p ∈ S := Finset.max'_mem _ _
    have hle : ∀ q ∈ S, q≤p := fun q hq => Finset.le_max' S _ hq
    have hb := robinPrime_card S hS p hle
    rw [hc] at hb
    have hprod := ih (S.erase p) (fun q hq => hS q (Finset.mem_of_mem_erase hq))
      (by rw [Finset.card_erase_of_mem hp,hc]; omega)
    rw [← Finset.insert_erase hp,Finset.prod_insert (Finset.notMem_erase _ _)]
    exact (robinPower_step r p hr hb).trans (Nat.mul_le_mul_left _ hprod)

private theorem robin_log_ratio {t : ℝ} (ht : 0<t) : Real.log t ≤ t/Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht (Real.exp_pos 1))
  rw [Real.log_div ht.ne' (Real.exp_pos 1).ne',Real.log_exp] at h
  linarith

private theorem robin_tangent {k a t : ℝ} (hk : 0≤k) (ha : 0<a) (hat : a≤t)
    (hbase : k*Real.log a ≤ robinC*a) (hslope : k ≤ robinC*a) : k*Real.log t ≤ robinC*t := by
  have ht := ha.trans_le hat
  have h := Real.log_le_sub_one_of_pos (div_pos ht ha)
  rw [Real.log_div ht.ne' ha.ne'] at h
  have hnonneg : 0≤t/a-1 := sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by simpa only [one_mul] using hat))
  calc
    _ = k*Real.log a+k*(Real.log t-Real.log a) := by ring
    _ ≤ robinC*a+(robinC*a)*(t/a-1) :=
      add_le_add hbase ((mul_le_mul_of_nonneg_left h hk).trans (mul_le_mul_of_nonneg_right hslope hnonneg))
    _ = _ := by field_simp <;> ring

private theorem robin_exp_bound :
    (3:ℝ)/Real.exp 1 ≤ robinC ∧ 1+1/Real.exp 1 ≤ robinC := by
  have he : (8/3:ℝ) ≤ Real.exp 1 := (by norm_num : (8/3:ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  constructor
  · apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    exact (by norm_num [robinC] : (3:ℝ) ≤ robinC*(8/3)).trans (mul_le_mul_of_nonneg_left he (by norm_num [robinC]))
  · apply (le_sub_iff_add_le' (a:=1)).mp
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    exact (by norm_num [robinC] : (1:ℝ) ≤ (robinC-1)*(8/3)).trans
      (mul_le_mul_of_nonneg_left he (by norm_num [robinC]))

private theorem robin_logThree : (1:ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos _) Real.exp_one_lt_three

private theorem robinLog4_scaled : (495077266797/1000000000000:ℝ) ≤ Real.log (105/64) ∧
    Real.log (105/64) ≤ (495077266798/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog4 : (5347107530715/1000000000000:ℝ) ≤ Real.log (210/1) ∧
    Real.log (210/1) ≤ (5347107530720/1000000000000:ℝ) := by
  rw [show (210/1:ℝ) = 2^7*(105/64) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog4_scaled.1,log_two_bounds.1]
  · linarith only [robinLog4_scaled.2,log_two_bounds.2]

private theorem robinLogLower4_scaled : (290261405120/1000000000000:ℝ) ≤ Real.log (1069421506143/800000000000) ∧
    Real.log (1069421506143/800000000000) ≤ (290261405121/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower4 : (1676555766238/1000000000000:ℝ) ≤ Real.log (1069421506143/200000000000) ∧
    Real.log (1069421506143/200000000000) ≤ (1676555766243/1000000000000:ℝ) := by
  rw [show (1069421506143/200000000000:ℝ) = 2^2*(1069421506143/800000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower4_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower4_scaled.2,log_two_bounds.2]

private theorem robinLog5_scaled : (120383817356/1000000000000:ℝ) ≤ Real.log (1155/1024) ∧
    Real.log (1155/1024) ≤ (120383817357/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog5 : (7745002803513/1000000000000:ℝ) ≤ Real.log (2310/1) ∧
    Real.log (2310/1) ≤ (7745002803518/1000000000000:ℝ) := by
  rw [show (2310/1:ℝ) = 2^11*(1155/1024) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog5_scaled.1,log_two_bounds.1]
  · linarith only [robinLog5_scaled.2,log_two_bounds.2]

private theorem robinLogLower5_scaled : (660753474726/1000000000000:ℝ) ≤ Real.log (7745002803513/4000000000000) ∧
    Real.log (7745002803513/4000000000000) ≤ (660753474727/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower5 : (2047047835843/1000000000000:ℝ) ≤ Real.log (7745002803513/1000000000000) ∧
    Real.log (7745002803513/1000000000000) ≤ (2047047835848/1000000000000:ℝ) := by
  rw [show (7745002803513/1000000000000:ℝ) = 2^2*(7745002803513/4000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower5_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower5_scaled.2,log_two_bounds.2]

private theorem robinLog6_scaled : (605891633138/1000000000000:ℝ) ≤ Real.log (15015/8192) ∧
    Real.log (15015/8192) ≤ (605891633139/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog6 : (10309952160975/1000000000000:ℝ) ≤ Real.log (30030/1) ∧
    Real.log (30030/1) ≤ (10309952160980/1000000000000:ℝ) := by
  rw [show (30030/1:ℝ) = 2^14*(15015/8192) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog6_scaled.1,log_two_bounds.1]
  · linarith only [robinLog6_scaled.2,log_two_bounds.2]

private theorem robinLogLower6_scaled : (253668116277/1000000000000:ℝ) ≤ Real.log (412398086439/320000000000) ∧
    Real.log (412398086439/320000000000) ≤ (253668116278/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower6 : (2333109657955/1000000000000:ℝ) ≤ Real.log (412398086439/40000000000) ∧
    Real.log (412398086439/40000000000) ≤ (2333109657960/1000000000000:ℝ) := by
  rw [show (412398086439/40000000000:ℝ) = 2^3*(412398086439/320000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower6_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower6_scaled.2,log_two_bounds.2]

private theorem robinLog7_scaled : (666516254954/1000000000000:ℝ) ≤ Real.log (255255/131072) ∧
    Real.log (255255/131072) ≤ (666516254955/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog7 : (13143165505031/1000000000000:ℝ) ≤ Real.log (510510/1) ∧
    Real.log (510510/1) ≤ (13143165505036/1000000000000:ℝ) := by
  rw [show (510510/1:ℝ) = 2^18*(255255/131072) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog7_scaled.1,log_two_bounds.1]
  · linarith only [robinLog7_scaled.2,log_two_bounds.2]

private theorem robinLogLower7_scaled : (496460348377/1000000000000:ℝ) ≤ Real.log (13143165505031/8000000000000) ∧
    Real.log (13143165505031/8000000000000) ≤ (496460348378/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower7 : (2575901890055/1000000000000:ℝ) ≤ Real.log (13143165505031/1000000000000) ∧
    Real.log (13143165505031/1000000000000) ≤ (2575901890060/1000000000000:ℝ) := by
  rw [show (13143165505031/1000000000000:ℝ) = 2^3*(13143165505031/8000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower7_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower7_scaled.2,log_two_bounds.2]

private theorem robinLog8_scaled : (145219331321/1000000000000:ℝ) ≤ Real.log (4849845/4194304) ∧
    Real.log (4849845/4194304) ≤ (145219331322/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog8 : (16087604484198/1000000000000:ℝ) ≤ Real.log (9699690/1) ∧
    Real.log (9699690/1) ≤ (16087604484203/1000000000000:ℝ) := by
  rw [show (9699690/1:ℝ) = 2^23*(4849845/4194304) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog8_scaled.1,log_two_bounds.1]
  · linarith only [robinLog8_scaled.2,log_two_bounds.2]

private theorem robinLogLower8_scaled : (5460345405/1000000000000:ℝ) ≤ Real.log (8043802242099/8000000000000) ∧
    Real.log (8043802242099/8000000000000) ≤ (5460345406/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower8 : (2778049067643/1000000000000:ℝ) ≤ Real.log (8043802242099/500000000000) ∧
    Real.log (8043802242099/500000000000) ≤ (2778049067648/1000000000000:ℝ) := by
  rw [show (8043802242099/500000000000:ℝ) = 2^4*(8043802242099/8000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower8_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower8_scaled.2,log_two_bounds.2]

private theorem robinLog9_scaled : (508124825010/1000000000000:ℝ) ≤ Real.log (111546435/67108864) ∧
    Real.log (111546435/67108864) ≤ (508124825011/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog9 : (19223098700127/1000000000000:ℝ) ≤ Real.log (223092870/1) ∧
    Real.log (223092870/1) ≤ (19223098700132/1000000000000:ℝ) := by
  rw [show (223092870/1:ℝ) = 2^27*(111546435/67108864) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog9_scaled.1,log_two_bounds.1]
  · linarith only [robinLog9_scaled.2,log_two_bounds.2]

private theorem robinLogLower9_scaled : (183523890998/1000000000000:ℝ) ≤ Real.log (19223098700127/16000000000000) ∧
    Real.log (19223098700127/16000000000000) ≤ (183523890999/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower9 : (2956112613236/1000000000000:ℝ) ≤ Real.log (19223098700127/1000000000000) ∧
    Real.log (19223098700127/1000000000000) ≤ (2956112613241/1000000000000:ℝ) := by
  rw [show (19223098700127/1000000000000:ℝ) = 2^4*(19223098700127/16000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower9_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower9_scaled.2,log_two_bounds.2]

private theorem robinLog10_scaled : (409684752197/1000000000000:ℝ) ≤ Real.log (3234846615/2147483648) ∧
    Real.log (3234846615/2147483648) ≤ (409684752198/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog10 : (22590394530113/1000000000000:ℝ) ≤ Real.log (6469693230/1) ∧
    Real.log (6469693230/1) ≤ (22590394530118/1000000000000:ℝ) := by
  rw [show (6469693230/1:ℝ) = 2^32*(3234846615/2147483648) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog10_scaled.1,log_two_bounds.1]
  · linarith only [robinLog10_scaled.2,log_two_bounds.2]

private theorem robinLogLower10_scaled : (344936072900/1000000000000:ℝ) ≤ Real.log (22590394530113/16000000000000) ∧
    Real.log (22590394530113/16000000000000) ≤ (344936072901/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower10 : (3117524795137/1000000000000:ℝ) ≤ Real.log (22590394530113/1000000000000) ∧
    Real.log (22590394530113/1000000000000) ≤ (3117524795142/1000000000000:ℝ) := by
  rw [show (22590394530113/1000000000000:ℝ) = 2^4*(22590394530113/16000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower10_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower10_scaled.2,log_two_bounds.2]

private theorem robinLog11_scaled : (377936053882/1000000000000:ℝ) ≤ Real.log (100280245065/68719476736) ∧
    Real.log (100280245065/68719476736) ≤ (377936053883/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog11 : (26024381734598/1000000000000:ℝ) ≤ Real.log (200560490130/1) ∧
    Real.log (200560490130/1) ≤ (26024381734603/1000000000000:ℝ) := by
  rw [show (200560490130/1:ℝ) = 2^37*(100280245065/68719476736) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog11_scaled.1,log_two_bounds.1]
  · linarith only [robinLog11_scaled.2,log_two_bounds.2]

private theorem robinLogLower11_scaled : (486445135383/1000000000000:ℝ) ≤ Real.log (13012190867299/8000000000000) ∧
    Real.log (13012190867299/8000000000000) ≤ (486445135384/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower11 : (3259033857621/1000000000000:ℝ) ≤ Real.log (13012190867299/500000000000) ∧
    Real.log (13012190867299/500000000000) ≤ (3259033857626/1000000000000:ℝ) := by
  rw [show (13012190867299/500000000000:ℝ) = 2^4*(13012190867299/8000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower11_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower11_scaled.2,log_two_bounds.2]

private theorem robinLog12_scaled : (523118063727/1000000000000:ℝ) ≤ Real.log (3710369067405/2199023255552) ∧
    Real.log (3710369067405/2199023255552) ≤ (523118063728/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLog12 : (29635299647243/1000000000000:ℝ) ≤ Real.log (7420738134810/1) ∧
    Real.log (7420738134810/1) ≤ (29635299647248/1000000000000:ℝ) := by
  rw [show (7420738134810/1:ℝ) = 2^42*(3710369067405/2199023255552) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLog12_scaled.1,log_two_bounds.1]
  · linarith only [robinLog12_scaled.2,log_two_bounds.2]

private theorem robinLogLower12_scaled : (616377484210/1000000000000:ℝ) ≤ Real.log (29635299647243/16000000000000) ∧
    Real.log (29635299647243/16000000000000) ≤ (616377484211/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem robinLogLower12 : (3388966206448/1000000000000:ℝ) ≤ Real.log (29635299647243/1000000000000) ∧
    Real.log (29635299647243/1000000000000) ≤ (3388966206453/1000000000000:ℝ) := by
  rw [show (29635299647243/1000000000000:ℝ) = 2^4*(29635299647243/16000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [robinLogLower12_scaled.1,log_two_bounds.1]
  · linarith only [robinLogLower12_scaled.2,log_two_bounds.2]

private theorem robin_small_bound (n r : ℕ) (hr₀ : 4≤r) (hr₁ : r≤12)
    (hnp : (∏ p ∈ robinPrefix r, p)≤n) :
    (r:ℝ)*Real.log (Real.log (n:ℝ)) ≤ robinC * Real.log (n:ℝ) := by
  interval_cases r
  · have hp : (∏ p ∈ robinPrefix 4, p) = 210 := by decide
    rw [hp] at hnp
    have hnum : (210:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 5347107530715/1000000000000 := by norm_num
    have hprim : (5347107530715/1000000000000:ℝ) ≤ Real.log (210:ℝ) := by simpa only [div_one] using robinLog4.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (5347107530715/1000000000000:ℝ) ≤ 1676555766243/1000000000000 := by
      rw [show (5347107530715/1000000000000:ℝ) = 1069421506143/200000000000 by norm_num]
      exact robinLogLower4.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 4 by norm_num)
    have hbase : (4:ℝ)*Real.log (5347107530715/1000000000000) ≤ robinC*(5347107530715/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])
  · have hp : (∏ p ∈ robinPrefix 5, p) = 2310 := by decide
    rw [hp] at hnp
    have hnum : (2310:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 7745002803513/1000000000000 := by norm_num
    have hprim : (7745002803513/1000000000000:ℝ) ≤ Real.log (2310:ℝ) := by simpa only [div_one] using robinLog5.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (7745002803513/1000000000000:ℝ) ≤ 2047047835848/1000000000000 := by
      rw [show (7745002803513/1000000000000:ℝ) = 7745002803513/1000000000000 by norm_num]
      exact robinLogLower5.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 5 by norm_num)
    have hbase : (5:ℝ)*Real.log (7745002803513/1000000000000) ≤ robinC*(7745002803513/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])
  · have hp : (∏ p ∈ robinPrefix 6, p) = 30030 := by decide
    rw [hp] at hnp
    have hnum : (30030:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 10309952160975/1000000000000 := by norm_num
    have hprim : (10309952160975/1000000000000:ℝ) ≤ Real.log (30030:ℝ) := by simpa only [div_one] using robinLog6.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (10309952160975/1000000000000:ℝ) ≤ 2333109657960/1000000000000 := by
      rw [show (10309952160975/1000000000000:ℝ) = 412398086439/40000000000 by norm_num]
      exact robinLogLower6.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 6 by norm_num)
    have hbase : (6:ℝ)*Real.log (10309952160975/1000000000000) ≤ robinC*(10309952160975/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])
  · have hp : (∏ p ∈ robinPrefix 7, p) = 510510 := by decide
    rw [hp] at hnp
    have hnum : (510510:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 13143165505031/1000000000000 := by norm_num
    have hprim : (13143165505031/1000000000000:ℝ) ≤ Real.log (510510:ℝ) := by simpa only [div_one] using robinLog7.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (13143165505031/1000000000000:ℝ) ≤ 2575901890060/1000000000000 := by
      rw [show (13143165505031/1000000000000:ℝ) = 13143165505031/1000000000000 by norm_num]
      exact robinLogLower7.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 7 by norm_num)
    have hbase : (7:ℝ)*Real.log (13143165505031/1000000000000) ≤ robinC*(13143165505031/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])
  · have hp : (∏ p ∈ robinPrefix 8, p) = 9699690 := by decide
    rw [hp] at hnp
    have hnum : (9699690:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 16087604484198/1000000000000 := by norm_num
    have hprim : (16087604484198/1000000000000:ℝ) ≤ Real.log (9699690:ℝ) := by simpa only [div_one] using robinLog8.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (16087604484198/1000000000000:ℝ) ≤ 2778049067648/1000000000000 := by
      rw [show (16087604484198/1000000000000:ℝ) = 8043802242099/500000000000 by norm_num]
      exact robinLogLower8.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 8 by norm_num)
    have hbase : (8:ℝ)*Real.log (16087604484198/1000000000000) ≤ robinC*(16087604484198/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])
  · have hp : (∏ p ∈ robinPrefix 9, p) = 223092870 := by decide
    rw [hp] at hnp
    have hnum : (223092870:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 19223098700127/1000000000000 := by norm_num
    have hprim : (19223098700127/1000000000000:ℝ) ≤ Real.log (223092870:ℝ) := by simpa only [div_one] using robinLog9.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (19223098700127/1000000000000:ℝ) ≤ 2956112613241/1000000000000 := by
      rw [show (19223098700127/1000000000000:ℝ) = 19223098700127/1000000000000 by norm_num]
      exact robinLogLower9.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 9 by norm_num)
    have hbase : (9:ℝ)*Real.log (19223098700127/1000000000000) ≤ robinC*(19223098700127/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])
  · have hp : (∏ p ∈ robinPrefix 10, p) = 6469693230 := by decide
    rw [hp] at hnp
    have hnum : (6469693230:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 22590394530113/1000000000000 := by norm_num
    have hprim : (22590394530113/1000000000000:ℝ) ≤ Real.log (6469693230:ℝ) := by simpa only [div_one] using robinLog10.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (22590394530113/1000000000000:ℝ) ≤ 3117524795142/1000000000000 := by
      rw [show (22590394530113/1000000000000:ℝ) = 22590394530113/1000000000000 by norm_num]
      exact robinLogLower10.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 10 by norm_num)
    have hbase : (10:ℝ)*Real.log (22590394530113/1000000000000) ≤ robinC*(22590394530113/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])
  · have hp : (∏ p ∈ robinPrefix 11, p) = 200560490130 := by decide
    rw [hp] at hnp
    have hnum : (200560490130:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 26024381734598/1000000000000 := by norm_num
    have hprim : (26024381734598/1000000000000:ℝ) ≤ Real.log (200560490130:ℝ) := by simpa only [div_one] using robinLog11.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (26024381734598/1000000000000:ℝ) ≤ 3259033857626/1000000000000 := by
      rw [show (26024381734598/1000000000000:ℝ) = 13012190867299/500000000000 by norm_num]
      exact robinLogLower11.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 11 by norm_num)
    have hbase : (11:ℝ)*Real.log (26024381734598/1000000000000) ≤ robinC*(26024381734598/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])
  · have hp : (∏ p ∈ robinPrefix 12, p) = 7420738134810 := by decide
    rw [hp] at hnp
    have hnum : (7420738134810:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp
    have hlo : (0:ℝ) < 29635299647243/1000000000000 := by norm_num
    have hprim : (29635299647243/1000000000000:ℝ) ≤ Real.log (7420738134810:ℝ) := by simpa only [div_one] using robinLog12.1
    have hlogp := hprim.trans (Real.log_le_log (by norm_num) hnum)
    have hfun : Real.log (29635299647243/1000000000000:ℝ) ≤ 3388966206453/1000000000000 := by
      rw [show (29635299647243/1000000000000:ℝ) = 29635299647243/1000000000000 by norm_num]
      exact robinLogLower12.2
    have hf := mul_le_mul_of_nonneg_left hfun (show (0:ℝ) ≤ 12 by norm_num)
    have hbase : (12:ℝ)*Real.log (29635299647243/1000000000000) ≤ robinC*(29635299647243/1000000000000) :=
      hf.trans (by norm_num [robinC])
    norm_num only [Nat.cast_ofNat]
    exact robin_tangent (by norm_num) hlo hlogp hbase (by norm_num [robinC])

/-- Explicit global bound for the number of distinct prime factors. -/
theorem robin_distinct_primes (n : ℕ) (hn : 3≤n) :
    (n.primeFactors.card:ℝ) ≤ robinC * Real.log (n:ℝ) / Real.log (Real.log (n:ℝ)) := by
  let S := n.primeFactors
  let r := S.card
  let t := Real.log (n:ℝ)
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ht1 : 1<t := robin_logThree.trans_le (Real.log_le_log (by norm_num) hnR)
  have ht : 0<t := zero_lt_one.trans ht1
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hprod : (∏ p ∈ S, p) ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  apply (le_div_iff₀ (Real.log_pos ht1)).mpr
  change (r:ℝ)*Real.log t ≤ robinC*t
  by_cases h3 : r≤3
  · have hr3 : (r:ℝ)≤3 := by exact_mod_cast h3
    calc
      _ ≤ (r:ℝ)*(t/Real.exp 1) := mul_le_mul_of_nonneg_left (robin_log_ratio ht) (Nat.cast_nonneg _)
      _ ≤ 3*(t/Real.exp 1) := mul_le_mul_of_nonneg_right hr3 (by positivity)
      _ = (3/Real.exp 1)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right robin_exp_bound.1 ht.le
  by_cases h12 : r≤12
  · exact robin_small_bound n r (by omega) h12 ((robinPrefix_compare S hS r (by omega) rfl).trans hprod)
  · have hr : 13≤r := by omega
    have hp := (robinPrime_product r hr S hS rfl).trans hprod
    have hrR : (3:ℝ) ≤ r := by exact_mod_cast (show 3≤r by omega)
    have hrp : 0<(r:ℝ) := by linarith
    have hL : 1<Real.log (r:ℝ) := robin_logThree.trans_le (Real.log_le_log (by norm_num) hrR)
    let a := (r:ℝ)*Real.log (r:ℝ)
    have ha : 0<a := mul_pos hrp (zero_lt_one.trans hL)
    have hat : a≤t := by
      have hcast : (r:ℝ)^r ≤ (n:ℝ) := by exact_mod_cast hp
      have hlog := Real.log_le_log (pow_pos hrp _) hcast
      rwa [Real.log_pow] at hlog
    have hbase : (r:ℝ)*Real.log a ≤ robinC*a := by
      have he := robin_log_ratio (zero_lt_one.trans hL)
      have hlog : Real.log a ≤ robinC*Real.log (r:ℝ) := calc
        _ = Real.log (r:ℝ) + Real.log (Real.log (r:ℝ)) := Real.log_mul hrp.ne' (zero_lt_one.trans hL).ne'
        _ ≤ (1+1/Real.exp 1)*Real.log (r:ℝ) := by
          rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
          exact add_le_add le_rfl he
        _ ≤ _ := mul_le_mul_of_nonneg_right robin_exp_bound.2 (zero_le_one.trans hL.le)
      calc
        _ ≤ (r:ℝ)*(robinC*Real.log (r:ℝ)) := mul_le_mul_of_nonneg_left hlog hrp.le
        _ = _ := by unfold a; ring
    have hslope : (r:ℝ) ≤ robinC*a := calc
      _ = (r:ℝ)*1 := (mul_one _).symm
      _ ≤ (r:ℝ)*Real.log (r:ℝ) := mul_le_mul_of_nonneg_left hL.le hrp.le
      _ = 1*a := (one_mul a).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [robinC] : (1:ℝ) ≤ robinC) ha.le
    exact robin_tangent hrp.le ha hat hbase hslope


private theorem logN_scaled : (508124825010/1000000000000:ℝ) ≤ Real.log (111546435/67108864) ∧
    Real.log (111546435/67108864) ≤ (508124825011/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN : (19223098700127/1000000000000:ℝ) ≤ Real.log (223092870/1) ∧
    Real.log (223092870/1) ≤ (19223098700132/1000000000000:ℝ) := by
  rw [show (223092870/1:ℝ) = 2^27*(111546435/67108864) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled.1,log_two_bounds.1]
  · linarith only [logN_scaled.2,log_two_bounds.2]

private theorem logLower_scaled : (183523890998/1000000000000:ℝ) ≤ Real.log (19223098700127/16000000000000) ∧
    Real.log (19223098700127/16000000000000) ≤ (183523890999/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower : (2956112613236/1000000000000:ℝ) ≤ Real.log (19223098700127/1000000000000) ∧
    Real.log (19223098700127/1000000000000) ≤ (2956112613241/1000000000000:ℝ) := by
  rw [show (19223098700127/1000000000000:ℝ) = 2^4*(19223098700127/16000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled.1,log_two_bounds.1]
  · linarith only [logLower_scaled.2,log_two_bounds.2]

private theorem logUpper_scaled : (183523890998/1000000000000:ℝ) ≤ Real.log (4805774675033/4000000000000) ∧
    Real.log (4805774675033/4000000000000) ≤ (183523890999/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper : (2956112613236/1000000000000:ℝ) ≤ Real.log (4805774675033/250000000000) ∧
    Real.log (4805774675033/250000000000) ≤ (2956112613241/1000000000000:ℝ) := by
  rw [show (4805774675033/250000000000:ℝ) = 2^4*(4805774675033/4000000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled.1,log_two_bounds.1]
  · linarith only [logUpper_scaled.2,log_two_bounds.2]

private theorem log_n : (19223098700127/1000000000000:ℝ) ≤ Real.log 223092870 ∧ Real.log 223092870 ≤ (19223098700132/1000000000000:ℝ) := by
  simpa only [div_one] using logN

private theorem log_log_n :
    (2956112613236/1000000000000:ℝ) ≤ Real.log (Real.log 223092870) ∧
      Real.log (Real.log 223092870) ≤ (2956112613241/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 19223098700127/1000000000000 := by norm_num
  have hlow : (2956112613236/1000000000000:ℝ) ≤ Real.log (19223098700127/1000000000000) := by
    convert logLower.1 using 1 <;> norm_num
  have hhigh : Real.log (19223098700132/1000000000000) ≤ (2956112613241/1000000000000:ℝ) := by
    convert logUpper.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n.1),
    (Real.log_le_log (hl.trans_le log_n.1) log_n.2).trans hhigh⟩


theorem witness_floor (C : ℝ) (h : OmegaDistinctPrimesRobinBound C) :
    (138401274/100000000 : ℝ) < C := by
  have hn : (223092870:ℕ).primeFactors.card ≥ 9 := by
    have hP : (∏ p ∈ robinPrefix 9, p) = 223092870 := by decide
    have H : ∀ p ∈ robinPrimes, Nat.Prime p := by decide
    have hsub : robinPrefix 9 ⊆ (223092870:ℕ).primeFactors := by
      intro p hp
      have h₀ : p ∈ robinPrimes := (Finset.mem_filter.mp hp).1
      have hd := Finset.dvd_prod_of_mem (fun n : ℕ => n) hp
      rw [hP] at hd
      exact Nat.mem_primeFactors.mpr ⟨H p h₀,hd,by decide⟩
    exact (robinPrefix_card 9 (by decide)).ge.trans (Finset.card_le_card hsub)
  have hr : (9:ℝ) ≤ ((223092870:ℕ).primeFactors.card : ℝ) := by exact_mod_cast hn
  have hpos : 0 < Real.log (Real.log 223092870) :=
    (by norm_num : (0:ℝ)<2956112613236/1000000000000).trans_le log_log_n.1
  have hlogp : 0 ≤ Real.log 223092870 := Real.log_nonneg (by norm_num)
  have hb := (le_div_iff₀ hpos).mp (h 223092870 (by decide))
  have hl := mul_le_mul hr log_log_n.1 (by norm_num : (0:ℝ)≤2956112613236/1000000000000) (Nat.cast_nonneg _)
  by_contra hnC
  have hC : C ≤ 138401274/100000000 := le_of_not_gt hnC
  have hu := (mul_le_mul_of_nonneg_right hC hlogp).trans
    (mul_le_mul_of_nonneg_left log_n.2 (by norm_num : (0:ℝ)≤138401274/100000000))
  have hrat : (138401274/100000000 : ℝ)*(19223098700132/1000000000000) < 9*(2956112613236/1000000000000) := by norm_num
  exact (not_lt_of_ge ((hl.trans hb).trans hu)) hrat

#print axioms witness_floor

theorem target_bound : OmegaDistinctPrimesRobinBound (1384012741/1000000000) := by
  exact robin_distinct_primes

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
