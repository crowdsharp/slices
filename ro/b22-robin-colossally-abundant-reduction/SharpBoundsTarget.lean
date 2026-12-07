/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b22-robin-colossally-abundant-reduction/ (or sharded slices/ro/b22-robin-colossally-abundant-reduction/; exclude .lake/) -/

module

public import Mathlib

@[expose] public section

namespace SharpBounds

/-- Robin's (1984) reduction: if Robin's inequality fails for any `n > 5040`, it fails at a
    colossally abundant number `m > 5040` (`C = 1` exact). -/
def B22RobinColossallyAbundantReductionBound (C : ℝ) : Prop :=
  C = 1 ∧
  ∃ γ : ℝ,
    Filter.Tendsto
      (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹) - Real.log (m : ℝ))
      Filter.atTop (nhds γ) ∧
    ((∃ n : ℕ, 5040 < n ∧ Real.exp γ * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℝ)) →
      ∃ m : ℕ, 5040 < m ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
          ((∑ d ∈ k.divisors, d : ℕ) : ℝ) / (k : ℝ) ^ (1 + ε) ≤
            ((∑ d ∈ m.divisors, d : ℕ) : ℝ) / (m : ℝ) ^ (1 + ε)) ∧
        Real.exp γ * (m : ℝ) * Real.log (Real.log (m : ℝ)) ≤ ((∑ d ∈ m.divisors, d : ℕ) : ℝ))

/- The proof uses the tangent to log(log L) at L = log n. The tangent
   method is also developed in kimihiro64/Robin1984 (CAProfile and
   RobinTangentTransfer). The finite cutoff and the integer comparisons
   below use only Mathlib and are checked in this file. -/
open Filter Real Finset
open scoped Topology

private def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- Trial division with structural fuel gives a kernel-reducible smallest factor. -/
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f + 1, k => if n < k*k then n else if n % k = 0 then k else trial n f (k+2)

private theorem trial_eq (n f k : ℕ) (h : n < (k + 2*f)^2) :
    trial n f k = Nat.minFacAux n k := by
  induction f generalizing k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, pow_two] at h
    rw [trial, Nat.minFacAux, ite_eq_left h]
  | succ f ih =>
    rw [trial, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs
    · rfl
    · rfl
    · apply ih
      convert h using 2; ring

private def firstFactor (n : ℕ) := if n % 2 = 0 then 2 else trial n (if n ≤ 131072 then 192 else n) 3

private theorem firstFactor_eq (n : ℕ) : firstFactor n = n.minFac := by
  rw [firstFactor, Nat.minFac_eq]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split
  · rfl
  · apply trial_eq
    split <;> rename_i hb
    · norm_num; omega
    · nlinarith [Nat.zero_le (n*n)]

private def factors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n =>
    if n < 2 then [] else
      let p := firstFactor n
      p :: factors f (n / p)

private theorem factors_eq (f n : ℕ) (h : n < 2 ^ f) : factors f n = n.primeFactorsList := by
  induction f generalizing n with
  | zero => have : n = 0 := by simpa using h
            simp [this, factors]
  | succ f ih =>
    rcases n with _ | _ | n
    · simp [factors]
    · simp [factors]
    · rw [factors, ite_eq_right (by omega), firstFactor_eq, Nat.primeFactorsList]
      apply congrArg (_ :: ·)
      apply ih
      apply (Nat.div_lt_iff_lt_mul (Nat.minFac_pos _)).2
      rw [pow_succ] at h
      exact h.trans_le (Nat.mul_le_mul_left _ (Nat.minFac_prime (by omega : n+2 ≠ 1)).two_le)

private def fastSigma (n : ℕ) : ℕ :=
  let ps := factors (if n ≤ 131072 then 18 else n+1) n
  ∏ p ∈ ps.toFinset, ∑ k ∈ Finset.range (ps.count p + 1), p ^ k

private theorem fastSigma_eq {n : ℕ} (hn : 0 < n) : fastSigma n = sigma n := by
  have h : n < 2 ^ (if n ≤ 131072 then 18 else n+1) := by
    split
    · norm_num; omega
    · exact (Nat.lt_two_pow_self ..).trans_le (by simp [pow_succ])
  simp only [fastSigma, factors_eq _ n h, Nat.primeFactorsList_count_eq,
    sigma, Nat.sum_divisors hn.ne', Nat.primeFactors]

private def checkRun (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, lo => p lo && checkRun p len (lo+1)

private theorem checkRun_sound {p : ℕ → Bool} {len lo n : ℕ}
    (h : checkRun p len lo = true) (hl : lo ≤ n) (hu : n < lo+len) : p n = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : n = lo
    · simpa [he] using h₁
    · exact ih h₂ (by omega) (by omega)


/-- Upper bounds on 1000 times the abundancy, for the finite Robin check. -/
private def band (n : ℕ) : ℕ :=
  if n < 7560 then 3768 else if n < 10080 then 3841 else
  if n < 15120 then 3902 else if n < 27720 then 3976 else
  if n < 55440 then 4085 else if n < 110880 then 4195 else 4305

/-- Below the cutoff 5040 compare scores at ε = 1/28 against 55440,
    whose divisor sum is 232128. Above the cutoff check the interval bound. -/
private def testValue (n : ℕ) : Bool :=
  if n ≤ 5040 then decide ((fastSigma n)^28 * 55440^29 < 232128^28 * n^29)
  else decide (1000 * fastSigma n < band n * n)

/-- Each prime below 53 occurs to its largest power at most 131072. -/
private def smoothCap : ℕ := 82484671524163506414492210015395932105976990216114737058154792960000000

private def screen (n : ℕ) : Bool :=
  if n ≤ 5040 ∨ smoothCap % n = 0 then testValue n else true

private def testBlock (b : ℕ) := checkRun screen 256 (256*b+1)

/-- Each leaf verifies 256 consecutive integers. Splitting the tree keeps each
    individual kernel reduction small. -/
private def blockTree : ℕ → ℕ → Prop
  | 0, b => testBlock b = true
  | d+1, b => blockTree d b ∧ blockTree d (b + 2^d)

private theorem blockTree_sound {d b j : ℕ} (h : blockTree d b)
    (hl : b ≤ j) (hu : j < b + 2^d) : testBlock j = true := by
  induction d generalizing b with
  | zero =>
    have : j = b := by simp at hu; omega
    simpa only [this, blockTree] using h
  | succ d ih =>
    obtain ⟨h₁, h₂⟩ := h
    rw [pow_succ] at hu
    by_cases hmid : j < b + 2^d
    · exact ih h₁ hl hmid
    · exact ih h₂ (by omega) (by omega)

set_option maxHeartbeats 0 in
private theorem finite_certificate : blockTree 9 0 := by
  iterate 9 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

private theorem screen_passes {n : ℕ} (hn : 0 < n) (hu : n ≤ 131072) : screen n = true := by
  let b := (n - 1) / 256
  have hb : b < 512 := by dsimp [b]; omega
  have ht := blockTree_sound (j := b) finite_certificate (Nat.zero_le b) (by simpa using hb)
  apply checkRun_sound ht <;> dsimp [b] <;> omega

private theorem cap_powers : ∀ p : Fin 53, ∀ k : Fin 18,
    p.val.Prime → p.val ^ k.val ≤ 131072 → p.val ^ k.val ∣ smoothCap := by
  decide +kernel

/-- A number in the finite range which does not divide the cap has a prime factor at least 53. -/
private theorem large_factor {n : ℕ} (hn : 0 < n) (hu : n ≤ 131072) (hc : ¬ n ∣ smoothCap) :
    ∃ p, p.Prime ∧ 53 ≤ p ∧ p ∣ n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hc
  push Not at hc
  obtain ⟨p,k,hp,hpk,hnot⟩ := hc
  have hkpos : k ≠ 0 := by rintro rfl; simp at hnot
  have hpow := (Nat.le_of_dvd hn hpk).trans hu
  have hk : k < 18 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left hp.two_le k
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hbig : 53 ≤ p := by
    by_contra! h
    exact hnot (cap_powers ⟨_,h⟩ ⟨_,hk⟩ hp hpow)
  exact ⟨p,hp,hbig,(dvd_pow_self p hkpos).trans hpk⟩

private theorem small_cofactor {m : ℕ} (hm : 0 < m) (hu : m ≤ 2474) :
    5 * sigma m ≤ 18 * m := by
  have cert : ∀ i : Fin 10, checkRun (fun k => decide (5 * fastSigma k ≤ 18 * k))
      248 (248 * i.val + 1) = true := by
    intro i
    fin_cases i <;> decide +kernel
  let i : Fin 10 := ⟨(m-1)/248, by omega⟩
  have hit := checkRun_sound (n := m) (cert i) (by dsimp [i]; omega) (by dsimp [i]; omega)
  simpa only [fastSigma_eq hm, decide_eq_true_eq] using hit

private theorem prime_power_bound {p : ℕ} (hp : p.Prime) (hbig : 53 ≤ p) (k : ℕ) :
    52 * sigma (p^k) + 1 ≤ 53 * p^k := by
  simp only [sigma, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith only [ih, Nat.mul_le_mul_right (p^k) hbig]

private theorem rough_bound {n p : ℕ} (hn : 0 < n) (hu : n ≤ 131072)
    (hp : p.Prime) (hbig : 53 ≤ p) (hd : p ∣ n) : 1000 * sigma n < band n * n := by
  let k := n.factorization p
  let m := n / p^k
  have hmul : p^k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : 0 < m := Nat.ordCompl_pos p hn.ne'
  have hk : k ≠ 0 := (hp.factorization_pos_of_dvd hn.ne' hd).ne'
  have hpk : p ≤ p^k := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega)
  have hmLimit : m ≤ 2474 := by
    have h := Nat.mul_le_mul_right m (hbig.trans hpk)
    omega
  have hsig : sigma n = sigma (p^k) * sigma m := by
    conv_lhs => rw [← hmul]
    exact Nat.Coprime.sum_divisors_mul ((Nat.coprime_ordCompl hp hn.ne').pow_left k)
  have h₁ := prime_power_bound hp hbig k
  have h₂ := small_cofactor hm hmLimit
  have hmax := Nat.mul_le_mul (show 52 * sigma (p^k) ≤ 53 * p^k by omega) h₂
  have hband : 3768 ≤ band n := by unfold band; split_ifs <;> decide
  have hb := Nat.mul_le_mul_right n hband
  rw [hsig]
  nlinarith only [hmax, hb, hmul, hn]

private theorem unscreen {n : ℕ} (hn : 0 < n) (hu : n ≤ 131072) (h : screen n = true) :
    testValue n = true := by
  unfold screen at h
  split at h
  · exact h
  · rename_i hskip
    have hc : ¬ n ∣ smoothCap := fun hd => hskip (Or.inr (Nat.mod_eq_zero_of_dvd hd))
    obtain ⟨p,hp,hbig,hd⟩ := large_factor hn hu hc
    simpa only [testValue, ite_eq_right (fun h₁ => hskip (Or.inl h₁)),
      fastSigma_eq hn, decide_eq_true_eq] using rough_bound hn hu hp hbig hd


private noncomputable def score (e : ℝ) (n : ℕ) := (sigma n : ℝ) / (n : ℝ) ^ (1+e)

private theorem sig_pos {n : ℕ} (hn : 0 < n) : 0 < (sigma n : ℝ) := by
  have h := ArithmeticFunction.sigma_pos 1 n hn.ne'
  rw [ArithmeticFunction.sigma_one_apply] at h
  exact_mod_cast h

private theorem score_pos {n : ℕ} (hn : 0 < n) (e : ℝ) : 0 < score e n := by
  exact div_pos (sig_pos hn) (rpow_pos_of_pos (by exact_mod_cast hn) _)

private theorem log_score {n : ℕ} (hn : 0 < n) (e : ℝ) :
    log (score e n) = log (sigma n) - (1+e) * log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [score, log_div (sig_pos hn).ne' (rpow_pos_of_pos hn' _).ne', log_rpow hn']

private theorem sum_inv_eq_harmonic (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ = (harmonic n : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem abundance_le {n : ℕ} (hn : 0 < n) :
    (sigma n : ℝ) / n ≤ 1 + log n := by
  calc
    (sigma n : ℝ) / n = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
      unfold sigma
      rw [← Nat.sum_div_divisors n (fun d => d), Nat.cast_sum, Finset.sum_div]
      apply sum_congr rfl
      intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hdpos := Nat.pos_of_mem_divisors hd
      rw [Nat.cast_div hdvd (by exact_mod_cast hdpos.ne' : (d : ℝ) ≠ 0)]
      field_simp
    _ ≤ ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun d hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
      · intros; positivity
    _ ≤ _ := (sum_inv_eq_harmonic n).trans_le (harmonic_le_one_add_log n)

private theorem exists_max_score {e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 0 < k → score e k ≤ score e m := by
  have hconst : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)^e) atTop (nhds 0) := by
    simpa [Function.comp_def, rpow_neg (by positivity : (0:ℝ) ≤ (_ : ℕ)) e, one_div] using
      (tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := ((isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmajor : Tendsto (fun n : ℕ => (1 + log (n : ℝ)) / (n : ℝ)^e) atTop (nhds 0) := by
    simpa [add_div, Function.comp_def] using hconst.add hlog
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hmajor.eventually_lt_const (score_pos (by decide : 0 < 1) e))
  let S := Icc 1 (max N 1)
  have h1 : 1 ∈ S := mem_Icc.mpr ⟨le_rfl, le_max_right ..⟩
  obtain ⟨m, hm, hmax⟩ := S.exists_max_image (score e) ⟨1,h1⟩
  refine ⟨m, (mem_Icc.mp hm).1, fun k hk => ?_⟩
  by_cases h : k ≤ max N 1
  · exact hmax k (mem_Icc.mpr ⟨hk,h⟩)
  · have hr : (0 : ℝ) < k := by exact_mod_cast hk
    calc
      score e k = ((sigma k : ℝ) / k) / (k : ℝ)^e := by
        rw [score, rpow_add hr, rpow_one, div_div]
      _ ≤ _ := div_le_div_of_nonneg_right (abundance_le hk) (rpow_nonneg hr.le _)
      _ ≤ score e 1 := (hN k (by omega)).le
      _ ≤ score e m := hmax 1 h1

private theorem log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log a - log b ≤ (a-b)/b := by
  rw [← log_div ha.ne' hb.ne', sub_div, div_self hb.ne']
  exact log_le_sub_one_of_pos (div_pos ha hb)

private theorem tangent {L U : ℝ} (hL : 1 < L) (hU : 1 < U) :
    log (log U) - log (log L) ≤ (L * log L)⁻¹ * (U - L) := by
  calc
    _ ≤ (log U - log L) / log L := log_tangent (log_pos hU) (log_pos hL)
    _ ≤ ((U-L)/L) / log L := div_le_div_of_nonneg_right
      (log_tangent (by linarith) (by linarith)) (log_pos hL).le
    _ = _ := by ring

private theorem one_lt_log {n : ℕ} (hn : 5040 < n) : 1 < log (n : ℝ) := by
  apply (lt_log_iff_exp_lt (by positivity : (0 : ℝ) < n)).2
  exact exp_one_lt_three.trans (by exact_mod_cast (by omega : 3 < n))

private theorem transfer {n m : ℕ} (hn : 5040 < n) (hm : 5040 < m) (g : ℝ)
    (hbad : exp g * (n : ℝ) * log (log n) ≤ sigma n)
    (hmax : score (log n * log (log n))⁻¹ n ≤ score (log n * log (log n))⁻¹ m) :
    exp g * (m : ℝ) * log (log m) ≤ sigma m := by
  have hn₀ : 0 < n := by omega
  have hm₀ : 0 < m := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hLn := log_pos (one_lt_log hn)
  have hLm := log_pos (one_lt_log hm)
  have ht := tangent (one_lt_log hn) (one_lt_log hm)
  have h₁ := log_le_log (mul_pos (mul_pos (exp_pos g) hn') hLn) hbad
  have h₂ := log_le_log (score_pos hn₀ _) hmax
  rw [log_score hn₀, log_score hm₀] at h₂
  rw [log_mul (mul_pos (exp_pos g) hn').ne' hLn.ne', log_mul (exp_pos g).ne' hn'.ne', log_exp] at h₁
  apply (log_le_log_iff (mul_pos (mul_pos (exp_pos g) hm') hLm) (sig_pos hm₀)).1
  rw [log_mul (mul_pos (exp_pos g) hm').ne' hLm.ne', log_mul (exp_pos g).ne' hm'.ne', log_exp]
  linarith only [h₁, h₂, ht]


/-- Coarse constants suffice if the finite range is split at the large abundancy values. -/
private theorem exp_gamma_lower : 44/25 < exp eulerMascheroniConstant := by
  have hh : (4728/1000 : ℚ) ≤ harmonic 63 := by decide +kernel
  have hh' : (4728/1000 : ℝ) ≤ (harmonic 63 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hh
  have hg := eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  rw [eulerMascheroniSeq] at hg
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.cast_add] at hg
  have hpow : (64:ℝ) = (2:ℝ)^6 := by norm_num
  rw [hpow, log_pow] at hg
  have hlow : (568/1000:ℝ) < eulerMascheroniConstant := by
    norm_num at hg
    linarith [log_two_lt_d9]
  have ht := sum_le_exp_of_nonneg (by norm_num : 0 ≤ (568/1000 : ℝ)) 5
  simp_rw [Finset.sum_range_succ] at ht
  norm_num at ht
  exact lt_trans (by linarith : (44/25:ℝ) < exp (568/1000)) (exp_lt_exp.mpr hlow)

private theorem log_lower (a : ℕ) {x : ℝ} (_hx : 0 < x) (h : (2:ℝ)^a ≤ x^100) :
    (a:ℝ) * 0.693 / 100 ≤ log x := by
  have hh := log_le_log (by positivity : (0:ℝ) < 2^a) h
  rw [log_pow, log_pow] at hh
  have hbase : (0.693:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) a)
  norm_num at hh
  linarith

private theorem row_lower {n : ℕ} (l a b t : ℕ) (hl : l ≤ n) (hp : 0 < l)
    (ha : (2:ℝ)^a ≤ (l:ℝ)^100) (hb : (2:ℝ)^b ≤ ((a:ℝ)*0.693/100)^100)
    (ha₀ : 0 < a) (ht : (t:ℝ)/1000 ≤ (44/25) * ((b:ℝ)*0.693/100)) :
    (t:ℝ)/1000 ≤ exp eulerMascheroniConstant * log (log n) := by
  have h₁ := (log_lower a (by exact_mod_cast hp) ha).trans
    (log_le_log (by exact_mod_cast hp) (by exact_mod_cast hl : (l:ℝ) ≤ n))
  have h₂ := (log_lower b (by positivity) hb).trans (log_le_log (by positivity) h₁)
  exact ht.trans (mul_le_mul exp_gamma_lower.le h₂ (by positivity) (exp_pos _).le)

set_option exponentiation.threshold 2048 in
private theorem band_lower {n : ℕ} (hn : 5040 < n) :
    (band n : ℝ)/1000 ≤ exp eulerMascheroniConstant * log (log n) := by
  unfold band
  split_ifs
  · exact row_lower 5041 1229 309 3768 (by omega) (by decide) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
  · exact row_lower 7560 1288 315 3841 (by omega) (by decide) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
  · exact row_lower 10080 1329 320 3902 (by omega) (by decide) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
  · exact row_lower 15120 1388 326 3976 (by omega) (by decide) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
  · exact row_lower 27720 1475 335 4085 (by omega) (by decide) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
  · exact row_lower 55440 1575 344 4195 (by omega) (by decide) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
  · exact row_lower 110880 1675 353 4305 (by omega) (by decide) (by norm_num)
      (by norm_num) (by decide) (by norm_num)

set_option exponentiation.threshold 2048 in
private theorem small_exponent {n : ℕ} (hn : 131072 ≤ n) :
    (log n * log (log n))⁻¹ ≤ 1/28 := by
  have h := (log_lower 1700 (by norm_num : (0:ℝ) < 131072) (by norm_num)).trans
    (log_le_log (by norm_num) (by exact_mod_cast hn : (131072:ℝ) ≤ n))
  have h' := (log_lower 350 (by norm_num : (0:ℝ) < 1700*0.693/100) (by norm_num)).trans
    (log_le_log (by norm_num) h)
  norm_num at h h'
  have hprod := mul_le_mul h h' (by norm_num) (by linarith)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hprod])


private theorem small_score_lt {m : ℕ} (hm : 0 < m) (hsmall : m ≤ 5040)
    {e : ℝ} (he : e ≤ 1/28) (hc : testValue m = true) :
    score e m < score e 55440 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : sigma 55440 = 232128 := by
    rw [← fastSigma_eq (by decide : 0 < 55440)]
    decide +kernel
  have hNat : (sigma m)^28 * 55440^29 < 232128^28 * m^29 := by
    simpa only [testValue, ite_eq_left hsmall, fastSigma_eq hm, decide_eq_true_eq] using hc
  have hReal : (sigma m : ℝ)^28 * 55440^29 < (sigma 55440 : ℝ)^28 * (m:ℝ)^29 := by
    rw [hw]; exact_mod_cast hNat
  have hs := sig_pos hm
  have hw' := sig_pos (by decide : 0 < 55440)
  have hLog := log_lt_log (by positivity) hReal
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hLog
  simp only [log_pow, Nat.cast_ofNat] at hLog
  have hBase : log (m:ℝ) ≤ log (55440:ℝ) := log_le_log hm' (by exact_mod_cast (by omega : m ≤ 55440))
  have hShift := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hBase)
  apply (log_lt_log_iff (score_pos hm e) (score_pos (by decide) e)).1
  rw [log_score hm, log_score (by decide)]
  push_cast
  nlinarith only [hLog, hShift]

private theorem robin_reduction
    (checks : ∀ n : ℕ, 0 < n → n ≤ 131072 → testValue n = true) :
    B22RobinColossallyAbundantReductionBound 1 := by
  refine ⟨rfl, eulerMascheroniConstant, ?_, ?_⟩
  · simpa only [sum_inv_eq_harmonic] using tendsto_harmonic_sub_log
  rintro ⟨n, hn, hbad⟩
  change exp eulerMascheroniConstant * (n:ℝ) * log (log (n:ℝ)) ≤ sigma n at hbad
  have hn₀ : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn₀
  have hlarge : 131072 ≤ n := by
    by_contra! hl
    have hc := checks n hn₀ hl.le
    have hNat : 1000 * sigma n < band n * n := by
      simpa only [testValue, ite_eq_right (by omega : ¬ n ≤ 5040), fastSigma_eq hn₀,
        decide_eq_true_eq] using hc
    have hr : 1000 * (sigma n : ℝ) < (band n:ℝ) * n := by exact_mod_cast hNat
    have hb := mul_le_mul_of_nonneg_right (band_lower hn) hn'.le
    linarith only [hb, hr, hbad]
  let e := (log (n:ℝ) * log (log (n:ℝ)))⁻¹
  have hL := one_lt_log hn
  have he : 0 < e := inv_pos.mpr (mul_pos (by linarith) (log_pos hL))
  obtain ⟨m, hm, hmax⟩ := exists_max_score he
  have hmLarge : 5040 < m := by
    by_contra! hsmall
    exact (small_score_lt hm hsmall (small_exponent hlarge)
      (checks m hm (by omega))).not_ge (hmax 55440 (by decide))
  exact ⟨m, hmLarge, ⟨e, he, hmax⟩, transfer hn hmLarge _ hbad (hmax n hn₀)⟩

theorem target_bound : B22RobinColossallyAbundantReductionBound 1 :=
  robin_reduction fun _ hn hu => unscreen hn hu (screen_passes hn hu)

end SharpBounds

#print axioms SharpBounds.target_bound
