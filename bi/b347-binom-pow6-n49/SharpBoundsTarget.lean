import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b347-binom-pow6-n49/ (exclude .lake/) -/


namespace SharpBounds

/-- Binomial 6th-Power Sum Σ C(49, k)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (49 + 1), (((Nat.choose 49 k) : ℝ) ^ 6))

private noncomputable def summand (j : ℕ) : ℝ := ((Nat.choose 49 j : ℝ)^6)

private theorem pref_0 : (Finset.range 0).sum summand = 0 := by rw [Finset.range_zero, Finset.sum_empty]

private theorem pref_4 : (Finset.range 4).sum summand = 39111419562664690046289954 := by
  rw [Finset.sum_range_succ summand 3, Finset.sum_range_succ summand 2, Finset.sum_range_succ summand 1, Finset.sum_range_succ summand 0, pref_0]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_8 : (Finset.range 8).sum summand = 401776731380708492538470074572013562499804063778 := by
  rw [Finset.sum_range_succ summand 7, Finset.sum_range_succ summand 6, Finset.sum_range_succ summand 5, Finset.sum_range_succ summand 4, pref_4]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_12 : (Finset.range 12).sum summand = 612055396961702779606049818470802990511282626924267856271544482 := by
  rw [Finset.sum_range_succ summand 11, Finset.sum_range_succ summand 10, Finset.sum_range_succ summand 9, Finset.sum_range_succ summand 8, pref_8]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_16 : (Finset.range 16).sum summand = 15393449267067694947534523248914664535331349172804862369261461415762899106 := by
  rw [Finset.sum_range_succ summand 15, Finset.sum_range_succ summand 14, Finset.sum_range_succ summand 13, Finset.sum_range_succ summand 12, pref_12]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_20 : (Finset.range 20).sum summand = 47341089636573398374827417438976610720784756751293327152748854586169615034246020 := by
  rw [Finset.sum_range_succ summand 19, Finset.sum_range_succ summand 18, Finset.sum_range_succ summand 17, Finset.sum_range_succ summand 16, pref_16]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_24 : (Finset.range 24).sum summand = 58616195602490550049868416987321034325216332749344421931280447831085746949267022724 := by
  rw [Finset.sum_range_succ summand 23, Finset.sum_range_succ summand 22, Finset.sum_range_succ summand 21, Finset.sum_range_succ summand 20, pref_20]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_28 : (Finset.range 28).sum summand = 240639944029655717930966294891275384579792869155614487697290356246397866975245796228 := by
  rw [Finset.sum_range_succ summand 27, Finset.sum_range_succ summand 26, Finset.sum_range_succ summand 25, Finset.sum_range_succ summand 24, pref_24]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_32 : (Finset.range 32).sum summand = 244744329935871900363825334885583901290320790402649834769212196560138751977688564612 := by
  rw [Finset.sum_range_succ summand 31, Finset.sum_range_succ summand 30, Finset.sum_range_succ summand 29, Finset.sum_range_succ summand 28, pref_28]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_36 : (Finset.range 36).sum summand = 244744406728008803475882944407413059739982907074522274538025884700878472288463763046 := by
  rw [Finset.sum_range_succ summand 35, Finset.sum_range_succ summand 34, Finset.sum_range_succ summand 33, Finset.sum_range_succ summand 32, pref_32]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_40 : (Finset.range 40).sum summand = 244744406728009131989578654192188704923241527472718844072081883836005806990436095590 := by
  rw [Finset.sum_range_succ summand 39, Finset.sum_range_succ summand 38, Finset.sum_range_succ summand 37, Finset.sum_range_succ summand 36, pref_36]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_44 : (Finset.range 44).sum summand = 244744406728009131989578654267390670327015228000343550676486867431796256364018958054 := by
  rw [Finset.sum_range_succ summand 43, Finset.sum_range_succ summand 42, Finset.sum_range_succ summand 41, Finset.sum_range_succ summand 40, pref_40]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_48 : (Finset.range 48).sum summand = 244744406728009131989578654267390670327015228048421558710393576375375357449699040998 := by
  rw [Finset.sum_range_succ summand 47, Finset.sum_range_succ summand 46, Finset.sum_range_succ summand 45, Finset.sum_range_succ summand 44, pref_44]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_50 : (Finset.range 50).sum summand = 244744406728009131989578654267390670327015228048421558710393576375375357463540328200 := by
  rw [Finset.sum_range_succ summand 49, Finset.sum_range_succ summand 48, pref_48]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

theorem target_bound : target_pred (244744406728009131989578654267390670327015228048421558710393576375375357463540328200) := by
  change (244744406728009131989578654267390670327015228048421558710393576375375357463540328200 : ℝ) ≤ (Finset.range 50).sum summand
  exact le_of_eq pref_50.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
