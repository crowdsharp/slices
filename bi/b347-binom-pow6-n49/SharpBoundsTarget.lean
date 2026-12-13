import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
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

private theorem pref_1 : (Finset.range 1).sum summand = 1 := by
  rw [Finset.sum_range_succ summand 0, pref_0]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_2 : (Finset.range 2).sum summand = 13841287202 := by
  rw [Finset.sum_range_succ summand 1, pref_1]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_3 : (Finset.range 3).sum summand = 2645111189623097378 := by
  rw [Finset.sum_range_succ summand 2, pref_2]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_4 : (Finset.range 4).sum summand = 39111419562664690046289954 := by
  rw [Finset.sum_range_succ summand 3, pref_3]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_5 : (Finset.range 5).sum summand = 90467123071414439855458627639330 := by
  rw [Finset.sum_range_succ summand 4, pref_4]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_6 : (Finset.range 6).sum summand = 48078008033906708943579101099521370146 := by
  rw [Finset.sum_range_succ summand 5, pref_5]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_7 : (Finset.range 7).sum summand = 7477509913730725829650788398575653258160162 := by
  rw [Finset.sum_range_succ summand 6, pref_6]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_8 : (Finset.range 8).sum summand = 401776731380708492538470074572013562499804063778 := by
  rw [Finset.sum_range_succ summand 7, pref_7]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_9 : (Finset.range 9).sum summand = 8413045927503427072698861203403869078819888573981794 := by
  rw [Finset.sum_range_succ summand 8, pref_8]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_10 : (Finset.range 10).sum summand = 75201965403773700575702714638311692539369550473104232610 := by
  rw [Finset.sum_range_succ summand 9, pref_9]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_11 : (Finset.range 11).sum summand = 308067992423141797221364247337673862086050202024709011574946 := by
  rw [Finset.sum_range_succ summand 10, pref_10]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_12 : (Finset.range 12).sum summand = 612055396961702779606049818470802990511282626924267856271544482 := by
  rw [Finset.sum_range_succ summand 11, pref_11]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_13 : (Finset.range 13).sum summand = 617471452703987219242167011041273801419554082997337958679702675618 := by
  rw [Finset.sum_range_succ summand 12, pref_12]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_14 : (Finset.range 14).sum summand = 328513695709859977610587032320973899284172367691674496885175076565154 := by
  rw [Finset.sum_range_succ summand 13, pref_13]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_15 : (Finset.range 15).sum summand = 95123028125825059835937213014447960808033901078420842386893251572707490 := by
  rw [Finset.sum_range_succ summand 14, pref_14]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_16 : (Finset.range 16).sum summand = 15393449267067694947534523248914664535331349172804862369261461415762899106 := by
  rw [Finset.sum_range_succ summand 15, pref_15]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_17 : (Finset.range 17).sum summand = 1424025365988296757612889715982595216760444891653467137605010680960532488547 := by
  rw [Finset.sum_range_succ summand 16, pref_16]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_18 : (Finset.range 18).sum summand = 76792137231625753319381806769036694437645771723941181379815236605485851763588 := by
  rw [Finset.sum_range_succ summand 17, pref_17]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_19 : (Finset.range 19).sum summand = 2456110052638910073549500415391954539154603702135570611528857703680026541974404 := by
  rw [Finset.sum_range_succ summand 18, pref_18]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_20 : (Finset.range 20).sum summand = 47341089636573398374827417438976610720784756751293327152748854586169615034246020 := by
  rw [Finset.sum_range_succ summand 19, pref_19]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_21 : (Finset.range 21).sum summand = 558609060209827179181571191035745585039665718826855897755082881575777583954027396 := by
  rw [Finset.sum_range_succ summand 20, pref_20]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_22 : (Finset.range 22).sum summand = 4104462698353414058612359376115285747222358892807071013103220128977490488294531972 := by
  rw [Finset.sum_range_succ summand 21, pref_21]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_23 : (Finset.range 23).sum summand = 19175144779937458061501212284895203861586147004217455977977673753352888103672374148 := by
  rw [Finset.sum_range_succ summand 22, pref_22]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_24 : (Finset.range 24).sum summand = 58616195602490550049868416987321034325216332749344421931280447831085746949267022724 := by
  rw [Finset.sum_range_succ summand 23, pref_23]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_25 : (Finset.range 25).sum summand = 122372203364004565994789327133695335163507614024210779355196788187687678731770164100 := by
  rw [Finset.sum_range_succ summand 24, pref_24]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_26 : (Finset.range 26).sum summand = 186128211125518581939710237280069636001798895299077136779113128544289610514273305476 := by
  rw [Finset.sum_range_succ summand 25, pref_25]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_27 : (Finset.range 27).sum summand = 225569261948071673928077441982495466465429081044204102732415902622022469359867954052 := by
  rw [Finset.sum_range_succ summand 26, pref_26]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_28 : (Finset.range 28).sum summand = 240639944029655717930966294891275384579792869155614487697290356246397866975245796228 := by
  rw [Finset.sum_range_succ summand 27, pref_27]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_29 : (Finset.range 29).sum summand = 244185797667799304810397083076354924741975562329594702812638493493799579879586300804 := by
  rw [Finset.sum_range_succ summand 28, pref_28]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_30 : (Finset.range 30).sum summand = 244697065638372558591203826849951693716294443291670265383240827520789187848506082180 := by
  rw [Finset.sum_range_succ summand 29, pref_29]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_31 : (Finset.range 31).sum summand = 244741950617956493079505104766975278372476073444719423139782047517671677436998353796 := by
  rw [Finset.sum_range_succ summand 30, pref_30]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_32 : (Finset.range 32).sum summand = 244744329935871900363825334885583901290320790402649834769212196560138751977688564612 := by
  rw [Finset.sum_range_succ summand 31, pref_31]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_33 : (Finset.range 33).sum summand = 244744405303983766001281896654500954344420011287976667056926438770364676503007839653 := by
  rw [Finset.sum_range_succ summand 32, pref_32]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_34 : (Finset.range 34).sum summand = 244744406712615682722510959319856147078100563513090209537588714006113896047777429094 := by
  rw [Finset.sum_range_succ summand 33, pref_33]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_35 : (Finset.range 35).sum summand = 244744406727914008961452829207554733114000780087613524809315155532988464211967620710 := by
  rw [Finset.sum_range_succ summand 34, pref_34]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_36 : (Finset.range 36).sum summand = 244744406728008803475882944407413059739982907074522274538025884700878472288463763046 := by
  rw [Finset.sum_range_succ summand 35, pref_35]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_37 : (Finset.range 37).sum summand = 244744406728009131372107201563403451084848217007147757290839493378037398783837652582 := by
  rw [Finset.sum_range_succ summand 36, pref_36]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_38 : (Finset.range 38).sum summand = 244744406728009131988966598870428967547409178229950755719882293748451089607268783718 := by
  rw [Finset.sum_range_succ summand 37, pref_37]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_39 : (Finset.range 39).sum summand = 244744406728009131989578346199398247185218006684174221036531490325173332754528753254 := by
  rw [Finset.sum_range_succ summand 38, pref_38]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_40 : (Finset.range 40).sum summand = 244744406728009131989578654192188704923241527472718844072081883836005806990436095590 := by
  rw [Finset.sum_range_succ summand 39, pref_39]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_41 : (Finset.range 41).sum summand = 244744406728009131989578654267382257281087724621348859849190172506296537574966346406 := by
  rw [Finset.sum_range_succ summand 40, pref_40]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_42 : (Finset.range 42).sum summand = 244744406728009131989578654267390669925238496667713066171923501803361794963736264422 := by
  rw [Finset.sum_range_succ summand 41, pref_41]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_43 : (Finset.range 43).sum summand = 244744406728009131989578654267390670327007750538507827984563925586976781810282168038 := by
  rw [Finset.sum_range_succ summand 42, pref_42]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_44 : (Finset.range 44).sum summand = 244744406728009131989578654267390670327015228000343550676486867431796256364018958054 := by
  rw [Finset.sum_range_succ summand 43, pref_43]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_45 : (Finset.range 45).sum summand = 244744406728009131989578654267390670327015228048421468243270504960935502004912688870 := by
  rw [Finset.sum_range_succ summand 44, pref_44]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_46 : (Finset.range 46).sum summand = 244744406728009131989578654267390670327015228048421558710354464955812692773494038246 := by
  rw [Finset.sum_range_succ summand 45, pref_45]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_47 : (Finset.range 47).sum summand = 244744406728009131989578654267390670327015228048421558710393576372730246273917230822 := by
  rw [Finset.sum_range_succ summand 46, pref_46]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_48 : (Finset.range 48).sum summand = 244744406728009131989578654267390670327015228048421558710393576375375357449699040998 := by
  rw [Finset.sum_range_succ summand 47, pref_47]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_49 : (Finset.range 49).sum summand = 244744406728009131989578654267390670327015228048421558710393576375375357463540328199 := by
  rw [Finset.sum_range_succ summand 48, pref_48]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

private theorem pref_50 : (Finset.range 50).sum summand = 244744406728009131989578654267390670327015228048421558710393576375375357463540328200 := by
  rw [Finset.sum_range_succ summand 49, pref_49]
  norm_num [summand, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]

theorem target_bound : target_pred (244744406728009131989578654267390670327015228048421558710393576375375357463540328200) := by
  change (244744406728009131989578654267390670327015228048421558710393576375375357463540328200 : ℝ) ≤ (Finset.range 50).sum summand
  exact le_of_eq pref_50.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
