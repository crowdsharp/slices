import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b404-beta2-alt-n34/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Beta β(2) Partial Sums (n = 34) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 34, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2))

private noncomputable def betaTerm (j : ℕ) : ℝ := ((-1 : ℝ)^j) / (((2*j+1) : ℝ)^2)

private theorem beta_eval_0 : (Finset.range 0).sum betaTerm = 0 := by rw [Finset.range_zero, Finset.sum_empty]

private theorem beta_eval_1 : (Finset.range 1).sum betaTerm = 1 := by
  rw [Finset.sum_range_succ betaTerm 0, beta_eval_0]
  norm_num [betaTerm]

private theorem beta_eval_2 : (Finset.range 2).sum betaTerm = 8/9 := by
  rw [Finset.sum_range_succ betaTerm 1, beta_eval_1]
  norm_num [betaTerm]

private theorem beta_eval_3 : (Finset.range 3).sum betaTerm = 209/225 := by
  rw [Finset.sum_range_succ betaTerm 2, beta_eval_2]
  norm_num [betaTerm]

private theorem beta_eval_4 : (Finset.range 4).sum betaTerm = 10016/11025 := by
  rw [Finset.sum_range_succ betaTerm 3, beta_eval_3]
  norm_num [betaTerm]

private theorem beta_eval_5 : (Finset.range 5).sum betaTerm = 91369/99225 := by
  rw [Finset.sum_range_succ betaTerm 4, beta_eval_4]
  norm_num [betaTerm]

private theorem beta_eval_6 : (Finset.range 6).sum betaTerm = 10956424/12006225 := by
  rw [Finset.sum_range_succ betaTerm 5, beta_eval_5]
  norm_num [betaTerm]

private theorem beta_eval_7 : (Finset.range 7).sum betaTerm = 1863641881/2029052025 := by
  rw [Finset.sum_range_succ betaTerm 6, beta_eval_6]
  norm_num [betaTerm]

private theorem beta_eval_8 : (Finset.range 8).sum betaTerm = 1854623872/2029052025 := by
  rw [Finset.sum_range_succ betaTerm 7, beta_eval_7]
  norm_num [betaTerm]

private theorem beta_eval_9 : (Finset.range 9).sum betaTerm = 538015351033/586396035225 := by
  rw [Finset.sum_range_succ betaTerm 8, beta_eval_8]
  norm_num [betaTerm]

private theorem beta_eval_10 : (Finset.range 10).sum betaTerm = 193637145687688/211688968716225 := by
  rw [Finset.sum_range_succ betaTerm 9, beta_eval_9]
  norm_num [betaTerm]

private theorem beta_eval_11 : (Finset.range 11).sum betaTerm = 194117166024913/211688968716225 := by
  rw [Finset.sum_range_succ betaTerm 10, beta_eval_10]
  norm_num [betaTerm]

private theorem beta_eval_12 : (Finset.range 12).sum betaTerm = 102476291858462752/111983464450883025 := by
  rw [Finset.sum_range_succ betaTerm 11, beta_eval_11]
  norm_num [betaTerm]

private theorem beta_eval_13 : (Finset.range 13).sum betaTerm = 2566386635039604121/2799586611272075625 := by
  rw [Finset.sum_range_succ betaTerm 12, beta_eval_12]
  norm_num [betaTerm]

private theorem beta_eval_14 : (Finset.range 14).sum betaTerm = 23062916917686411464/25196279501448680625 := by
  rw [Finset.sum_range_succ betaTerm 13, beta_eval_13]
  norm_num [betaTerm]

private theorem beta_eval_15 : (Finset.range 15).sum betaTerm = 19421109407275720721849/21190071060718340405625 := by
  rw [Finset.sum_range_succ betaTerm 14, beta_eval_14]
  norm_num [betaTerm]

private theorem beta_eval_16 : (Finset.range 16).sum betaTerm = 18642496069331249273291264/20363658289350325129805625 := by
  rw [Finset.sum_range_succ betaTerm 15, beta_eval_15]
  norm_num [betaTerm]

private theorem beta_eval_17 : (Finset.range 17).sum betaTerm = 18661195480065271610416889/20363658289350325129805625 := by
  rw [Finset.sum_range_succ betaTerm 16, beta_eval_16]
  norm_num [betaTerm]

private theorem beta_eval_18 : (Finset.range 18).sum betaTerm = 18644572085543352977657864/20363658289350325129805625 := by
  rw [Finset.sum_range_succ betaTerm 17, beta_eval_17]
  norm_num [betaTerm]

private theorem beta_eval_19 : (Finset.range 19).sum betaTerm = 25544782843398200551543421441/27877848198120595102703900625 := by
  rw [Finset.sum_range_succ betaTerm 18, beta_eval_18]
  norm_num [betaTerm]

private theorem beta_eval_20 : (Finset.range 20).sum betaTerm = 25526454212104235663244470816/27877848198120595102703900625 := by
  rw [Finset.sum_range_succ betaTerm 19, beta_eval_19]
  norm_num [betaTerm]

private theorem beta_eval_21 : (Finset.range 21).sum betaTerm = 42937847378745340745016659342321/46862662821040720367645256950625 := by
  rw [Finset.sum_range_succ betaTerm 20, beta_eval_20]
  norm_num [betaTerm]

private theorem beta_eval_22 : (Finset.range 22).sum betaTerm = 79345217140479094317168157867000904/86649063556104291959776080101705625 := by
  rw [Finset.sum_range_succ betaTerm 21, beta_eval_21]
  norm_num [betaTerm]

private theorem beta_eval_23 : (Finset.range 23).sum betaTerm = 79388006801494454461345825067051129/86649063556104291959776080101705625 := by
  rw [Finset.sum_range_succ betaTerm 22, beta_eval_22]
  norm_num [betaTerm]

private theorem beta_eval_24 : (Finset.range 24).sum betaTerm = 175281457960945145613153151493014238336/191407781395434380939145360944667725625 := by
  rw [Finset.sum_range_succ betaTerm 23, beta_eval_23]
  norm_num [betaTerm]

private theorem beta_eval_25 : (Finset.range 25).sum betaTerm = 8592697721339280183635099226442282734089/9378981288376284666018122686288718555625 := by
  rw [Finset.sum_range_succ betaTerm 24, beta_eval_24]
  norm_num [betaTerm]

private theorem beta_eval_26 : (Finset.range 26).sum betaTerm = 8589091807733599182225634358050783803464/9378981288376284666018122686288718555625 := by
  rw [Finset.sum_range_succ betaTerm 25, beta_eval_25]
  norm_num [betaTerm]

private theorem beta_eval_27 : (Finset.range 27).sum betaTerm = 24136137869212056387537825034450940422486001/26345558439048983626844906625785010422750625 := by
  rw [Finset.sum_range_succ betaTerm 26, beta_eval_26]
  norm_num [betaTerm]

private theorem beta_eval_28 : (Finset.range 28).sum betaTerm = 2193402599426819581928627372579663704510816/2395050767186271238804082420525910038431875 := by
  rw [Finset.sum_range_succ betaTerm 27, beta_eval_27]
  norm_num [betaTerm]

private theorem beta_eval_29 : (Finset.range 29).sum betaTerm = 2194139764944574666951343310536119817172691/2395050767186271238804082420525910038431875 := by
  rw [Finset.sum_range_succ betaTerm 28, beta_eval_28]
  norm_num [betaTerm]

private theorem beta_eval_30 : (Finset.range 30).sum betaTerm = 7635405471004878144418821981555707173539705496/8337171720575410182277010905850692843781356875 := by
  rw [Finset.sum_range_succ betaTerm 29, beta_eval_29]
  norm_num [betaTerm]

private theorem beta_eval_31 : (Finset.range 31).sum betaTerm = 28419680929329726985564713604274637085585025507491/31022615972261101288252757580670428071710428931875 := by
  rw [Finset.sum_range_succ betaTerm 30, beta_eval_30]
  norm_num [betaTerm]

private theorem beta_eval_32 : (Finset.range 32).sum betaTerm = 28411864699555914664756385874977416015272173295616/31022615972261101288252757580670428071710428931875 := by
  rw [Finset.sum_range_succ betaTerm 31, beta_eval_31]
  norm_num [betaTerm]

private theorem beta_eval_33 : (Finset.range 33).sum betaTerm = 28419207330555266404706268184463965229016956829091/31022615972261101288252757580670428071710428931875 := by
  rw [Finset.sum_range_succ betaTerm 32, beta_eval_32]
  norm_num [betaTerm]

private theorem beta_eval_34 : (Finset.range 34).sum betaTerm = 127542799090890329789438185122478069484985408776857624/139260523099480083682966628779629551613908115475186875 := by
  rw [Finset.sum_range_succ betaTerm 33, beta_eval_33]
  norm_num [betaTerm]

theorem target_bound : target_pred (127542799090890329789438185122478069484985408776857624/139260523099480083682966628779629551613908115475186875) := by
  change (127542799090890329789438185122478069484985408776857624/139260523099480083682966628779629551613908115475186875 : ℝ) ≤ (Finset.range 34).sum betaTerm
  exact le_of_eq beta_eval_34.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
