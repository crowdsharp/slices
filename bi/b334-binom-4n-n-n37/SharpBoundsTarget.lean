import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(4·37, 37) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 37) 37) : ℝ))

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_148_0 : Nat.choose 148 0 = 1 := Nat.choose_zero_right 148

private theorem choose_148_1 : Nat.choose 148 1 = 148 :=
  chooseStep 148 0 1 148 choose_148_0 (by decide +kernel)

private theorem choose_148_2 : Nat.choose 148 2 = 10878 :=
  chooseStep 148 1 148 10878 choose_148_1 (by decide +kernel)

private theorem choose_148_3 : Nat.choose 148 3 = 529396 :=
  chooseStep 148 2 10878 529396 choose_148_2 (by decide +kernel)

private theorem choose_148_4 : Nat.choose 148 4 = 19190605 :=
  chooseStep 148 3 529396 19190605 choose_148_3 (by decide +kernel)

private theorem choose_148_5 : Nat.choose 148 5 = 552689424 :=
  chooseStep 148 4 19190605 552689424 choose_148_4 (by decide +kernel)

private theorem choose_148_6 : Nat.choose 148 6 = 13172431272 :=
  chooseStep 148 5 552689424 13172431272 choose_148_5 (by decide +kernel)

private theorem choose_148_7 : Nat.choose 148 7 = 267212177232 :=
  chooseStep 148 6 13172431272 267212177232 choose_148_6 (by decide +kernel)

private theorem choose_148_8 : Nat.choose 148 8 = 4709614623714 :=
  chooseStep 148 7 267212177232 4709614623714 choose_148_7 (by decide +kernel)

private theorem choose_148_9 : Nat.choose 148 9 = 73260671924440 :=
  chooseStep 148 8 4709614623714 73260671924440 choose_148_8 (by decide +kernel)

private theorem choose_148_10 : Nat.choose 148 10 = 1018323339749716 :=
  chooseStep 148 9 73260671924440 1018323339749716 choose_148_9 (by decide +kernel)

private theorem choose_148_11 : Nat.choose 148 11 = 12775329171405528 :=
  chooseStep 148 10 1018323339749716 12775329171405528 choose_148_10 (by decide +kernel)

private theorem choose_148_12 : Nat.choose 148 12 = 145851674706879778 :=
  chooseStep 148 11 12775329171405528 145851674706879778 choose_148_11 (by decide +kernel)

private theorem choose_148_13 : Nat.choose 148 13 = 1525832904625819216 :=
  chooseStep 148 12 145851674706879778 1525832904625819216 choose_148_12 (by decide +kernel)

private theorem choose_148_14 : Nat.choose 148 14 = 14713388723177542440 :=
  chooseStep 148 13 1525832904625819216 14713388723177542440 choose_148_13 (by decide +kernel)

private theorem choose_148_15 : Nat.choose 148 15 = 131439605927052712464 :=
  chooseStep 148 14 14713388723177542440 131439605927052712464 choose_148_14 (by decide +kernel)

private theorem choose_148_16 : Nat.choose 148 16 = 1092591724268625672357 :=
  chooseStep 148 15 131439605927052712464 1092591724268625672357 choose_148_15 (by decide +kernel)

private theorem choose_148_17 : Nat.choose 148 17 = 8483653388438740514772 :=
  chooseStep 148 16 1092591724268625672357 8483653388438740514772 choose_148_16 (by decide +kernel)

private theorem choose_148_18 : Nat.choose 148 18 = 61742144104748611524174 :=
  chooseStep 148 17 8483653388438740514772 61742144104748611524174 choose_148_17 (by decide +kernel)

private theorem choose_148_19 : Nat.choose 148 19 = 422446249137753657796980 :=
  chooseStep 148 18 61742144104748611524174 422446249137753657796980 choose_148_18 (by decide +kernel)

private theorem choose_148_20 : Nat.choose 148 20 = 2724778306938511092790521 :=
  chooseStep 148 19 422446249137753657796980 2724778306938511092790521 choose_148_19 (by decide +kernel)

private theorem choose_148_21 : Nat.choose 148 21 = 16608172537529972375104128 :=
  chooseStep 148 20 2724778306938511092790521 16608172537529972375104128 choose_148_20 (by decide +kernel)

private theorem choose_148_22 : Nat.choose 148 22 = 95874450557559385983555648 :=
  chooseStep 148 21 16608172537529972375104128 95874450557559385983555648 choose_148_21 (by decide +kernel)

private theorem choose_148_23 : Nat.choose 148 23 = 525225250880542723214261376 :=
  chooseStep 148 22 95874450557559385983555648 525225250880542723214261376 choose_148_22 (by decide +kernel)

private theorem choose_148_24 : Nat.choose 148 24 = 2735548181669493350074278000 :=
  chooseStep 148 23 525225250880542723214261376 2735548181669493350074278000 choose_148_23 (by decide +kernel)

private theorem choose_148_25 : Nat.choose 148 25 = 13568318981080687016368418880 :=
  chooseStep 148 24 2735548181669493350074278000 13568318981080687016368418880 choose_148_24 (by decide +kernel)

private theorem choose_148_26 : Nat.choose 148 26 = 64188585948958634731281366240 :=
  chooseStep 148 25 13568318981080687016368418880 64188585948958634731281366240 choose_148_25 (by decide +kernel)

private theorem choose_148_27 : Nat.choose 148 27 = 290037314287887164341345432640 :=
  chooseStep 148 26 64188585948958634731281366240 290037314287887164341345432640 choose_148_26 (by decide +kernel)

private theorem choose_148_28 : Nat.choose 148 28 = 1253375536744083817332242762480 :=
  chooseStep 148 27 290037314287887164341345432640 1253375536744083817332242762480 choose_148_27 (by decide +kernel)

private theorem choose_148_29 : Nat.choose 148 29 = 5186381531354829588961004534400 :=
  chooseStep 148 28 1253375536744083817332242762480 5186381531354829588961004534400 choose_148_28 (by decide +kernel)

private theorem choose_148_30 : Nat.choose 148 30 = 20572646741040824036211984653120 :=
  chooseStep 148 29 5186381531354829588961004534400 20572646741040824036211984653120 choose_148_29 (by decide +kernel)

private theorem choose_148_31 : Nat.choose 148 31 = 78308784369123136653968199647360 :=
  chooseStep 148 30 20572646741040824036211984653120 78308784369123136653968199647360 choose_148_30 (by decide +kernel)

private theorem choose_148_32 : Nat.choose 148 32 = 286316492849606468391071229960660 :=
  chooseStep 148 31 78308784369123136653968199647360 286316492849606468391071229960660 choose_148_31 (by decide +kernel)

private theorem choose_148_33 : Nat.choose 148 33 = 1006445853653162131314068565922320 :=
  chooseStep 148 32 286316492849606468391071229960660 1006445853653162131314068565922320 choose_148_32 (by decide +kernel)

private theorem choose_148_34 : Nat.choose 148 34 = 3404155093238636620621114267090200 :=
  chooseStep 148 33 1006445853653162131314068565922320 3404155093238636620621114267090200 choose_148_33 (by decide +kernel)

private theorem choose_148_35 : Nat.choose 148 35 = 11087819446548702135737343612808080 :=
  chooseStep 148 34 3404155093238636620621114267090200 11087819446548702135737343612808080 choose_148_34 (by decide +kernel)

private theorem choose_148_36 : Nat.choose 148 36 = 34803433262777870592731106340203140 :=
  chooseStep 148 35 11087819446548702135737343612808080 34803433262777870592731106340203140 choose_148_35 (by decide +kernel)

private theorem choose_148_37 : Nat.choose 148 37 = 105350933119760040713131997570344640 :=
  chooseStep 148 36 34803433262777870592731106340203140 105350933119760040713131997570344640 choose_148_36 (by decide +kernel)

theorem target_bound : target_pred (105350933119760040713131997570344640 : ℝ) := by
  change (105350933119760040713131997570344640 : ℝ) ≤ (Nat.choose 148 37 : ℝ)
  rw [choose_148_37]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
