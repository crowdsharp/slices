import Pass90SmallPacked
import Pass90SmallEnergy
import Pass90SmallRowsData

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate43 Certificate44 Certificate68
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
private def fromRaw (I : Certificate90RotationPure.Box) : Box := ⟨I.lo,I.hi⟩
private def nodeEq (j : ℕ) := decide (fromRaw (Certificate90SmallPure.node j)=profileNode j)
private def tileEq (k : ℕ) := decide (fromRaw (Certificate90SmallPure.tile k).1=(phaseTile k).1 ∧
  fromRaw (Certificate90SmallPure.tile k).2=(phaseTile k).2)

private theorem nodeEqAt0 : checks nodeEq 0 32=true := by decide +kernel
private theorem nodeEqAt32 : checks nodeEq 32 32=true := by decide +kernel
private theorem nodeEqAt64 : checks nodeEq 64 32=true := by decide +kernel
private theorem nodeEqAt96 : checks nodeEq 96 32=true := by decide +kernel
private theorem nodeEqAt128 : checks nodeEq 128 32=true := by decide +kernel
private theorem nodeEqAt160 : checks nodeEq 160 32=true := by decide +kernel
private theorem nodeEqAt192 : checks nodeEq 192 32=true := by decide +kernel
private theorem nodeEqAt224 : checks nodeEq 224 32=true := by decide +kernel
private theorem nodeEqAt256 : checks nodeEq 256 32=true := by decide +kernel
private theorem nodeEqAt288 : checks nodeEq 288 32=true := by decide +kernel
private theorem nodeEqAt320 : checks nodeEq 320 32=true := by decide +kernel
private theorem nodeEqAt352 : checks nodeEq 352 32=true := by decide +kernel
private theorem nodeEqAt384 : checks nodeEq 384 17=true := by decide +kernel
private theorem nodeEq_all {j : ℕ} (hj : j<401) : nodeEq j=true := by
  by_cases h0 : j<32
  · exact checks_sound nodeEqAt0 (by omega) (by omega)
  by_cases h32 : j<64
  · exact checks_sound nodeEqAt32 (by omega) (by omega)
  by_cases h64 : j<96
  · exact checks_sound nodeEqAt64 (by omega) (by omega)
  by_cases h96 : j<128
  · exact checks_sound nodeEqAt96 (by omega) (by omega)
  by_cases h128 : j<160
  · exact checks_sound nodeEqAt128 (by omega) (by omega)
  by_cases h160 : j<192
  · exact checks_sound nodeEqAt160 (by omega) (by omega)
  by_cases h192 : j<224
  · exact checks_sound nodeEqAt192 (by omega) (by omega)
  by_cases h224 : j<256
  · exact checks_sound nodeEqAt224 (by omega) (by omega)
  by_cases h256 : j<288
  · exact checks_sound nodeEqAt256 (by omega) (by omega)
  by_cases h288 : j<320
  · exact checks_sound nodeEqAt288 (by omega) (by omega)
  by_cases h320 : j<352
  · exact checks_sound nodeEqAt320 (by omega) (by omega)
  by_cases h352 : j<384
  · exact checks_sound nodeEqAt352 (by omega) (by omega)
  exact checks_sound nodeEqAt384 (by omega) (by omega)
private theorem tileEqAt0 : checks tileEq 0 32=true := by decide +kernel
private theorem tileEqAt32 : checks tileEq 32 32=true := by decide +kernel
private theorem tileEqAt64 : checks tileEq 64 32=true := by decide +kernel
private theorem tileEqAt96 : checks tileEq 96 32=true := by decide +kernel
private theorem tileEqAt128 : checks tileEq 128 32=true := by decide +kernel
private theorem tileEqAt160 : checks tileEq 160 32=true := by decide +kernel
private theorem tileEqAt192 : checks tileEq 192 32=true := by decide +kernel
private theorem tileEqAt224 : checks tileEq 224 32=true := by decide +kernel
private theorem tileEqAt256 : checks tileEq 256 32=true := by decide +kernel
private theorem tileEqAt288 : checks tileEq 288 32=true := by decide +kernel
private theorem tileEqAt320 : checks tileEq 320 32=true := by decide +kernel
private theorem tileEqAt352 : checks tileEq 352 32=true := by decide +kernel
private theorem tileEqAt384 : checks tileEq 384 32=true := by decide +kernel
private theorem tileEqAt416 : checks tileEq 416 32=true := by decide +kernel
private theorem tileEqAt448 : checks tileEq 448 32=true := by decide +kernel
private theorem tileEqAt480 : checks tileEq 480 32=true := by decide +kernel
private theorem tileEqAt512 : checks tileEq 512 32=true := by decide +kernel
private theorem tileEqAt544 : checks tileEq 544 32=true := by decide +kernel
private theorem tileEqAt576 : checks tileEq 576 32=true := by decide +kernel
private theorem tileEqAt608 : checks tileEq 608 32=true := by decide +kernel
private theorem tileEqAt640 : checks tileEq 640 32=true := by decide +kernel
private theorem tileEqAt672 : checks tileEq 672 32=true := by decide +kernel
private theorem tileEqAt704 : checks tileEq 704 32=true := by decide +kernel
private theorem tileEqAt736 : checks tileEq 736 32=true := by decide +kernel
private theorem tileEqAt768 : checks tileEq 768 32=true := by decide +kernel
private theorem tileEqAt800 : checks tileEq 800 32=true := by decide +kernel
private theorem tileEqAt832 : checks tileEq 832 32=true := by decide +kernel
private theorem tileEqAt864 : checks tileEq 864 32=true := by decide +kernel
private theorem tileEqAt896 : checks tileEq 896 32=true := by decide +kernel
private theorem tileEqAt928 : checks tileEq 928 32=true := by decide +kernel
private theorem tileEqAt960 : checks tileEq 960 32=true := by decide +kernel
private theorem tileEqAt992 : checks tileEq 992 32=true := by decide +kernel
private theorem tileEqAt1024 : checks tileEq 1024 32=true := by decide +kernel
private theorem tileEqAt1056 : checks tileEq 1056 32=true := by decide +kernel
private theorem tileEqAt1088 : checks tileEq 1088 32=true := by decide +kernel
private theorem tileEqAt1120 : checks tileEq 1120 32=true := by decide +kernel
private theorem tileEqAt1152 : checks tileEq 1152 32=true := by decide +kernel
private theorem tileEqAt1184 : checks tileEq 1184 32=true := by decide +kernel
private theorem tileEqAt1216 : checks tileEq 1216 32=true := by decide +kernel
private theorem tileEqAt1248 : checks tileEq 1248 32=true := by decide +kernel
private theorem tileEqAt1280 : checks tileEq 1280 32=true := by decide +kernel
private theorem tileEqAt1312 : checks tileEq 1312 32=true := by decide +kernel
private theorem tileEqAt1344 : checks tileEq 1344 32=true := by decide +kernel
private theorem tileEqAt1376 : checks tileEq 1376 32=true := by decide +kernel
private theorem tileEqAt1408 : checks tileEq 1408 23=true := by decide +kernel
private theorem tileEq_all {j : ℕ} (hj : j<1431) : tileEq j=true := by
  by_cases h0 : j<32
  · exact checks_sound tileEqAt0 (by omega) (by omega)
  by_cases h32 : j<64
  · exact checks_sound tileEqAt32 (by omega) (by omega)
  by_cases h64 : j<96
  · exact checks_sound tileEqAt64 (by omega) (by omega)
  by_cases h96 : j<128
  · exact checks_sound tileEqAt96 (by omega) (by omega)
  by_cases h128 : j<160
  · exact checks_sound tileEqAt128 (by omega) (by omega)
  by_cases h160 : j<192
  · exact checks_sound tileEqAt160 (by omega) (by omega)
  by_cases h192 : j<224
  · exact checks_sound tileEqAt192 (by omega) (by omega)
  by_cases h224 : j<256
  · exact checks_sound tileEqAt224 (by omega) (by omega)
  by_cases h256 : j<288
  · exact checks_sound tileEqAt256 (by omega) (by omega)
  by_cases h288 : j<320
  · exact checks_sound tileEqAt288 (by omega) (by omega)
  by_cases h320 : j<352
  · exact checks_sound tileEqAt320 (by omega) (by omega)
  by_cases h352 : j<384
  · exact checks_sound tileEqAt352 (by omega) (by omega)
  by_cases h384 : j<416
  · exact checks_sound tileEqAt384 (by omega) (by omega)
  by_cases h416 : j<448
  · exact checks_sound tileEqAt416 (by omega) (by omega)
  by_cases h448 : j<480
  · exact checks_sound tileEqAt448 (by omega) (by omega)
  by_cases h480 : j<512
  · exact checks_sound tileEqAt480 (by omega) (by omega)
  by_cases h512 : j<544
  · exact checks_sound tileEqAt512 (by omega) (by omega)
  by_cases h544 : j<576
  · exact checks_sound tileEqAt544 (by omega) (by omega)
  by_cases h576 : j<608
  · exact checks_sound tileEqAt576 (by omega) (by omega)
  by_cases h608 : j<640
  · exact checks_sound tileEqAt608 (by omega) (by omega)
  by_cases h640 : j<672
  · exact checks_sound tileEqAt640 (by omega) (by omega)
  by_cases h672 : j<704
  · exact checks_sound tileEqAt672 (by omega) (by omega)
  by_cases h704 : j<736
  · exact checks_sound tileEqAt704 (by omega) (by omega)
  by_cases h736 : j<768
  · exact checks_sound tileEqAt736 (by omega) (by omega)
  by_cases h768 : j<800
  · exact checks_sound tileEqAt768 (by omega) (by omega)
  by_cases h800 : j<832
  · exact checks_sound tileEqAt800 (by omega) (by omega)
  by_cases h832 : j<864
  · exact checks_sound tileEqAt832 (by omega) (by omega)
  by_cases h864 : j<896
  · exact checks_sound tileEqAt864 (by omega) (by omega)
  by_cases h896 : j<928
  · exact checks_sound tileEqAt896 (by omega) (by omega)
  by_cases h928 : j<960
  · exact checks_sound tileEqAt928 (by omega) (by omega)
  by_cases h960 : j<992
  · exact checks_sound tileEqAt960 (by omega) (by omega)
  by_cases h992 : j<1024
  · exact checks_sound tileEqAt992 (by omega) (by omega)
  by_cases h1024 : j<1056
  · exact checks_sound tileEqAt1024 (by omega) (by omega)
  by_cases h1056 : j<1088
  · exact checks_sound tileEqAt1056 (by omega) (by omega)
  by_cases h1088 : j<1120
  · exact checks_sound tileEqAt1088 (by omega) (by omega)
  by_cases h1120 : j<1152
  · exact checks_sound tileEqAt1120 (by omega) (by omega)
  by_cases h1152 : j<1184
  · exact checks_sound tileEqAt1152 (by omega) (by omega)
  by_cases h1184 : j<1216
  · exact checks_sound tileEqAt1184 (by omega) (by omega)
  by_cases h1216 : j<1248
  · exact checks_sound tileEqAt1216 (by omega) (by omega)
  by_cases h1248 : j<1280
  · exact checks_sound tileEqAt1248 (by omega) (by omega)
  by_cases h1280 : j<1312
  · exact checks_sound tileEqAt1280 (by omega) (by omega)
  by_cases h1312 : j<1344
  · exact checks_sound tileEqAt1312 (by omega) (by omega)
  by_cases h1344 : j<1376
  · exact checks_sound tileEqAt1344 (by omega) (by omega)
  by_cases h1376 : j<1408
  · exact checks_sound tileEqAt1376 (by omega) (by omega)
  exact checks_sound tileEqAt1408 (by omega) (by omega)

private theorem same_score {i j : ℕ} (hi : i<186) (hj : j<400) : Certificate90SmallPure.score i j=score i j := by
  have hj0 := of_decide_eq_true (show decide (fromRaw (Certificate90SmallPure.node j)=profileNode j)=true from nodeEq_all (by omega))
  have hj1 := of_decide_eq_true (show decide (fromRaw (Certificate90SmallPure.node (j+1))=profileNode (j+1))=true from nodeEq_all (by omega))
  have hn := (Bool.and_eq_true_iff.mp (allRows hi)).1
  have ht := (Bool.and_eq_true_iff.mp (checks_sound hn (by omega : 0≤j) (by omega : j<0+400))).1
  have hk : tileIndex i j < 1431 := of_decide_eq_true ht
  have hpair : fromRaw (Certificate90SmallPure.tile (tileIndex i j)).1=(phaseTile (tileIndex i j)).1 ∧
      fromRaw (Certificate90SmallPure.tile (tileIndex i j)).2=(phaseTile (tileIndex i j)).2 := of_decide_eq_true (tileEq_all hk)
  have ha : fromRaw (Certificate90SmallPure.amplitude i j)=amplitudeBox i j := by
    dsimp only [amplitudeBox,profileCell]
    rw [← hj1,← hj0,← hpair.1,← hpair.2]
    rfl
  unfold Certificate90SmallPure.score score radius
  rw [← ha]
  simp only [Nat.cast_pow,Nat.cast_max,Int.natCast_natAbs,fromRaw]

private theorem same_total {i : ℕ} (hi : i<186) (n : ℕ) (hn : n≤400) :
    Certificate90SmallPure.sum i n=totalScore i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Certificate90SmallPure.sum,totalScore,ih (by omega),same_score hi (by omega)]

theorem packed_row_sound {i : ℕ} (hi : i<186) (h : Certificate90SmallPure.strongRow i=true) : sharpRow i=true := by
  apply decide_eq_true
  have hh := of_decide_eq_true h
  change 2*Certificate90SmallPure.sum i 400 ≤ _ at hh
  rw [same_total hi _ (by omega)] at hh
  exact hh

theorem raw_checks_eq (a n : ℕ) : Certificate90SmallPure.rows a n=checks Certificate90SmallPure.strongRow a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Certificate90SmallPure.rows,checks,ih]
end TwinBrunSieve.Certificate90Vaaler
