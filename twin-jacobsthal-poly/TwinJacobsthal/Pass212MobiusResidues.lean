import TwinJacobsthal.Pass168Step

namespace TwinJacobsthal.Pass212
open Pass168
open scoped BigOperators
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private noncomputable def remainderSum (D : Finset ℕ) (u : ℕ) : ℚ :=
  ∑ d ∈ D, -(mobius154 d:ℚ)*((u%d:ℕ):ℚ)/d

private noncomputable def score (D : Finset ℕ) (L u : ℕ) : ℤ :=
  ∑ d ∈ D, -mobius154 d*((L/d:ℕ):ℤ)*((u%d:ℕ):ℤ)

private structure RemainderBounds (D : Finset ℕ) (lo hi : ℚ) : Prop where
  bound : ∀ u : ℕ, lo≤remainderSum D u ∧ remainderSum D u≤hi

private def checkScores (D : Finset ℕ) (L : ℕ) (l h : ℤ) (a n : ℕ) : Bool :=
  (List.range n).all (fun i => decide (l≤score D L (a+i) ∧ score D L (a+i)≤h))

private structure ScoreRange (D : Finset ℕ) (L : ℕ) (l h : ℤ) (a n : ℕ) : Prop where
  bound : ∀ t : ℕ, a≤t → t<a+n → l≤score D L t ∧ score D L t≤h

private theorem scores_of_check {D L l h a n} (hc : checkScores D L l h a n=true) :
    ScoreRange D L l h a n := by
  constructor
  intro t ha hb
  have ht := List.all_eq_true.mp hc (t-a) (List.mem_range.mpr (by omega))
  rw [show a+(t-a)=t by omega] at ht
  exact of_decide_eq_true ht

private theorem join_scores {D L l h a n m}
    (x : ScoreRange D L l h a n) (y : ScoreRange D L l h (a+n) m) :
    ScoreRange D L l h a (n+m) := by
  constructor
  intro t ha hb
  by_cases ht : t<a+n
  · exact x.bound t ha ht
  · exact y.bound t (by omega) (by omega)

private theorem scores_on_period {D L l h} (hh : ScoreRange D L l h 0 L) (t : Fin L) :
    l≤score D L t ∧ score D L t≤h :=
  hh.bound t (Nat.zero_le _) (by simpa using t.isLt)

/-- Each checked group repeats with its common divisor period. -/
private theorem bound_of_period {D : Finset ℕ} {L : ℕ} {l h : ℤ} (hL : 0<L)
    (hDiv : ∀ d ∈ D, 0<d ∧ d∣L)
    (hBound : ∀ t : Fin L, l≤score D L t ∧ score D L t≤h) :
    RemainderBounds D ((l:ℚ)/L) ((h:ℚ)/L) := by
  have hLq : (0:ℚ)<L := by exact_mod_cast hL
  constructor
  intro u
  have hs : ((score D L (u%L):ℤ):ℚ)/L=remainderSum D u := by
    unfold score remainderSum
    rw [Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hd0,hdL⟩ := hDiv d hd
    have hdq : (0:ℚ)<d := by exact_mod_cast hd0
    have hEq : ((L/d:ℕ):ℚ)*(d:ℚ)=L := by exact_mod_cast Nat.div_mul_cancel hdL
    have hFrac : ((L/d:ℕ):ℚ)/(L:ℚ)=1/(d:ℚ) := by
      field_simp [hLq.ne',hdq.ne']
      linarith only [hEq]
    rw [Nat.mod_mod_of_dvd u hdL]
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast]
    calc
      _ = (-(mobius154 d:ℚ)*((u%d:ℕ):ℚ))*(((L/d:ℕ):ℚ)/(L:ℚ)) := by ring
      _ = _ := by rw [hFrac]; ring
  obtain ⟨ha,hb⟩ := hBound ⟨u%L,Nat.mod_lt _ hL⟩
  rw [← hs]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast ha) hLq.le,
    div_le_div_of_nonneg_right (by exact_mod_cast hb) hLq.le⟩

private theorem join_bounds {A B : Finset ℕ} {l h l' h' : ℚ} (hd : Disjoint A B)
    (hA : RemainderBounds A l h) (hB : RemainderBounds B l' h') :
    RemainderBounds (A∪B) (l+l') (h+h') := by
  constructor
  intro u
  unfold remainderSum
  rw [Finset.sum_union hd]
  exact ⟨add_le_add (hA.bound u).1 (hB.bound u).1,add_le_add (hA.bound u).2 (hB.bound u).2⟩

private noncomputable def divisors_00 : Finset ℕ := {2, 3, 5, 6, 7, 10, 13, 14, 15, 21, 26, 30, 39, 42, 65, 78, 91, 130}

private theorem periodic_bound_00 :
    RemainderBounds divisors_00 (-7512/2730) (5361/2730) :=
  bound_of_period (L:=2730) (l:=-7512) (h:=5361) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (join_scores (join_scores (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=96) (n:=96) (by decide +kernel))
      (scores_of_check (a:=192) (n:=96) (by decide +kernel))))
      (join_scores (join_scores (scores_of_check (a:=288) (n:=96) (by decide +kernel))
      (scores_of_check (a:=384) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=480) (n:=96) (by decide +kernel))
      (scores_of_check (a:=576) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=672) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=768) (n:=96) (by decide +kernel))
      (scores_of_check (a:=864) (n:=96) (by decide +kernel))))
      (join_scores (join_scores (scores_of_check (a:=960) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1056) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=1152) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1248) (n:=96) (by decide +kernel))))))
      (join_scores (join_scores (join_scores (scores_of_check (a:=1344) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1440) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1536) (n:=96) (by decide +kernel))))
      (join_scores (join_scores (scores_of_check (a:=1632) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1728) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=1824) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1920) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (join_scores (scores_of_check (a:=2016) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2112) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=2208) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2304) (n:=96) (by decide +kernel))))
      (join_scores (join_scores (scores_of_check (a:=2400) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2496) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=2592) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2688) (n:=42) (by decide +kernel))))))))

private noncomputable def divisors_01 : Finset ℕ := {11, 22, 33, 35, 55, 66, 70, 77, 105, 110, 154}

private theorem periodic_bound_01 :
    RemainderBounds divisors_01 (-2431/2310) (4718/2310) :=
  bound_of_period (L:=2310) (l:=-2431) (h:=4718) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (join_scores (join_scores (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=96) (n:=96) (by decide +kernel))
      (scores_of_check (a:=192) (n:=96) (by decide +kernel))))
      (join_scores (scores_of_check (a:=288) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=384) (n:=96) (by decide +kernel))
      (scores_of_check (a:=480) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=576) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=672) (n:=96) (by decide +kernel))
      (scores_of_check (a:=768) (n:=96) (by decide +kernel))))
      (join_scores (scores_of_check (a:=864) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=960) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1056) (n:=96) (by decide +kernel))))))
      (join_scores (join_scores (join_scores (scores_of_check (a:=1152) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1248) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1344) (n:=96) (by decide +kernel))))
      (join_scores (scores_of_check (a:=1440) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1536) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1632) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=1728) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1824) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1920) (n:=96) (by decide +kernel))))
      (join_scores (join_scores (scores_of_check (a:=2016) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2112) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=2208) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2304) (n:=6) (by decide +kernel))))))))

private noncomputable def divisors_02 : Finset ℕ := {17, 34, 51, 85, 102, 119}

private theorem periodic_bound_02 :
    RemainderBounds divisors_02 (-8328/3570) (1190/3570) :=
  bound_of_period (L:=3570) (l:=-8328) (h:=1190) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (join_scores (join_scores (join_scores (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=192) (n:=96) (by decide +kernel))
      (scores_of_check (a:=288) (n:=96) (by decide +kernel))))
      (join_scores (join_scores (scores_of_check (a:=384) (n:=96) (by decide +kernel))
      (scores_of_check (a:=480) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=576) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=672) (n:=96) (by decide +kernel))
      (scores_of_check (a:=768) (n:=96) (by decide +kernel))))))
      (join_scores (join_scores (join_scores (scores_of_check (a:=864) (n:=96) (by decide +kernel))
      (scores_of_check (a:=960) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=1056) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1152) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1248) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=1344) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1440) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=1536) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1632) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1728) (n:=96) (by decide +kernel)))))))
      (join_scores (join_scores (join_scores (join_scores (scores_of_check (a:=1824) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1920) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=2016) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2112) (n:=96) (by decide +kernel))))
      (join_scores (join_scores (scores_of_check (a:=2208) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2304) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=2400) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=2496) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2592) (n:=96) (by decide +kernel))))))
      (join_scores (join_scores (join_scores (scores_of_check (a:=2688) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2784) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=2880) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=2976) (n:=96) (by decide +kernel))
      (scores_of_check (a:=3072) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=3168) (n:=96) (by decide +kernel))
      (scores_of_check (a:=3264) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=3360) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=3456) (n:=96) (by decide +kernel))
      (scores_of_check (a:=3552) (n:=18) (by decide +kernel)))))))))

private noncomputable def divisors_03 : Finset ℕ := {19, 38, 57, 95, 114, 133}

private theorem periodic_bound_03 :
    RemainderBounds divisors_03 (-9308/3990) (1330/3990) :=
  bound_of_period (L:=3990) (l:=-9308) (h:=1330) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (join_scores (join_scores (join_scores (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=192) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=288) (n:=96) (by decide +kernel))
      (scores_of_check (a:=384) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=480) (n:=96) (by decide +kernel))
      (scores_of_check (a:=576) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=672) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=768) (n:=96) (by decide +kernel))
      (scores_of_check (a:=864) (n:=96) (by decide +kernel))))))
      (join_scores (join_scores (join_scores (scores_of_check (a:=960) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1056) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=1152) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1248) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1344) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=1440) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1536) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1632) (n:=96) (by decide +kernel))))
      (join_scores (scores_of_check (a:=1728) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=1824) (n:=96) (by decide +kernel))
      (scores_of_check (a:=1920) (n:=96) (by decide +kernel)))))))
      (join_scores (join_scores (join_scores (join_scores (scores_of_check (a:=2016) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2112) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=2208) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=2304) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2400) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=2496) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2592) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=2688) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=2784) (n:=96) (by decide +kernel))
      (scores_of_check (a:=2880) (n:=96) (by decide +kernel))))))
      (join_scores (join_scores (join_scores (scores_of_check (a:=2976) (n:=96) (by decide +kernel))
      (scores_of_check (a:=3072) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=3168) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=3264) (n:=96) (by decide +kernel))
      (scores_of_check (a:=3360) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=3456) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=3552) (n:=96) (by decide +kernel))
      (scores_of_check (a:=3648) (n:=96) (by decide +kernel))))
      (join_scores (scores_of_check (a:=3744) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=3840) (n:=96) (by decide +kernel))
      (scores_of_check (a:=3936) (n:=54) (by decide +kernel)))))))))

private noncomputable def divisors_04 : Finset ℕ := {23, 46, 69, 115, 138}

private theorem periodic_bound_04 :
    RemainderBounds divisors_04 (-1012/690) (318/690) :=
  bound_of_period (L:=690) (l:=-1012) (h:=318) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (join_scores (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=192) (n:=96) (by decide +kernel))
      (scores_of_check (a:=288) (n:=96) (by decide +kernel))))
      (join_scores (join_scores (scores_of_check (a:=384) (n:=96) (by decide +kernel))
      (scores_of_check (a:=480) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=576) (n:=96) (by decide +kernel))
      (scores_of_check (a:=672) (n:=18) (by decide +kernel))))))

private noncomputable def divisors_05 : Finset ℕ := {29, 58, 87, 145}

private theorem periodic_bound_05 :
    RemainderBounds divisors_05 (-1739/870) (0/870) :=
  bound_of_period (L:=870) (l:=-1739) (h:=0) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (join_scores (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=192) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=288) (n:=96) (by decide +kernel))
      (scores_of_check (a:=384) (n:=96) (by decide +kernel)))))
      (join_scores (join_scores (scores_of_check (a:=480) (n:=96) (by decide +kernel))
      (scores_of_check (a:=576) (n:=96) (by decide +kernel)))
      (join_scores (scores_of_check (a:=672) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=768) (n:=96) (by decide +kernel))
      (scores_of_check (a:=864) (n:=6) (by decide +kernel)))))))

private noncomputable def divisors_06 : Finset ℕ := {31, 62, 93}

private theorem periodic_bound_06 :
    RemainderBounds divisors_06 (-217/186) (30/186) :=
  bound_of_period (L:=186) (l:=-217) (h:=30) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=90) (by decide +kernel))))

private noncomputable def divisors_07 : Finset ℕ := {37, 74, 111}

private theorem periodic_bound_07 :
    RemainderBounds divisors_07 (-259/222) (36/222) :=
  bound_of_period (L:=222) (l:=-259) (h:=36) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=96) (n:=96) (by decide +kernel))
      (scores_of_check (a:=192) (n:=30) (by decide +kernel)))))

private noncomputable def divisors_08 : Finset ℕ := {41, 82, 123}

private theorem periodic_bound_08 :
    RemainderBounds divisors_08 (-287/246) (40/246) :=
  bound_of_period (L:=246) (l:=-287) (h:=40) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=96) (n:=96) (by decide +kernel))
      (scores_of_check (a:=192) (n:=54) (by decide +kernel)))))

private noncomputable def divisors_09 : Finset ℕ := {43, 86, 129}

private theorem periodic_bound_09 :
    RemainderBounds divisors_09 (-301/258) (42/258) :=
  bound_of_period (L:=258) (l:=-301) (h:=42) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=96) (n:=96) (by decide +kernel))
      (scores_of_check (a:=192) (n:=66) (by decide +kernel)))))

private noncomputable def divisors_10 : Finset ℕ := {47, 94, 141}

private theorem periodic_bound_10 :
    RemainderBounds divisors_10 (-329/282) (46/282) :=
  bound_of_period (L:=282) (l:=-329) (h:=46) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (join_scores (scores_of_check (a:=96) (n:=96) (by decide +kernel))
      (scores_of_check (a:=192) (n:=90) (by decide +kernel)))))

private noncomputable def divisors_11 : Finset ℕ := {53, 106}

private theorem periodic_bound_11 :
    RemainderBounds divisors_11 (-53/106) (52/106) :=
  bound_of_period (L:=106) (l:=-53) (h:=52) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=10) (by decide +kernel))))

private noncomputable def divisors_12 : Finset ℕ := {59, 118}

private theorem periodic_bound_12 :
    RemainderBounds divisors_12 (-59/118) (58/118) :=
  bound_of_period (L:=118) (l:=-59) (h:=58) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=22) (by decide +kernel))))

private noncomputable def divisors_13 : Finset ℕ := {61, 122}

private theorem periodic_bound_13 :
    RemainderBounds divisors_13 (-61/122) (60/122) :=
  bound_of_period (L:=122) (l:=-61) (h:=60) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=26) (by decide +kernel))))

private noncomputable def divisors_14 : Finset ℕ := {67, 134}

private theorem periodic_bound_14 :
    RemainderBounds divisors_14 (-67/134) (66/134) :=
  bound_of_period (L:=134) (l:=-67) (h:=66) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=38) (by decide +kernel))))

private noncomputable def divisors_15 : Finset ℕ := {71, 142}

private theorem periodic_bound_15 :
    RemainderBounds divisors_15 (-71/142) (70/142) :=
  bound_of_period (L:=142) (l:=-71) (h:=70) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=46) (by decide +kernel))))

private noncomputable def divisors_16 : Finset ℕ := {73, 146}

private theorem periodic_bound_16 :
    RemainderBounds divisors_16 (-73/146) (72/146) :=
  bound_of_period (L:=146) (l:=-73) (h:=72) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=50) (by decide +kernel))))

private noncomputable def divisors_17 : Finset ℕ := {79}

private theorem periodic_bound_17 :
    RemainderBounds divisors_17 (0/79) (78/79) :=
  bound_of_period (L:=79) (l:=0) (h:=78) (by decide)
    (by decide +kernel)
    (scores_on_period (scores_of_check (a:=0) (n:=79) (by decide +kernel)))

private noncomputable def divisors_18 : Finset ℕ := {83}

private theorem periodic_bound_18 :
    RemainderBounds divisors_18 (0/83) (82/83) :=
  bound_of_period (L:=83) (l:=0) (h:=82) (by decide)
    (by decide +kernel)
    (scores_on_period (scores_of_check (a:=0) (n:=83) (by decide +kernel)))

private noncomputable def divisors_19 : Finset ℕ := {89}

private theorem periodic_bound_19 :
    RemainderBounds divisors_19 (0/89) (88/89) :=
  bound_of_period (L:=89) (l:=0) (h:=88) (by decide)
    (by decide +kernel)
    (scores_on_period (scores_of_check (a:=0) (n:=89) (by decide +kernel)))

private noncomputable def divisors_20 : Finset ℕ := {97}

private theorem periodic_bound_20 :
    RemainderBounds divisors_20 (0/97) (96/97) :=
  bound_of_period (L:=97) (l:=0) (h:=96) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=1) (by decide +kernel))))

private noncomputable def divisors_21 : Finset ℕ := {101}

private theorem periodic_bound_21 :
    RemainderBounds divisors_21 (0/101) (100/101) :=
  bound_of_period (L:=101) (l:=0) (h:=100) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=5) (by decide +kernel))))

private noncomputable def divisors_22 : Finset ℕ := {103}

private theorem periodic_bound_22 :
    RemainderBounds divisors_22 (0/103) (102/103) :=
  bound_of_period (L:=103) (l:=0) (h:=102) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=7) (by decide +kernel))))

private noncomputable def divisors_23 : Finset ℕ := {107}

private theorem periodic_bound_23 :
    RemainderBounds divisors_23 (0/107) (106/107) :=
  bound_of_period (L:=107) (l:=0) (h:=106) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=11) (by decide +kernel))))

private noncomputable def divisors_24 : Finset ℕ := {109}

private theorem periodic_bound_24 :
    RemainderBounds divisors_24 (0/109) (108/109) :=
  bound_of_period (L:=109) (l:=0) (h:=108) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=13) (by decide +kernel))))

private noncomputable def divisors_25 : Finset ℕ := {113}

private theorem periodic_bound_25 :
    RemainderBounds divisors_25 (0/113) (112/113) :=
  bound_of_period (L:=113) (l:=0) (h:=112) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=17) (by decide +kernel))))

private noncomputable def divisors_26 : Finset ℕ := {127}

private theorem periodic_bound_26 :
    RemainderBounds divisors_26 (0/127) (126/127) :=
  bound_of_period (L:=127) (l:=0) (h:=126) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=31) (by decide +kernel))))

private noncomputable def divisors_27 : Finset ℕ := {131}

private theorem periodic_bound_27 :
    RemainderBounds divisors_27 (0/131) (130/131) :=
  bound_of_period (L:=131) (l:=0) (h:=130) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=35) (by decide +kernel))))

private noncomputable def divisors_28 : Finset ℕ := {137}

private theorem periodic_bound_28 :
    RemainderBounds divisors_28 (0/137) (136/137) :=
  bound_of_period (L:=137) (l:=0) (h:=136) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=41) (by decide +kernel))))

private noncomputable def divisors_29 : Finset ℕ := {139}

private theorem periodic_bound_29 :
    RemainderBounds divisors_29 (0/139) (138/139) :=
  bound_of_period (L:=139) (l:=0) (h:=138) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=43) (by decide +kernel))))

private noncomputable def divisors_30 : Finset ℕ := {143}

private theorem periodic_bound_30 :
    RemainderBounds divisors_30 (-142/143) (0/143) :=
  bound_of_period (L:=143) (l:=-142) (h:=0) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=47) (by decide +kernel))))

private noncomputable def divisors_31 : Finset ℕ := {149}

private theorem periodic_bound_31 :
    RemainderBounds divisors_31 (0/149) (148/149) :=
  bound_of_period (L:=149) (l:=0) (h:=148) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=53) (by decide +kernel))))

private noncomputable def divisors_32 : Finset ℕ := {151}

private theorem periodic_bound_32 :
    RemainderBounds divisors_32 (0/151) (150/151) :=
  bound_of_period (L:=151) (l:=0) (h:=150) (by decide)
    (by decide +kernel)
    (scores_on_period (join_scores (scores_of_check (a:=0) (n:=96) (by decide +kernel))
      (scores_of_check (a:=96) (n:=55) (by decide +kernel))))

private noncomputable def allDivisors : Finset ℕ :=
  (((((divisors_00 ∪ divisors_01) ∪ (divisors_02 ∪ divisors_03)) ∪ ((divisors_04 ∪ divisors_05) ∪ (divisors_06 ∪ divisors_07))) ∪ (((divisors_08 ∪ divisors_09) ∪ (divisors_10 ∪ divisors_11)) ∪ ((divisors_12 ∪ divisors_13) ∪ (divisors_14 ∪ divisors_15)))) ∪ ((((divisors_16 ∪ divisors_17) ∪ (divisors_18 ∪ divisors_19)) ∪ ((divisors_20 ∪ divisors_21) ∪ (divisors_22 ∪ divisors_23))) ∪ (((divisors_24 ∪ divisors_25) ∪ (divisors_26 ∪ divisors_27)) ∪ ((divisors_28 ∪ divisors_29) ∪ (divisors_30 ∪ (divisors_31 ∪ divisors_32))))))

private theorem all_divisor_bounds : RemainderBounds allDivisors
    (-6121312081/281291010:ℚ) (571576907101570396675824768333800221810398277981881785821/24054610333279724279800388195686132310311216329919562730:ℚ) := by
  convert (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) periodic_bound_00
    periodic_bound_01)
    (join_bounds (by decide +kernel) periodic_bound_02
    periodic_bound_03))
    (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) periodic_bound_04
    periodic_bound_05)
    (join_bounds (by decide +kernel) periodic_bound_06
    periodic_bound_07)))
    (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) periodic_bound_08
    periodic_bound_09)
    (join_bounds (by decide +kernel) periodic_bound_10
    periodic_bound_11))
    (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) periodic_bound_12
    periodic_bound_13)
    (join_bounds (by decide +kernel) periodic_bound_14
    periodic_bound_15))))
    (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) periodic_bound_16
    periodic_bound_17)
    (join_bounds (by decide +kernel) periodic_bound_18
    periodic_bound_19))
    (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) periodic_bound_20
    periodic_bound_21)
    (join_bounds (by decide +kernel) periodic_bound_22
    periodic_bound_23)))
    (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) periodic_bound_24
    periodic_bound_25)
    (join_bounds (by decide +kernel) periodic_bound_26
    periodic_bound_27))
    (join_bounds (by decide +kernel) (join_bounds (by decide +kernel) periodic_bound_28
    periodic_bound_29)
    (join_bounds (by decide +kernel) periodic_bound_30
    (join_bounds (by decide +kernel) periodic_bound_31
    periodic_bound_32)))))) using 1 <;> norm_num

private theorem all_divisors_eq : allDivisors =
    (Finset.Icc 2 154).filter (fun d => mobius154 d≠0) := by decide +kernel

private theorem remainder_identity (u : ℕ) :
    mobiusStep u = ∑ d ∈ Finset.Icc 1 155, -mobCoeff d*((u%d:ℕ):ℚ)/d := by
  unfold mobiusStep
  have he (d : ℕ) (hd : d ∈ Finset.Icc 1 155) :
      mobCoeff d*((u/d:ℕ):ℚ) + mobCoeff d*((u%d:ℕ):ℚ)/d =
        (mobCoeff d/d)*(u:ℚ) := by
    have hpos : (0:ℚ)<d := by exact_mod_cast (show 0<d by have := (Finset.mem_Icc.mp hd).1; omega)
    have hN : ((u%d:ℕ):ℚ)+(d:ℚ)*((u/d:ℕ):ℚ)=u := by exact_mod_cast Nat.mod_add_div u d
    field_simp [hpos.ne']
    linear_combination mobCoeff d*hN
  have h : (∑ d ∈ Finset.Icc 1 155,
      (mobCoeff d*((u/d:ℕ):ℚ)+mobCoeff d*((u%d:ℕ):ℚ)/d)) =
      ∑ d ∈ Finset.Icc 1 155, (mobCoeff d/d)*(u:ℚ) := Finset.sum_congr rfl he
  rw [Finset.sum_add_distrib,← Finset.sum_mul,mobCoeff_harmonic_zero,zero_mul] at h
  simp only [neg_mul,neg_div,Finset.sum_neg_distrib]
  linarith only [h]

theorem short_mobius_step_range (u : ℕ) :
    (-22:ℚ)≤mobiusStep u ∧ mobiusStep u≤24 := by
  rw [remainder_identity,show Finset.Icc 1 155=insert 155 (Finset.Icc 1 154) by decide +kernel,
    Finset.sum_insert (show 155∉Finset.Icc 1 154 by decide)]
  have hS : (∑ d ∈ Finset.Icc 1 154,-mobCoeff d*((u%d:ℕ):ℚ)/d) = remainderSum allDivisors u := by
    rw [all_divisors_eq,remainderSum]
    have h := Finset.sum_insert (f:=fun d : ℕ => -mobCoeff d*((u%d:ℕ):ℚ)/d)
      (show 1∉Finset.Icc 2 154 by decide)
    rw [show insert 1 (Finset.Icc 2 154)=Finset.Icc 1 154 by decide +kernel] at h
    rw [h]
    simp only [Nat.mod_one,Nat.cast_zero,mul_zero,zero_div,zero_add]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    have hle : d≤154 := (Finset.mem_Icc.mp hd).2
    rw [mobCoeff,if_pos hle]
    by_cases hz : mobius154 d=0 <;> simp [hz]
  rw [hS]
  obtain ⟨hlo,hhi⟩ := all_divisor_bounds.bound u
  have hc : (0:ℚ)≤-mobCoeff 155 ∧ -mobCoeff 155≤1/40 := by decide +kernel
  have hr : (((u%155:ℕ):ℚ)/155)≤1 := (div_le_one (by norm_num)).mpr
    (by exact_mod_cast (Nat.mod_lt u (by decide : 0<155)).le)
  have hR : 0≤ -mobCoeff 155*((u%155:ℕ):ℚ)/155 := div_nonneg (mul_nonneg hc.1 (Nat.cast_nonneg _)) (by norm_num)
  have hB : -mobCoeff 155*((u%155:ℕ):ℚ)/155≤1/40 := by
    rw [mul_div_assoc]
    exact (mul_le_mul hc.2 hr (by positivity) (by norm_num)).trans_eq (by ring)
  exact ⟨by linarith only [hlo,hR],by linarith only [hhi,hB]⟩

theorem short_mobius_step_real_range (u : ℕ) :
    (-22:ℝ)≤(mobiusStep u:ℝ) ∧ (mobiusStep u:ℝ)≤24 := by
  obtain ⟨h1,h2⟩ := short_mobius_step_range u
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

end
end TwinJacobsthal.Pass212
