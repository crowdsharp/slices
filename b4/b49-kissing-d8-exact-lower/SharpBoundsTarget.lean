import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b49-kissing-d8-exact-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number `τ_8 ≥ C`:
    existence of `M` unit vectors in `ℝ^8` (`C ≤ M`) with pairwise inner products `≤ 1/2`
    (equivalently pairwise Euclidean distance `≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 8 → ℝ),
    C ≤ (M : ℝ) ∧
    (∀ i : Fin M, (∑ k : Fin 8, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 8, v i k * v j k) ≤ (1 : ℝ) / 2)

private theorem int_sq_ge_one {a : ℤ} (ha : a ≠ 0) : 1 ≤ a^2 := by
  rcases lt_or_gt_of_ne ha with h|h
  · nlinarith only [mul_nonneg (show 0 ≤ -a-1 by omega)
      (show 0 ≤ -a+1 by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a+1 by omega)]

private theorem int_sq_ge_four {a : ℤ} (he : a % 2 = 0) (ha : a ≠ 0) : 4 ≤ a^2 := by
  rcases lt_or_gt_of_ne ha with h|h
  · nlinarith only [mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]

private theorem even_norm_lower {n : ℕ} (z : Fin n → ℤ)
    (hnz : z ≠ 0) (heven : ∀ i, (z i)%2=0) (hsum : (∑ i, z i)%4=0) :
    8 ≤ ∑ i, (z i)^2 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    apply hnz
    ext a
    by_contra ha
    exact h ⟨a,ha⟩
  by_cases hj : ∃ j, j≠i ∧ z j≠0
  · obtain ⟨j,hji,hj⟩ := hj
    have h0 := int_sq_ge_four (heven i) hi
    have h1 := int_sq_ge_four (heven j) hj
    have hh : ({i,j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (z i)^2) hh
      (fun a _ _ => sq_nonneg (z a))
    rw [Finset.sum_pair hji.symm] at ht
    omega
  · have hn : ∀ j, j≠i → z j=0 := fun j h => not_not.mp (fun hz => hj ⟨j,h,hz⟩)
    have hs : (∑ j, z j) = z i :=
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj' => hn j hj')
    rw [hs] at hsum
    have h0 := Finset.single_le_sum (f := fun i => (z i)^2)
      (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    have h1 : 16 ≤ (z i)^2 := by
      rcases lt_or_gt_of_ne hi with h|h
      · nlinarith only [mul_nonneg (show 0 ≤ -z i-4 by omega) (show 0 ≤ -z i+4 by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ z i-4 by omega) (show 0 ≤ z i+4 by omega)]
    omega

private theorem different_parity_norm {d : ℕ} (x y : Fin d → ℤ)
    (h : 8 ≤ (Finset.univ.filter (fun i => (x i)%2 ≠ (y i)%2)).card) :
    8 ≤ ∑ i, (x i-y i)^2 := by
  let T := Finset.univ.filter (fun i : Fin d => (x i)%2 ≠ (y i)%2)
  have h1 : ∀ i ∈ T, 1 ≤ (x i-y i)^2 := by
    intro i hi
    apply int_sq_ge_one
    intro hn
    exact (Finset.mem_filter.mp hi).2 (by rw [sub_eq_zero.mp hn])
  have hsum : (T.card:ℤ) ≤ ∑ i ∈ T, (x i-y i)^2 := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using Finset.sum_le_sum h1
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin d => (x i-y i)^2)
    (Finset.subset_univ T) (fun i _ _ => sq_nonneg (x i-y i))
  exact (by exact_mod_cast h : (8:ℤ) ≤ T.card).trans (hsum.trans hle)

private theorem normalized_kissing {M d : ℕ} (v : Fin M → Fin d → ℤ)
    (hn : ∀ i, ∑ k, (v i k)^2 = 8)
    (hd : ∀ i j, i≠j → 8 ≤ ∑ k, (v i k-v j k)^2) :
    ∃ w : Fin M → Fin d → ℝ,
      (∀ i, ∑ k, (w i k)^2 = 1) ∧
      (∀ i j, i≠j → (∑ k, w i k*w j k) ≤ 1/2) := by
  let w (i : Fin M) (k : Fin d) : ℝ := (v i k:ℝ)/Real.sqrt 8
  have hn8 : (Real.sqrt 8)^2=8 := Real.sq_sqrt (by norm_num)
  have hW (i : Fin M) : ∑ k, (w i k)^2=1 := by
    have hreal : (∑ k, (v i k:ℝ)^2)=8 := by
      have h := congrArg (fun n : ℤ => (n:ℝ)) (hn i)
      push_cast at h
      exact h
    unfold w
    simp_rw [div_pow,hn8,div_eq_mul_inv]
    rw [← Finset.sum_mul,hreal]
    norm_num
  refine ⟨w,hW,?_⟩
  intro i j hne
  have hr : (8:ℝ) ≤ ∑ k, ((v i k:ℝ)-(v j k:ℝ))^2 := by
    have h : ((8:ℤ):ℝ) ≤ ((∑ k, (v i k-v j k)^2 : ℤ):ℝ) := by
      exact_mod_cast hd i j hne
    push_cast at h
    exact h
  have hwDist : 1 ≤ ∑ k, (w i k-w j k)^2 := by
    unfold w
    simp_rw [← sub_div,div_pow,hn8,div_eq_mul_inv]
    rw [← Finset.sum_mul]
    linarith only [hr]
  have hs : (∑ k, (w i k-w j k)^2) =
      (∑ k, (w i k)^2)-2*(∑ k, w i k*w j k)+(∑ k, (w j k)^2) := by
    simp_rw [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hs,hW,hW] at hwDist
  linarith only [hwDist]
private def maskTable (t : Fin 2) : ℕ := (#[0, 255] : Array ℕ).getD t.val 0

private def rootData (i : ℕ) : ℕ × Fin 2 :=
  let T : Array (Array (ℕ × Fin 2)) := #[
    #[(7812,0), (32812,0), (37812,0), (38812,0), (39012,0), (39052,0), (39060,0), (39064,0), (39072,0), (39112,0), (39312,0), (40312,0), (45312,0), (70312,0), (97656,1), (97668,1), (97708,1), (97716,1), (97908,1), (97916,1), (97956,1), (97968,1), (98908,1), (98916,1), (98956,1), (98968,1), (99156,1), (99168,1), (99208,1), (99216,1), (103908,1), (103916,1), (103956,1), (103968,1), (104156,1), (104168,1), (104208,1), (104216,1), (105156,1), (105168,1), (105208,1), (105216,1), (105408,1), (105416,1), (105456,1), (105468,1), (128908,1), (128916,1)],
    #[(128956,1), (128968,1), (129156,1), (129168,1), (129208,1), (129216,1), (130156,1), (130168,1), (130208,1), (130216,1), (130408,1), (130416,1), (130456,1), (130468,1), (135156,1), (135168,1), (135208,1), (135216,1), (135408,1), (135416,1), (135456,1), (135468,1), (136408,1), (136416,1), (136456,1), (136468,1), (136656,1), (136668,1), (136708,1), (136716,1), (157812,0), (162812,0), (163812,0), (164012,0), (164052,0), (164060,0), (164064,0), (164072,0), (164112,0), (164312,0), (165312,0), (170312,0), (187812,0), (188812,0), (189012,0), (189052,0), (189060,0), (189064,0)],
    #[(189072,0), (189112,0), (189312,0), (190312,0), (193812,0), (194012,0), (194052,0), (194060,0), (194064,0), (194072,0), (194112,0), (194312,0), (195012,0), (195052,0), (195060,0), (195064,0), (195072,0), (195112,0), (195252,0), (195260,0), (195264,0), (195272,0), (195300,0), (195304,0), (195320,0), (195324,0), (195352,0), (195360,0), (195364,0), (195372,0), (195512,0), (195552,0), (195560,0), (195564,0), (195572,0), (195612,0), (196312,0), (196512,0), (196552,0), (196560,0), (196564,0), (196572,0), (196612,0), (196812,0), (200312,0), (201312,0), (201512,0), (201552,0)],
    #[(201560,0), (201564,0), (201572,0), (201612,0), (201812,0), (202812,0), (220312,0), (225312,0), (226312,0), (226512,0), (226552,0), (226560,0), (226564,0), (226572,0), (226612,0), (226812,0), (227812,0), (232812,0), (253908,1), (253916,1), (253956,1), (253968,1), (254156,1), (254168,1), (254208,1), (254216,1), (255156,1), (255168,1), (255208,1), (255216,1), (255408,1), (255416,1), (255456,1), (255468,1), (260156,1), (260168,1), (260208,1), (260216,1), (260408,1), (260416,1), (260456,1), (260468,1), (261408,1), (261416,1), (261456,1), (261468,1), (261656,1), (261668,1)],
    #[(261708,1), (261716,1), (285156,1), (285168,1), (285208,1), (285216,1), (285408,1), (285416,1), (285456,1), (285468,1), (286408,1), (286416,1), (286456,1), (286468,1), (286656,1), (286668,1), (286708,1), (286716,1), (291408,1), (291416,1), (291456,1), (291468,1), (291656,1), (291668,1), (291708,1), (291716,1), (292656,1), (292668,1), (292708,1), (292716,1), (292908,1), (292916,1), (292956,1), (292968,1), (320312,0), (345312,0), (350312,0), (351312,0), (351512,0), (351552,0), (351560,0), (351564,0), (351572,0), (351612,0), (351812,0), (352812,0), (357812,0), (382812,0)]
  ]
  (T.getD (i/48) #[]).getD (i%48) (0,0)

private def rootVector (i : ℕ) (k : Fin 8) : ℤ :=
  ((((rootData i).1 / 5^k.val) % 5 : ℕ) : ℤ)-2

private def vectorKey (v : Fin 8 → ℤ) : ℕ :=
  ∑ i, (v i+2).toNat * 5^i.val

private def rootFacts (i : ℕ) : Prop :=
  (∑ k, (rootVector i k)^2) = 8 ∧
  ((∑ k, rootVector i k)%4 = 0) ∧
  vectorKey (rootVector i) = (rootData i).1 ∧
  (∀ k : Fin 8, rootVector i k % 2 =
    if (maskTable (rootData i).2).testBit k.val then 1 else 0) ∧
  (i+1 < 240 → (rootData i).1 < (rootData (i+1)).1)

set_option maxRecDepth 8192 in
private theorem verify_chunks (b : Fin 5) :
    ∀ r : Fin 48, b.val*48+r.val < 240 → rootFacts (b.val*48+r.val) := by
  unfold rootFacts
  fin_cases b <;> decide +kernel

private theorem verified_root (i : ℕ) (hi : i<240) : rootFacts i := by
  have h := verify_chunks ⟨i/48,by omega⟩ ⟨i%48,by omega⟩
  have he : i/48*48+i%48=i := by omega
  rw [he] at h
  exact h hi

private theorem verified_masks :
    ∀ a b : Fin 2, a ≠ b →
      8 ≤ (Finset.univ.filter (fun i : Fin 8 =>
        (maskTable a).testBit i.val ≠ (maskTable b).testBit i.val)).card := by decide +kernel

theorem target_bound : target_pred (240) := by
  let v (i : Fin 240) := rootVector i.val
  have hv (i : Fin 240) := verified_root i.val i.isLt
  have hkeys : StrictMono (fun i : Fin 240 => (rootData i.val).1) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (hv i.castSucc).2.2.2.2 i.succ.isLt
  have hinj : Function.Injective v := by
    intro i j h
    apply hkeys.injective
    change (rootData i.val).1 = (rootData j.val).1
    rw [← (hv i).2.2.1,← (hv j).2.2.1]
    exact congrArg vectorKey h
  have hdist : ∀ i j, i≠j → 8 ≤ ∑ k, (v i k-v j k)^2 := by
    intro i j hne
    by_cases htag : (rootData i.val).2=(rootData j.val).2
    · apply even_norm_lower
      · intro he
        apply hne
        apply hinj
        ext k
        have hz : v i k-v j k=0 := congrFun he k
        exact sub_eq_zero.mp hz
      · intro k
        have hki := (hv i).2.2.2.1 k
        have hkj := (hv j).2.2.2.1 k
        rw [htag] at hki
        have he := hki.trans hkj.symm
        change (v i k)%2 = (v j k)%2 at he
        change (v i k-v j k)%2=0
        omega
      · have hsi := (hv i).2.1
        have hsj := (hv j).2.1
        change (∑ k, v i k)%4=0 at hsi
        change (∑ k, v j k)%4=0 at hsj
        rw [Finset.sum_sub_distrib]
        omega
    · apply different_parity_norm
      have hm := verified_masks _ _ htag
      convert hm using 2
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change (rootVector i.val k)%2 ≠ (rootVector j.val k)%2 ↔ _
      rw [(hv i).2.2.2.1 k,(hv j).2.2.2.1 k]
      cases (maskTable (rootData i.val).2).testBit k.val <;>
        cases (maskTable (rootData j.val).2).testBit k.val <;> decide
  obtain ⟨w,hw,hw'⟩ := normalized_kissing v (fun i => (hv i).1) hdist
  exact ⟨240,w,le_rfl,hw,hw'⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
