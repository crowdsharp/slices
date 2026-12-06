import BrunTitchmarsh.SplitSieveComputations
import BrunTitchmarsh.FastSieveConnection

namespace BrunTitchmarsh

theorem fastSieveTotals_eq_base_add_nonempty {S W phi psi : ℕ} {ps : List ℕ}
    (hW : 1 ≤ W) :
    fastSieveTotals S W ps phi psi =
      (S/phi,(S*psi+phi-1)/phi) + nonemptySieveTotals S W ps phi psi := by
  induction ps with
  | nil => simp [fastSieveTotals,nonemptySieveTotals,hW]
  | cons p qs ih =>
    by_cases hp : W < p
    · simp [fastSieveTotals,nonemptySieveTotals,hp,hW]
    · by_cases hpp : W < p*p
      · simp [fastSieveTotals,nonemptySieveTotals,hp,hpp]
      · simp only [fastSieveTotals,nonemptySieveTotals,hp,hpp,ite_false,ih]
        ac_rfl

theorem nonemptySieveTotals_of_all_gt {S W phi psi : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, W < p) : nonemptySieveTotals S W ps phi psi = (0,0) := by
  cases ps with
  | nil => rfl
  | cons p qs => simp [nonemptySieveTotals,h p (by simp)]

theorem nonemptySieveTotals_split {S W phi psi : ℕ} {ps : List ℕ}
    (hs : ps.Pairwise (· < ·)) :
    nonemptySieveTotals S W ps phi psi =
      primeTailTotals S W ps phi psi + compositeSieveTotals S W ps phi psi := by
  induction ps generalizing W phi psi with
  | nil => simp [nonemptySieveTotals,primeTailTotals,compositeSieveTotals]
  | cons p qs ih =>
    by_cases hp : W < p
    · have hpp : W < p*p := by nlinarith
      simp [nonemptySieveTotals,primeTailTotals,compositeSieveTotals,hp,hpp]
    · by_cases hpp : W < p*p
      · simp [nonemptySieveTotals,compositeSieveTotals,hp,hpp]
      · by_cases hp0 : p = 0
        · subst p
          simp only [Nat.div_zero, nonemptySieveTotals,primeTailTotals,
            compositeSieveTotals,Nat.not_lt_zero,ite_false,Nat.zero_mul,
            Nat.zero_sub,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
          have hz : nonemptySieveTotals S 0 qs 0 psi = (0,0) := by
            apply nonemptySieveTotals_of_all_gt
            exact (List.pairwise_cons.mp hs).1
          have hf : fastSieveTotals S 0 qs 0 psi = (0,0) := by
            rw [fastSieveTotals_eq_integer (ps := qs) hs.tail]
            rw [integerSieveTotals_of_all_gt ((List.pairwise_cons.mp hs).1)]
            simp
          rw [ih hs.tail,hf]
          simp [hz]
          <;> ext <;> simp
        · have hpos : 0 < p := by omega
          have hdiv : 1 ≤ W/p := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          simp only [nonemptySieveTotals,primeTailTotals,compositeSieveTotals,hp,hpp,ite_false]
          rw [ih hs.tail,fastSieveTotals_eq_base_add_nonempty hdiv]
          ac_rfl

theorem fastSieveTotals_split {S W phi psi : ℕ} {ps : List ℕ}
    (hs : ps.Pairwise (· < ·)) (hW : 1 ≤ W) :
    fastSieveTotals S W ps phi psi =
      (S/phi,(S*psi+phi-1)/phi) + primeTailTotals S W ps phi psi +
        compositeSieveTotals S W ps phi psi := by
  rw [fastSieveTotals_eq_base_add_nonempty hW,nonemptySieveTotals_split hs]
  ac_rfl

theorem compositeSieveTotals_of_all_square_gt {S W phi psi : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, W < p*p) : compositeSieveTotals S W ps phi psi = (0,0) := by
  cases ps with
  | nil => rfl
  | cons p qs => simp [compositeSieveTotals,h p (by simp)]

theorem compositeSieveTotals_chunk {S W phi psi : ℕ} {ps : List ℕ}
    (hs : ps.Pairwise (· < ·)) (n : ℕ) :
    compositeSieveTotals S W ps phi psi =
      compositeSieveChunk S W n ps phi psi +
        compositeSieveTotals S W (ps.drop n) phi psi := by
  induction n generalizing ps with
  | zero => simp [compositeSieveChunk]
  | succ n ih =>
    cases ps with
    | nil => simp [compositeSieveChunk,compositeSieveTotals]
    | cons p qs =>
      by_cases hp : W < p*p
      · have hz : compositeSieveTotals S W (qs.drop n) phi psi = (0,0) := by
          apply compositeSieveTotals_of_all_square_gt
          intro q hq
          have hlt := (List.pairwise_cons.mp hs).1 q (List.mem_of_mem_drop hq)
          nlinarith
        simp [compositeSieveChunk,compositeSieveTotals,hp,hz]
      · simp only [compositeSieveTotals,compositeSieveChunk,hp,ite_false,List.drop_succ_cons]
        rw [ih (ps := qs) hs.tail]
        ac_rfl

end BrunTitchmarsh
