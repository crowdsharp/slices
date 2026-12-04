import BrunTitchmarsh.SplitSieveConnection
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace BrunTitchmarsh

def primeSummaryWeight (S W p : ℕ) : (ℕ × ℕ) × ℕ :=
  if p ≤ W then
    (if p.Coprime 210 then (S/(p-1),(S*(p+1)+(p-1)-1)/(p-1)) else (0,0), 1)
  else ((0,0),0)

def primeSummary (S W : ℕ) (ps : List ℕ) : (ℕ × ℕ) × ℕ :=
  (ps.map (primeSummaryWeight S W)).sum

theorem primeSummary_append (S W : ℕ) (as bs : List ℕ) :
    primeSummary S W (as ++ bs) = primeSummary S W as + primeSummary S W bs := by
  simp [primeSummary,List.sum_append]

theorem primeSummary_flatMap {α : Type*} (S W : ℕ) (xs : List α) (f : α → List ℕ) :
    primeSummary S W (xs.flatMap f) = (xs.map (fun i => primeSummary S W (f i))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [primeSummary_append,ih]

theorem primeSummary_eq (S W : ℕ) (ps : List ℕ) :
    primeSummary S W ps =
      (primeTailTotals S W ((ps.filter (fun p => decide (p ≤ W))).filter
        (fun p => decide (p.Coprime 210))) 1 1,
        (ps.filter (fun p => decide (p ≤ W))).length) := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    by_cases hp : p ≤ W
    · have hn : ¬ W < p := by omega
      by_cases hc : p.Coprime 210
      · change primeSummaryWeight S W p + primeSummary S W qs = _
        rw [ih]
        simp only [List.filter_cons, if_pos hp, if_pos hc, decide_eq_true hp, decide_eq_true hc, decide_true, ite_true,
          primeSummaryWeight, primeTailTotals, hn, ite_false, Nat.one_mul,
          List.length_cons, Prod.mk_add_mk]
        simp [primeTailTotals,hn,Nat.add_comm]
      · change primeSummaryWeight S W p + primeSummary S W qs = _
        rw [ih]
        simp [primeSummaryWeight,hp,hc,Nat.add_comm]
    · change primeSummaryWeight S W p + primeSummary S W qs = _
      rw [ih]
      simp [primeSummaryWeight,hp]

theorem primeSummary_below {S W lo : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, lo < p) (hw : W ≤ lo) : primeSummary S W ps = 0 := by
  unfold primeSummary
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  have hn : ¬ p ≤ W := by have := h p hp; omega
  simp [primeSummaryWeight,hn]

theorem primeSummary_stable {S W hi : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, p ≤ hi) (hw : hi ≤ W) : primeSummary S W ps = primeSummary S hi ps := by
  unfold primeSummary
  congr 1
  apply List.map_congr_left
  intro p hp
  have hb := h p hp
  have hw' := hb.trans hw
  simp [primeSummaryWeight,hb,hw']

theorem primeSummary_clip {S W lo hi : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, lo < p ∧ p ≤ hi) :
    primeSummary S W ps =
      if W ≤ lo then 0 else if hi ≤ W then primeSummary S hi ps else primeSummary S W ps := by
  split_ifs with hl hh
  · exact primeSummary_below (fun p hp => (h p hp).1) hl
  · exact primeSummary_stable (fun p hp => (h p hp).2) hh
  · rfl

end BrunTitchmarsh
