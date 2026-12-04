import BrunTitchmarsh.SplitSieveConnection

namespace BrunTitchmarsh

/-- Remove the zero offset by a proved equality, without evaluating a closed sieve. -/
theorem compositeSieveTotals_of_drop_zero {S W phi psi : ℕ} {ps : List ℕ} {v : ℕ × ℕ}
    (h : compositeSieveTotals S W (ps.drop 0) phi psi = v) :
    compositeSieveTotals S W ps phi psi = v := by
  simpa only [List.drop_zero] using h

/-- Assemble already checked components using only their propositional equalities. -/
theorem fastSieveTotals_of_split_certificate {S W phi psi : ℕ} {ps : List ℕ}
    {a b c : ℕ × ℕ} (hs : ps.Pairwise (· < ·)) (hW : 1 ≤ W)
    (ha : primeTailTotals S W ps phi psi = a)
    (hb : compositeSieveTotals S W ps phi psi = b)
    (hc : (S/phi,(S*psi+phi-1)/phi) + a + b = c) :
    fastSieveTotals S W ps phi psi = c := by
  rw [fastSieveTotals_split hs hW,ha,hb]
  exact hc

/-- Compose a checked remainder without reducing either pair-valued expression. -/
theorem sieveTotals_step {a b c d : ℕ × ℕ} (h : a = b+c) (hc : c = d) : a = b+d := by
  rw [h,hc]

/-- Reindex one certified chunk propositionally before substituting concrete data. -/
theorem compositeSieveTotals_link {S W phi psi a n b : ℕ} {ps : List ℕ} {v : ℕ × ℕ}
    (hs : ps.Pairwise (· < ·)) (he : a+n = b)
    (hc : compositeSieveChunk S W n (ps.drop a) phi psi = v) :
    compositeSieveTotals S W (ps.drop a) phi psi =
      v + compositeSieveTotals S W (ps.drop b) phi psi := by
  rw [compositeSieveTotals_chunk (ps := ps.drop a) (List.Pairwise.drop (i := a) hs) n,
    hc,List.drop_drop,he]

end BrunTitchmarsh
