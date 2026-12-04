import BrunTitchmarsh.EnumerationSums

/-! Carry phi and psi along each prime branch, as in the manuscript's integer
traversal. The carried values are proved equal to their arithmetic definitions. -/
namespace BrunTitchmarsh

structure SieveRow where
  n : ℕ
  phi : ℕ
  psi : ℕ
  deriving DecidableEq

def SieveRow.extend (p : ℕ) (r : SieveRow) : SieveRow :=
  ⟨p * r.n, (p - 1) * r.phi, (p + 1) * r.psi⟩

def canonicalSieveRow (n : ℕ) : SieveRow := ⟨n, n.totient, squarefreePsi n⟩

def enumerationRows (W : ℕ) : List ℕ → List SieveRow
  | [] => if 1 ≤ W then [⟨1, 1, 1⟩] else []
  | p :: ps => if W < p then (if 1 ≤ W then [⟨1, 1, 1⟩] else []) else
      enumerationRows W ps ++ (enumerationRows (W / p) ps).map (SieveRow.extend p)

theorem extend_canonicalSieveRow {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hc : p.Coprime n) :
    SieveRow.extend p (canonicalSieveRow n) = canonicalSieveRow (p * n) := by
  simp [SieveRow.extend, canonicalSieveRow, squarefree_totient_mul_prime hp hc,
    squarefreePsi_mul_prime hn hp hc]

theorem enumerationRows_eq_canonical {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hsort : ps.Pairwise (· < ·)) (W : ℕ) :
    enumerationRows W ps = (prunedProducts W ps).map canonicalSieveRow := by
  induction ps generalizing W with
  | nil =>
    simp only [enumerationRows, prunedProducts]
    split_ifs <;> simp [canonicalSieveRow, squarefreePsi_one]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
    have hn : p ∉ ps := (List.nodup_cons.mp hsort.nodup).1
    by_cases hW : W < p
    · simp only [enumerationRows, prunedProducts, if_pos hW]
      split_ifs <;> simp [canonicalSieveRow, squarefreePsi_one]
    · simp only [enumerationRows, prunedProducts, if_neg hW, List.map_append,
        ih ht htail W, ih ht htail (W / p), List.map_map]
      congr 1
      apply List.map_congr_left
      intro n hmem
      obtain ⟨_, hsq, hf⟩ := (mem_prunedProducts ht htail (W / p) n).mp hmem
      apply extend_canonicalSieveRow hp hsq.ne_zero
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      exact hn (hf p (Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩))

def rowJLower (S W : ℕ) (ps : List ℕ) : ℕ :=
  ((enumerationRows W ps).map (fun r => roundDown S 1 r.phi)).sum

def rowUpsilonUpper (S W : ℕ) (ps : List ℕ) : ℕ :=
  ((enumerationRows W ps).map (fun r => roundUp S r.psi r.phi)).sum

theorem rowJLower_eq {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hsort : ps.Pairwise (· < ·)) (S W : ℕ) :
    rowJLower S W ps = enumerationJLower S W ps := by
  simp only [rowJLower, enumerationRows_eq_canonical hps hsort, List.map_map,
    Function.comp_def, canonicalSieveRow, enumerationJLower]

theorem rowUpsilonUpper_eq {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hsort : ps.Pairwise (· < ·)) (S W : ℕ) :
    rowUpsilonUpper S W ps = enumerationUpsilonUpper S W ps := by
  simp only [rowUpsilonUpper, enumerationRows_eq_canonical hps hsort, List.map_map,
    Function.comp_def, canonicalSieveRow, enumerationUpsilonUpper]

end BrunTitchmarsh
