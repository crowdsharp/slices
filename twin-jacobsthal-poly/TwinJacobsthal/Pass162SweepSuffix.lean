import TwinJacobsthal.Pass160SweepArithmetic

namespace TwinJacobsthal.Pass162
open Pass160
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

/-- A row of a right-to-left verification table. Its variation includes the
right endpoint, and `first` stores the left endpoint for use by the previous row. -/
structure SuffixCell where
  mass : ℕ
  variation : ℕ
  first : ℕ
  height : ℕ
  deriving DecidableEq

def SuffixCell.empty (endHeight : ℕ) : SuffixCell := ⟨0,0,0,endHeight⟩

def SuffixCell.prepend (grid cost childHeight : ℕ → ℕ) (t : ℕ) (next : SuffixCell) : SuffixCell :=
  let w := sweepWeightNat grid cost t
  ⟨sweepMassNat grid cost t + next.mass,
    absSub next.first w + next.variation,
    w,
    max (grid (t+1)*childHeight t) next.height⟩

structure CheckedSuffix (grid cost childHeight : ℕ → ℕ) (a b endpointHeight : ℕ)
    (cell : ℕ → SuffixCell) : Prop where
  last : cell b = SuffixCell.empty (grid b*endpointHeight)
  step : ∀ t, a ≤ t → t < b → cell t = SuffixCell.prepend grid cost childHeight t (cell (t+1))

private theorem right_variation_add (w : ℕ → ℕ) (t n : ℕ) :
    w (t+(n+1)) + (∑ k ∈ Finset.range (n+1), absSub (w (t+k+1)) (w (t+k))) =
      absSub (w (t+1)) (w t) +
        (w ((t+1)+n) + ∑ k ∈ Finset.range n, absSub (w ((t+1)+k+1)) (w ((t+1)+k))) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.add_assoc, Nat.add_left_comm 1]
  ac_rfl

private theorem certified_segment {grid cost childHeight : ℕ → ℕ} {a b endpointHeight : ℕ}
    {cell : ℕ → SuffixCell} (h : CheckedSuffix grid cost childHeight a b endpointHeight cell)
    (n t : ℕ) (hat : a ≤ t) (htb : t+n+1 = b) :
    (cell t).first = sweepWeightNat grid cost t ∧
    (cell t).mass = ∑ k ∈ Finset.range (n+1), sweepMassNat grid cost (t+k) ∧
    (cell t).variation = sweepWeightNat grid cost (t+n) +
      ∑ k ∈ Finset.range n, absSub (sweepWeightNat grid cost (t+k+1)) (sweepWeightNat grid cost (t+k)) := by
  induction n generalizing t with
  | zero =>
    have he : t+1 = b := by omega
    rw [h.step t hat (by omega),he,h.last]
    simp [SuffixCell.prepend,SuffixCell.empty,absSub,Finset.sum_range_succ]
  | succ n ih =>
    have hs := ih (t+1) (by omega) (by omega)
    rw [h.step t hat (by omega)]
    refine ⟨rfl,?_,?_⟩
    · change sweepMassNat grid cost t + (cell (t+1)).mass = _
      rw [hs.2.1]
      have hsum := Finset.sum_range_succ' (fun k => sweepMassNat grid cost (t+k)) (n+1)
      rw [hsum]
      simp only [Nat.add_zero]
      rw [Nat.add_comm (sweepMassNat grid cost t)]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    · change absSub (cell (t+1)).first (sweepWeightNat grid cost t) + (cell (t+1)).variation = _
      rw [hs.1, hs.2.2]
      exact (right_variation_add (sweepWeightNat grid cost) t n).symm

/-- Reading one checked suffix row gives the integer numerator for the
corresponding sweep without expanding the prime-interval sum in Lean. -/
theorem numerator_eq_of_checked_suffix {grid cost childHeight : ℕ → ℕ} {a b endpointHeight : ℕ}
    {cell : ℕ → SuffixCell} (h : CheckedSuffix grid cost childHeight a b endpointHeight cell)
    {t n : ℕ} (hat : a ≤ t) (htb : t+n+1 = b) (terminal : ℕ) :
    sweepNumerator (fun k => grid (t+k)) (fun k => cost (t+k)) n terminal =
      125001*(125000*(grid b^2*terminal + (cell t).mass) +
        (cell t).first + (cell t).variation) := by
  obtain ⟨hf,hm,hv⟩ := certified_segment h n t hat htb
  rw [hm,hf,hv]
  unfold sweepNumerator sweepVariationNat sweepMassNat sweepWeightNat
  dsimp only
  simp only [Nat.zero_add,Nat.add_zero,←Nat.add_assoc,htb]

/-- The height field majorizes the weighted log threshold at each endpoint. -/
theorem checked_suffix_height {grid cost childHeight : ℕ → ℕ} {a b endpointHeight : ℕ}
    {cell : ℕ → SuffixCell} (h : CheckedSuffix grid cost childHeight a b endpointHeight cell)
    {t : ℕ} (hat : a ≤ t) (htb : t ≤ b) :
    grid b*endpointHeight ≤ (cell t).height ∧
      ∀ u, t ≤ u → u < b → grid (u+1)*childHeight u ≤ (cell t).height := by
  have main (l : ℕ) (t : ℕ) (hat : a ≤ t) (he : t+l = b) :
      grid b*endpointHeight ≤ (cell t).height ∧
        ∀ u, t ≤ u → u < b → grid (u+1)*childHeight u ≤ (cell t).height := by
    induction l generalizing t with
    | zero =>
      have ht : t=b := by omega
      subst t
      rw [h.last]
      exact ⟨le_rfl,fun _ _ _ => by omega⟩
    | succ l ih =>
      have hs := ih (t+1) (by omega) (by omega)
      rw [h.step t hat (by omega)]
      change _ ≤ max _ _ ∧ ∀ u, t ≤ u → u < b → _ ≤ max _ _
      refine ⟨hs.1.trans (le_max_right _ _), ?_⟩
      intro u htu hub
      by_cases hu : u=t
      · subst u
        exact le_max_left _ _
      · exact (hs.2 u (by omega) hub).trans (le_max_right _ _)
  exact main (b-t) t hat (by omega)

end TwinJacobsthal.Pass162
