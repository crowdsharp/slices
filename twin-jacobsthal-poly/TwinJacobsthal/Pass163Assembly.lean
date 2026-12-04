import TwinJacobsthal.Pass163ConcreteSchedule

namespace TwinJacobsthal.Pass163
open Pass162
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Assemble the common tail and the per-depth checked portions into the
schedule certificate. The arithmetic inputs can be supplied in separate files. -/
theorem candidate_certificate_of_checks {depth : ℕ}
    (hseed : ∀ t, 1675 ≤ t → t < 15616 → (seedRow t).cost ≤ storedSeed t)
    (htail : CheckedSuffix (fun k => 2*k) (fun k => storedSeed (k-512)) (fun _ => 2500000)
      11520 16128 30001 sharedCell)
    (hlower : ∀ n ≤ depth, ∀ t, 2187 ≤ t → t < 11520 →
      candidateSchedule.lowerCells n t = SuffixCell.prepend (fun k => 2*k)
        (candidateSchedule.lowerCost n) (candidateSchedule.lowerHeight n) t
        (candidateSchedule.lowerCells n (t+1)))
    (hupper : ∀ n < depth, CheckedSuffix (fun k => 2*k) (candidateSchedule.upperCost n)
      (candidateSchedule.upperHeight n) 2745 11008 600001 (candidateSchedule.upperCells n))
    (hcarry : ∀ n < depth, ∀ t, 2745 ≤ t → t < 11008 →
      (candidateSchedule.upperRow (n+1) t).Encloses (candidateSchedule.upperSelected n t)) :
    candidateSchedule.Certified depth := by
  refine ⟨fun t ht hu => ⟨hseed t ht hu,le_rfl⟩,?_,hupper,hcarry⟩
  intro n hn
  refine ⟨htail.last,?_⟩
  intro t ht hu
  by_cases he : 11520 ≤ t
  · have ha : 11520 ≤ t+1 := by omega
    have hb : 11008 ≤ t-512 := by omega
    have hcell (j : ℕ) (hj : 11520 ≤ j) : candidateSchedule.lowerCells n j = sharedCell j := by
      change (if 11520 ≤ j then sharedCell j else _) = _
      exact if_pos hj
    have hRow : candidateSchedule.upperRow n (t-512) = candidateSchedule.seedData (t-512) :=
      if_pos (Or.inr (Or.inr hb))
    have hcost : candidateSchedule.lowerCost n t = storedSeed (t-512) := by
      unfold Schedule.lowerCost
      rw [hRow]
      rfl
    have hheight : candidateSchedule.lowerHeight n t = 2500000 := by
      unfold Schedule.lowerHeight
      rw [hRow]
      rfl
    simpa only [hcell t he,hcell (t+1) ha,SuffixCell.prepend,Pass160.sweepMassNat,
      Pass160.sweepWeightNat,hcost,hheight] using htail.step t he hu
  · exact hlower n hn t ht (by omega)

end TwinJacobsthal.Pass163
