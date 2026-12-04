import BrunTitchmarsh.CoprimePrimeGroup4
import BrunTitchmarsh.CoprimePrimeGroup12
import BrunTitchmarsh.CoprimePrimeGroup20
import BrunTitchmarsh.CoprimePrimeGroup29
import BrunTitchmarsh.FastSieveComputations

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

noncomputable def coprimePrimeGroups : Array (List ℕ) := #[coprimePrimeGroupList0, coprimePrimeGroupList1, coprimePrimeGroupList2, coprimePrimeGroupList3, coprimePrimeGroupList4, coprimePrimeGroupList5, coprimePrimeGroupList6, coprimePrimeGroupList7, coprimePrimeGroupList8, coprimePrimeGroupList9, coprimePrimeGroupList10, coprimePrimeGroupList11, coprimePrimeGroupList12, coprimePrimeGroupList13, coprimePrimeGroupList14, coprimePrimeGroupList15, coprimePrimeGroupList16, coprimePrimeGroupList17, coprimePrimeGroupList18, coprimePrimeGroupList19, coprimePrimeGroupList20, coprimePrimeGroupList21, coprimePrimeGroupList22, coprimePrimeGroupList23, coprimePrimeGroupList24, coprimePrimeGroupList25, coprimePrimeGroupList26, coprimePrimeGroupList27, coprimePrimeGroupList28, coprimePrimeGroupList29]
noncomputable def coprimePrimeTail : List ℕ := (List.range 30).flatMap (fun i => coprimePrimeGroups[i]!)
noncomputable def coprimePrimeList : List ℕ := coprimeTrialPrimes ++ coprimePrimeTail

noncomputable def coprimeBasePrimes (W : ℕ) : List ℕ := coprimePrimeList.takeWhile (fun p => decide (p ≤ W))
noncomputable def coprimeWheelPrimes (W : ℕ) : List ℕ := (coprimeBasePrimes W).filter (fun p => decide (p.Coprime 210))

end BrunTitchmarsh
