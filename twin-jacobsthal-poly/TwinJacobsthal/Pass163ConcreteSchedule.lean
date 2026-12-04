import TwinJacobsthal.Pass163Packed
import TwinJacobsthal.Pass163Stage00
import TwinJacobsthal.Pass163Stage01
import TwinJacobsthal.Pass163Stage02
import TwinJacobsthal.Pass163Stage03
import TwinJacobsthal.Pass163Stage04
import TwinJacobsthal.Pass163Stage05
import TwinJacobsthal.Pass163Stage06
import TwinJacobsthal.Pass163Stage07
import TwinJacobsthal.Pass163Stage08
import TwinJacobsthal.Pass163Stage09
import TwinJacobsthal.Pass163Stage10
import TwinJacobsthal.Pass163Stage11
import TwinJacobsthal.Pass163Stage12
import TwinJacobsthal.Pass163Stage13

namespace TwinJacobsthal.Pass163
open Pass162

def lowerTable : Array Packed := #[lower0, lower1, lower2, lower3, lower4, lower5, lower6, lower7, lower8, lower9, lower10, lower11, lower12, lower13]
def upperTable : Array Packed := #[upper0, upper1, upper2, upper3, upper4, upper5, upper6, upper7, upper8, upper9, upper10, upper11, upper12]
def carryTable : Array Packed := #[carry0, carry1, carry2, carry3, carry4, carry5, carry6, carry7, carry8, carry9, carry10, carry11, carry12]

def candidateSchedule : Schedule where
  seedCost := storedSeed
  lowerCells := fun n t => if 11520 ≤ t then sharedCell t else unpackCell (lowerTable[n]?.getD emptyPacked) (t-2187)
  upperCells := fun n t => unpackCell (upperTable[n]?.getD emptyPacked) (t-2745)
  upperData := fun n t => unpackRow (carryTable[n-1]?.getD emptyPacked) (t-2745)
  select := fun n t => unpackSelected (carryTable[n]?.getD emptyPacked) (t-2745)

end TwinJacobsthal.Pass163
