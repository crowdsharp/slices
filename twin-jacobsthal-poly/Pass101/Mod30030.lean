import Pass101.Block0
import Pass101.Block1
import Pass101.Block2
import Pass101.Block3
import Pass101.Block4
import Pass101.Block5
import Pass101.OpenInterval
import Pass100.Family

namespace Subcubic.Pass101.Mod30030
open Wheel210 Pass100

private theorem cert : mass 30030 = 5760 ∧ ∀ r : Fin 30030,
    -100770 ≤ scaledError 30030 r ∧ scaledError 30030 r ≤ 106530 := by
  apply blocks_sound (N := 1001) (K := 30) counts (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  intro k
  exact (show RangeOK 0 1001 from (join (join block0 (join block1 block2)) (join block3 (join block4 block5)))) k.val (Nat.zero_le _) k.isLt

theorem discrepancy {A B : ℝ} (ha : 0≤A) (hab : A<B) :
    |((openInterval 30030 A B).card:ℝ)-(5760/30030)*(B-A)| ≤ (213060/30030:ℝ) := by
  have h := open_discrepancy (by decide : 0<30030) cert.1 (by decide) cert.2 ha hab
  norm_num at h ⊢
  exact h

def wheel : Wheel where
  modulus := 30030
  density := 5760/30030
  error := 213060/30030
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel
  bound := ⟨by intro A B ha hab; push_cast; exact discrepancy ha hab, Pass100.wheel30030.bound.coprime⟩

end Subcubic.Pass101.Mod30030
