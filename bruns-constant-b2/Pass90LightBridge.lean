import Pass90Light
import Pass90Packed

namespace TwinBrunSieve.Certificate90
open Certificate69 Certificate88
private theorem light_decode_eq (q bits n : ℕ) :
    Certificate90Light.decode q bits n = decode q bits n := by
  induction n generalizing q bits with
  | zero => rfl
  | succ n ih => simp only [Certificate90Light.decode,decode,ih]
private theorem light_scan_eq (lo n bits acc : ℕ) :
    Certificate90Light.scan lo n bits acc = scan lo n bits acc := by
  induction n generalizing bits acc with
  | zero => rfl
  | succ n ih =>
    have hv (q : ℕ) (f : List ℕ) : Certificate90Light.valid q f = validFactors q f := rfl
    have hu (q : ℕ) (f : List ℕ) : Certificate90Light.units q f = natUnits q f := rfl
    simp only [Certificate90Light.scan,scan,light_decode_eq,hv,hu,ih]

theorem checked_mass_evidence {lo n v : ℕ} (he : Certificate90Light.Evidence lo n v) (hl : 0<lo) :
    blockSum massUnits lo n = v := by
  induction he with
  | leaf a n bits total h =>
    rw [light_scan_eq] at h
    simpa only [Nat.zero_add] using scan_sound a n bits 0 total hl h
  | join _ _ ih₁ ih₂ => rw [blockSum_add,ih₁ hl,ih₂ (by omega)]
end TwinBrunSieve.Certificate90
