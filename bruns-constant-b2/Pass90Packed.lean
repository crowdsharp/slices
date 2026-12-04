import Pass88Witness

namespace TwinBrunSieve.Certificate90
open Certificate88 Certificate69
def den (fs : List ℕ) : ℕ := (fs.map (fun p => p-2)).prod
private theorem weight_formula (fs : List ℕ) (hp : ∀ p∈fs, 2≤p) :
    (fs.map (fun (p : ℕ) => 2/((p:ℚ)-2))).prod = (2:ℚ)^fs.length/(den fs:ℚ) := by
  induction fs with
  | nil => simp [den]
  | cons a fs ih =>
    have ha := hp a (by simp)
    have hs := ih (fun p h => hp p (by simp [h]))
    simp only [List.map_cons,List.prod_cons,List.length_cons,hs,pow_succ]
    simp only [den,List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_ofNat]
    rw [div_mul_div_comm]
    ring

def natUnits (q : ℕ) (fs : List ℕ) : ℕ :=
  if q.Coprime 6 ∧ fs.Nodup then massScale*2^fs.length/den fs else 0

theorem natUnits_eq {q : ℕ} {fs : List ℕ} (hq : q≠0) (h : Certificate88.validFactors q fs=true) :
    natUnits q fs = massUnits q := by
  unfold massUnits
  rw [← witnessWeight_eq hq h]
  by_cases hc : q.Coprime 6
  · have hv := h
    simp [Certificate88.validFactors,hc,List.all_eq_true] at hv
    have hp (p) (hmem : p∈fs) : 2≤p := ((Certificate83.primeFlag_iff (hv.2 p hmem).1).mp (hv.2 p hmem).2).two_le
    by_cases hd : fs.Nodup
    · unfold natUnits
      rw [if_pos (And.intro hc hd)]
      simp only [Certificate79.witnessWeight,if_pos hc,if_pos hd,List.prod_toFinset _ hd,weight_formula fs hp]
      rw [← mul_div_assoc, Nat.floor_div_natCast]
      norm_cast
    · simp [natUnits,Certificate79.witnessWeight,hc,hd]
  · simp [natUnits,Certificate79.witnessWeight,hc]

/-- Zero terminates the factor list and leaves the remaining prime as its last entry. -/
def decode (q bits : ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([],bits)
  | n+1 =>
    let d := bits%2048
    let tail := bits/2048
    if d=0 then (if q=1 then [] else [q],tail) else
      let rest := decode (q/d) tail n
      (d::rest.1,rest.2)

def scan (lo : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, bits, acc => if bits=0 then some acc else none
  | n+1, bits, acc =>
    let q := lo+n
    let v := if q.Coprime 6 then decode q bits 12 else ([],bits)
    if Certificate88.validFactors q v.1 then scan lo n v.2 (acc+natUnits q v.1) else none

theorem scan_sound (lo n bits acc total : ℕ) (hl : 0<lo) (hs : scan lo n bits acc=some total) :
    acc+blockSum massUnits lo n=total := by
  induction n generalizing bits acc with
  | zero =>
    simp [scan] at hs
    simpa [blockSum] using hs.2
  | succ n ih =>
    let q := lo+n
    let v := if q.Coprime 6 then decode q bits 12 else ([],bits)
    change (if Certificate88.validFactors q v.1 then scan lo n v.2 (acc+natUnits q v.1) else none)=some total at hs
    split at hs
    · rename_i hv
      have h := ih v.2 _ hs
      rw [natUnits_eq (by dsimp [q]; omega) hv] at h
      change acc + (blockSum massUnits lo n+massUnits q)=total
      omega
    · contradiction
end TwinBrunSieve.Certificate90
