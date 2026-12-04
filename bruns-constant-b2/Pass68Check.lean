import Pass68Taylor
import Pass68Tables

namespace TwinBrunSieve.Certificate68
open Certificate43 Certificate44

def lengthBox (i : ℕ) : Box := ⟨5000*(100+i),5000*(101+i)⟩
def frequencyBox (j : ℕ) : Box := ⟨2500*j,2500*(j+1)⟩
def tileIndex (i j : ℕ) := (100+i)*j/80
def tileDomain (k : ℕ) : Box := ⟨1000*k,1000*(k+10)⟩
def piBox : Box := ⟨3141592,3141593⟩

def nested (inner outer : Box) : Bool := decide (outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi)

def verifiedNodes (j : ℕ) : Bool :=
  if j = 0 then nested (point scale 1) (profileNode j)
  else if j = 400 then nested (point scale 0) (profileNode j)
  else
    let k : ℤ := 50*j
    let J := meshProfile k
    decide (0 < (meshSin k).lo ∧ (profileNode j).lo*candidateScale ≤ scale*J.lo ∧
      scale*J.hi ≤ (profileNode j).hi*candidateScale)

def verifiedTile (k : ℕ) : Bool :=
  let A := mul scale piBox (tileDomain k)
  let Z := mul scale A A
  let t := phaseTile k
  nested (padded (polyBox Z 0 0 8)) t.1 && nested (padded (polyBox Z 1 0 8)) t.2

def profileCell (j : ℕ) : Box := ⟨(profileNode (j+1)).lo,(profileNode j).hi⟩
def amplitudeBox (i j : ℕ) : Box :=
  let t := phaseTile (tileIndex i j)
  add (mul scale (mul scale (lengthBox i) (profileCell j)) t.2)
    (mul scale (sub (point scale 1) (frequencyBox j)) t.1)

def cellValid (i j : ℕ) : Bool :=
  decide (tileIndex i j < 1431) &&
    nested (mul scale (lengthBox i) (frequencyBox j)) (tileDomain (tileIndex i j))

def score (i j : ℕ) : ℤ := (radius (amplitudeBox i j))^2

def totalScore (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => totalScore i n + score i n

def checks (p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checks p a n && p (a+n)

theorem checks_sound {p : ℕ → Bool} {a n j : ℕ} (h : checks p a n = true)
    (hj : a ≤ j) (hu : j < a+n) : p j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : j = a+n
    · simpa only [he] using h2
    · exact ih h1 (by omega)

def verifiedRow (i : ℕ) : Bool :=
  checks (cellValid i) 0 400 &&
    decide (2*totalScore i 400 ≤ 400*scale*((lengthBox i).lo+898800))

end TwinBrunSieve.Certificate68
