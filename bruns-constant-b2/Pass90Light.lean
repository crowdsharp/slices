import Pass83Tally

namespace TwinBrunSieve.Certificate90Light

def valid (q : ℕ) (fs : List ℕ) : Bool :=
  !decide (q.Coprime 6) || (decide (fs.prod=q) && fs.all (fun p =>
    decide (p≤9699692) && Certificate83.primeFlag p))

def den (fs : List ℕ) : ℕ := (fs.map (fun p => p-2)).prod

def units (q : ℕ) (fs : List ℕ) : ℕ :=
  if q.Coprime 6 ∧ fs.Nodup then (10^16)*2^fs.length/den fs else 0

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
    if valid q v.1 then scan lo n v.2 (acc+units q v.1) else none

inductive Evidence : ℕ → ℕ → ℕ → Prop where
  | leaf (lo n bits total : ℕ) (h : scan lo n bits 0 = some total) : Evidence lo n total
  | join {lo a b x y : ℕ} : Evidence lo a x → Evidence (lo+a) b y → Evidence lo (a+b) (x+y)
end TwinBrunSieve.Certificate90Light
