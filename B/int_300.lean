
def deltaFast (m d : Int) : Int :=
  (3 * d * d + 2 * d) * (3 * d * d + 2 * d) - 4 * m * (d * d * d + d * d + 12)
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
      let y := (x + n / x) / 2
      if y < x then isqrtAux fuel n y else x
def rootR (d rem r : Int) : Bool :=
  decide (rem ≠ 0) || decide (r - d ≤ 0) || decide (15 * (r - d) ≤ d * d) ||
    decide (r = 6) || decide (r = 49)
def rootOK (m d num : Int) : Bool := rootR d (num % (2 * m)) (num / (2 * m))
def checkWith (m d S : Int) : Bool :=
  decide (0 ≤ S) && decide (S * S ≤ deltaFast m d) && decide (deltaFast m d < (S + 1) * (S + 1)) &&
    (decide (S * S ≠ deltaFast m d) ||
      (rootOK m d (3 * d * d + 2 * d + S) && rootOK m d (3 * d * d + 2 * d - S)))
def checkPair (m d : Int) : Bool :=
  decide (deltaFast m d < 0) ||
    checkWith m d (isqrtAux 64 (deltaFast m d).toNat (3 * d * d + 2 * d + 1).toNat : Int)
def checkRange (m lo : Int) : Nat → Bool
  | 0 => true
  | n + 1 => checkPair m (lo + n) && checkRange m lo n

theorem t : checkRange 30 3000 300 = true := by decide +kernel
