INT = '''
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
'''
NAT = '''
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
      let y := (x + n / x) / 2
      if y < x then isqrtAux fuel n y else x
def checkPairN (m d : Nat) : Bool :=
  let A := 3 * d * d + 2 * d
  let B := 4 * m * (d * d * d + d * d + 12)
  Nat.blt (A * A) B ||
    (let D := A * A - B
     let S := isqrtAux 64 D (A + 1)
     Nat.ble (S * S) D && Nat.blt D ((S + 1) * (S + 1)) && (!(Nat.beq (S * S) D) || false))
def checkRangeN (m lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkPairN m (lo + n) && checkRangeN m lo n
'''
import os
os.makedirs('B', exist_ok=True)
for N in (5, 50, 300):
    open(f'B/int_{N}.lean','w').write(INT + f'\ntheorem t : checkRange 30 3000 {N} = true := by decide +kernel\n')
    open(f'B/nat_{N}.lean','w').write(NAT + f'\ntheorem t : checkRangeN 30 3000 {N} = true := by decide +kernel\n')
