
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

theorem t : checkRangeN 30 3000 300 = true := by decide +kernel
