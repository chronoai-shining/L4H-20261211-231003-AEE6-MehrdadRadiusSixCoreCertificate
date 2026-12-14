import RadiusSix.Grid
import RadiusSix.RankRows

namespace RadiusSix

open BitRows

def zeroRanks : List ℕ := List.replicate 10 0

def readRankPlanes (y : ℤ) : List ℕ :=
  if 0 ≤ y ∧ y < 193 then rankPlanes[y.toNat]! else zeroRanks

def alignedRanks (y : ℤ) (dx : ℕ) : List ℕ :=
  (readRankPlanes y).map (· >>> dx)

def lowerMask (y : Fin 193) (center : List ℕ) (dy dx : Fin 13) : ℕ :=
  less (alignedRanks ((y.val : ℤ) + (dy.val : ℤ) - 6) dx.val) center

def countsBelow (y : Fin 193) (center : List ℕ) : List ℕ :=
  count ((List.finRange 13).flatMap fun dy =>
    (List.finRange 13).map fun dx => lowerMask y center dy dx)

def lowerCutoff : List ℕ := [columns, 0, columns, 0, columns, 0, columns, 0]

def rowNeeded (y : Fin 193) : ℕ :=
  let cut := cutAt y
  let lo := (cut.left + 96).toNat
  let hi := (cut.right + 96).toNat
  let interval := (2 ^ (hi + 1 - lo) - 1) <<< lo
  if rowY y = seed.2 then interval ^^^ 1 else interval

def peelRowCheck (y : Fin 193) : Prop :=
  let center := alignedRanks (y.val : ℤ) 6
  let positive := less zeroRanks center
  let counts := countsBelow y center
  counts.length = 8 ∧
    rowNeeded y &&& ((positive ^^^ columns) ||| less counts lowerCutoff) = 0

instance (y : Fin 193) : Decidable (peelRowCheck y) := by
  unfold peelRowCheck
  infer_instance

end RadiusSix
