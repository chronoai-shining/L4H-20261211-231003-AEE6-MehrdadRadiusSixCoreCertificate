import Mathlib.Data.Nat.Basic

namespace RadiusSix.BitRows

def value (planes : List Nat) (x : Nat) : Nat :=
  match planes with
  | [] => 0
  | plane :: rest => (plane.testBit x).toNat + 2 * value rest x

def columns : Nat := 2 ^ 193 - 1

def less (a b : List Nat) (carry : Nat := 0) : Nat :=
  match a, b with
  | al :: as, bl :: bs =>
    less as bs ((bl &&& (al ^^^ columns)) ||| ((al ^^^ bl ^^^ columns) &&& carry))
  | _, _ => carry

theorem less_at (a b : List Nat) (carry x : Nat) (hx : x < 193)
    (hlen : a.length = b.length) :
    (less a b carry).testBit x = true ↔ value a x < value b x ∨
      (value a x = value b x ∧ carry.testBit x = true) := by
  induction a generalizing b carry with
  | nil => cases b <;> simp_all [less, value]
  | cons al as ih =>
    cases b with
    | nil => simp at hlen
    | cons bl bs =>
      simp only [less, List.length_cons, Nat.succ.injEq] at hlen ⊢
      rw [ih _ _ hlen]
      have hones : columns.testBit x = true := by
        rw [columns, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
        exact hx
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hones, value]
      cases ha : al.testBit x <;> cases hb : bl.testBit x <;>
        cases hc : carry.testBit x <;> simp [*] <;> omega

def add (planes : List Nat) (bits : Nat) : List Nat :=
  if bits = 0 then planes else
  match planes with
  | [] => [bits]
  | plane :: rest => (plane ^^^ bits) :: add rest (plane &&& bits)

theorem add_at (planes : List Nat) (bits x : Nat) :
    value (add planes bits) x = value planes x + (bits.testBit x).toNat := by
  induction planes generalizing bits with
  | nil =>
    by_cases hz : bits = 0
    · simp [add, hz, value]
    · simp [add, hz, value]
  | cons plane rest ih =>
    by_cases hz : bits = 0
    · simp [add, hz, value]
    · simp only [add, ite_eq_right hz, value, ih, Nat.testBit_xor, Nat.testBit_and]
      cases hp : plane.testBit x <;> cases hb : bits.testBit x <;>
        simp [*] <;> omega

def count (masks : List Nat) : List Nat := masks.foldl add (List.replicate 8 0)

theorem count_at (masks : List Nat) (x : Nat) :
    value (count masks) x = (masks.map fun bits => (bits.testBit x).toNat).sum := by
  have aux (acc : List Nat) :
      value (masks.foldl add acc) x =
        value acc x + (masks.map fun bits => (bits.testBit x).toNat).sum := by
    induction masks generalizing acc with
    | nil => simp
    | cons bits rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_at]
      omega
  simpa [count, value, List.replicate_succ] using aux (List.replicate 8 0)

end RadiusSix.BitRows
