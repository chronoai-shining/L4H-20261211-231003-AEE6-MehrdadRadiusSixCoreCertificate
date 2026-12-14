import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RadiusSix

open scoped BigOperators

abbrev Point := ℤ × ℤ

def directions : Finset Point :=
  let range := Finset.Icc (-6 : ℤ) 6
  (range.product range).filter fun d =>
    (0 < d.1 ∨ (d.1 = 0 ∧ 0 < d.2)) ∧ Nat.gcd d.1.natAbs d.2.natAbs = 1

def multiplicity (d : Point) : ℕ := 6 / max d.1.natAbs d.2.natAbs

def inHull (p : Point) : Prop :=
  ∃ weights : Point → ℝ,
    (∀ d ∈ directions, 0 ≤ weights d ∧ weights d ≤ (multiplicity d : ℝ)) ∧
    (p.1 : ℝ) = ∑ d ∈ directions, weights d * d.1 ∧
    (p.2 : ℝ) = ∑ d ∈ directions, weights d * d.2

def dot (n p : Point) : ℤ := n.1 * p.1 + n.2 * p.2

def centered (p : Point) : Point := (p.1 - 96, p.2 - 3)

def supportWidth (n : Point) : ℤ :=
  ∑ d ∈ directions, (multiplicity d : ℤ) * |dot n d|

theorem center_x : (∑ d ∈ directions, (multiplicity d : ℤ) * d.1) = 192 := by decide +kernel
theorem center_y : (∑ d ∈ directions, (multiplicity d : ℤ) * d.2) = 6 := by decide +kernel

theorem support_x : supportWidth (1, 0) = 192 := by decide +kernel
theorem support_y : supportWidth (0, 1) = 192 := by decide +kernel

theorem supports_centered {p : Point} (hp : inHull p) (n : Point) :
    2 * |dot n (centered p)| ≤ supportWidth n := by
  obtain ⟨w, hw, hx, hy⟩ := hp
  have hcenterx : (∑ d ∈ directions, (multiplicity d : ℝ) * (d.1 : ℝ)) = 192 := by
    exact_mod_cast center_x
  have hcentery : (∑ d ∈ directions, (multiplicity d : ℝ) * (d.2 : ℝ)) = 6 := by
    exact_mod_cast center_y
  let inner := fun d : Point => (n.1 : ℝ) * d.1 + (n.2 : ℝ) * d.2
  have hexpand :
      2 * (dot n (centered p) : ℝ) =
        ∑ d ∈ directions, (2 * w d - (multiplicity d : ℝ)) * inner d := by
    unfold dot centered
    push_cast
    dsimp only [inner]
    calc
      _ = (n.1 : ℝ) * (2 * (p.1 : ℝ) - 192) + (n.2 : ℝ) * (2 * (p.2 : ℝ) - 6) := by ring
      _ = _ := by
        rw [hx, hy, ← hcenterx, ← hcentery]
        simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d _
        ring
  have hupper :
      |∑ d ∈ directions, (2 * w d - (multiplicity d : ℝ)) * inner d| ≤
        ∑ d ∈ directions, (multiplicity d : ℝ) * |inner d| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro d hd
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply abs_le.mpr
    have hdw := hw d hd
    constructor <;> linarith
  rw [← hexpand, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hupper
  have hsupport : (supportWidth n : ℝ) =
      ∑ d ∈ directions, (multiplicity d : ℝ) * |inner d| := by
    simp [supportWidth, inner, dot, Int.cast_abs]
  rw [← hsupport] at hupper
  exact_mod_cast hupper

theorem centered_box {p : Point} (hp : inHull p) :
    (-96 ≤ (centered p).1 ∧ (centered p).1 ≤ 96) ∧
      (-96 ≤ (centered p).2 ∧ (centered p).2 ≤ 96) := by
  have hx := supports_centered hp (1, 0)
  have hy := supports_centered hp (0, 1)
  simp only [support_x, dot, one_mul, zero_mul, add_zero] at hx
  simp only [support_y, dot, one_mul, zero_mul, zero_add] at hy
  have hx' := abs_le.mp (show |(centered p).1| ≤ 96 by omega)
  have hy' := abs_le.mp (show |(centered p).2| ≤ 96 by omega)
  exact ⟨hx',hy'⟩

end RadiusSix
