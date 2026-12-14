import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import RadiusSix.Grid
import RadiusSix.FiniteCore
import RadiusSix.PeelCertificate

namespace RadiusSix

open BitRows

def pointRank (p : Point) : ℕ :=
  value (readRankPlanes (p.2 + 96)) (p.1 + 102).toNat

def offsetPoint (p : Point) : (Fin 13 × Fin 13) ↪ Point where
  toFun o := (p.1 + (o.1.val : ℤ) - 6, p.2 + (o.2.val : ℤ) - 6)
  inj' := by
    intro a b h
    apply Prod.ext
    · apply Fin.ext
      have h' := congrArg Prod.fst h
      dsimp at h'
      omega
    · apply Fin.ext
      have h' := congrArg Prod.snd h
      dsimp at h'
      omega

def ball (p : Point) : Finset Point := Finset.univ.map (offsetPoint p)

private def countOffsets (f : Fin 13 → ℕ) : ℕ :=
  ((List.finRange 13).map f).sum

private theorem countOffsets_eq (f : Fin 13 → ℕ) : countOffsets f = ∑ a, f a := by
  rw [countOffsets, ← List.ofFn_eq_map, List.sum_ofFn]

def gridPoint (x y : Fin 193) : Point := (rowY x, rowY y)

def inRow (p : Point) (y : Fin 193) : Prop :=
  (cutAt y).left ≤ p.1 ∧ p.1 ≤ (cutAt y).right

instance (p : Point) (y : Fin 193) : Decidable (inRow p y) := by
  unfold inRow
  infer_instance

theorem grid_covers_hull (p : Point) (hp : inHull p) :
    ∃ x y : Fin 193, centered p = gridPoint x y ∧ inRow (gridPoint x y) y := by
  obtain ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ := centered_box hp
  let x : Fin 193 := ⟨((centered p).1 + 96).toNat, by omega⟩
  let y : Fin 193 := ⟨((centered p).2 + 96).toNat, by omega⟩
  have hx : (centered p).1 = rowY x := by unfold rowY x; dsimp; omega
  have hy : (centered p).2 = rowY y := by unfold rowY y; dsimp; omega
  have heq : centered p = gridPoint x y := Prod.ext hx hy
  refine ⟨x,y,heq,?_⟩
  rw [← heq]
  exact supports_row hp y hy

private theorem storedRank_length : ∀ y : Fin 193, (rankPlanes[y.val]!).length = 10 := by
  decide +kernel

private theorem readRankPlanes_length (y : ℤ) : (readRankPlanes y).length = 10 := by
  unfold readRankPlanes
  split
  · rename_i hy
    exact storedRank_length ⟨y.toNat, by omega⟩
  · rfl

private theorem alignedRanks_length (y : ℤ) (dx : ℕ) :
    (alignedRanks y dx).length = 10 := by
  simp [alignedRanks, readRankPlanes_length]

private theorem shifted_value (planes : List ℕ) (offset x : ℕ) :
    value (planes.map (· >>> offset)) x = value planes (offset + x) := by
  induction planes with
  | nil => rfl
  | cons plane rest ih => simp [value, ih]

private theorem row_rank (x y : Fin 193) :
    value (alignedRanks (y.val : ℤ) 6) x.val = pointRank (gridPoint x y) := by
  rw [alignedRanks, shifted_value]
  have hx : ((rowY x) + 102).toNat = 6 + x.val := by unfold rowY; omega
  have hy : rowY y + 96 = (y.val : ℤ) := by unfold rowY; omega
  unfold gridPoint pointRank
  dsimp only
  rw [hx, hy]

private theorem neighbor_rank (x y : Fin 193) (dy dx : Fin 13) :
    value (alignedRanks ((y.val : ℤ) + (dy.val : ℤ) - 6) dx.val) x.val =
      pointRank (offsetPoint (gridPoint x y) (dx,dy)) := by
  rw [alignedRanks, shifted_value]
  change _ = value (readRankPlanes (rowY y + (dy.val : ℤ) - 6 + 96))
    (rowY x + (dx.val : ℤ) - 6 + 102).toNat
  have hx : (rowY x + (dx.val : ℤ) - 6 + 102).toNat = dx.val + x.val := by
    unfold rowY
    omega
  have hy : rowY y + (dy.val : ℤ) - 6 + 96 = (y.val : ℤ) + (dy.val : ℤ) - 6 := by
    unfold rowY
    omega
  rw [hx, hy]

private theorem lowerMask_at (x y : Fin 193) (dy dx : Fin 13) :
    (lowerMask y (alignedRanks (y.val : ℤ) 6) dy dx).testBit x.val = true ↔
      pointRank (offsetPoint (gridPoint x y) (dx,dy)) < pointRank (gridPoint x y) := by
  rw [lowerMask, less_at _ _ 0 x.val x.isLt (by simp [alignedRanks_length]),
    row_rank, neighbor_rank]
  simp

private theorem list_sum_flatMap {α : Type} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.sum_append, ih]

private theorem countsBelow_at (x y : Fin 193) :
    value (countsBelow y (alignedRanks (y.val : ℤ) 6)) x.val =
      ((ball (gridPoint x y)).filter (fun q => pointRank q < pointRank (gridPoint x y))).card := by
  rw [countsBelow, count_at, List.map_flatMap, list_sum_flatMap, ← List.ofFn_eq_map,
    List.sum_ofFn]
  rw [ball, Finset.filter_map, Finset.card_map, Finset.card_filter, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro dy _
  simp only [List.map_ofFn, ← List.ofFn_eq_map, List.sum_ofFn, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro dx _
  change ((lowerMask y (alignedRanks (y.val : ℤ) 6) dy dx).testBit x.val).toNat =
    if pointRank (offsetPoint (gridPoint x y) (dx,dy)) < pointRank (gridPoint x y) then 1 else 0
  split
  · rename_i h
    simp [(lowerMask_at x y dy dx).mpr h]
  · rename_i h
    have hbit : (lowerMask y (alignedRanks (y.val : ℤ) 6) dy dx).testBit x.val = false :=
      Bool.eq_false_iff.mpr (fun ht => h ((lowerMask_at x y dy dx).mp ht))
    simp [hbit]

private theorem needed_at (x y : Fin 193) (hrow : inRow (gridPoint x y) y)
    (hseed : gridPoint x y ≠ seed) : (rowNeeded y).testBit x.val = true := by
  have hlo : ((cutAt y).left + 96).toNat ≤ x.val := by
    have h := hrow.1
    change (cutAt y).left ≤ (x.val : ℤ) - 96 at h
    omega
  have hhi : x.val ≤ ((cutAt y).right + 96).toNat := by
    have h := hrow.2
    change (x.val : ℤ) - 96 ≤ (cutAt y).right at h
    omega
  have hinterval :
      (((2 ^ (((cutAt y).right + 96).toNat + 1 - ((cutAt y).left + 96).toNat) - 1) <<<
        ((cutAt y).left + 96).toNat)).testBit x.val = true := by
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold rowNeeded
  dsimp only
  split
  · rename_i hy
    have hn : x.val ≠ 0 := by
      intro hx
      apply hseed
      exact Prod.ext (by change (x.val : ℤ) - 96 = -96; simp [hx]) hy
    have hb : (1 : ℕ).testBit x.val = false := by
      rw [show (1 : ℕ) = 2 ^ 0 by decide, Nat.testBit_two_pow]
      simp [Ne.symm hn]
    simp only [Nat.testBit_xor, hinterval, hb, Bool.xor_false]
  · exact hinterval

theorem lower_neighbors_of_checked_row (x y : Fin 193) (hrow : inRow (gridPoint x y) y)
    (hseed : gridPoint x y ≠ seed) (hcheck : peelRowCheck y) :
    85 ≤ ((ball (gridPoint x y)).filter (fun q => pointRank q < pointRank (gridPoint x y))).card := by
  obtain ⟨hlen, hbits⟩ := hcheck
  have hbit := congrArg (fun w : ℕ => w.testBit x.val) hbits
  have hfalse : (less (countsBelow y (alignedRanks (y.val : ℤ) 6)) lowerCutoff).testBit x.val =
      false := by
    simp only [Nat.testBit_and, Nat.testBit_or, needed_at x y hrow hseed, Bool.true_and,
      Nat.zero_testBit, Bool.or_eq_false_iff] at hbit
    exact hbit.2
  have hc : value lowerCutoff x.val = 85 := by
    have hx : columns.testBit x.val = true := by
      rw [columns, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact x.isLt
    simp [lowerCutoff, value, hx]
  rw [← countsBelow_at]
  apply le_of_not_gt
  intro hlt
  rw [← hc] at hlt
  have ht := (less_at _ _ 0 x.val x.isLt hlen).mpr (Or.inl hlt)
  exact Bool.noConfusion (hfalse.symm.trans ht)

theorem seed_mem_of_checked_rows {chosen : Finset Point} (hcore : IsCore 85 ball chosen)
    (hgrid : ∀ p ∈ chosen, ∃ x y : Fin 193, p = gridPoint x y ∧ inRow (gridPoint x y) y)
    (hrows : ∀ y, peelRowCheck y) : seed ∈ chosen := by
  by_contra hseed
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image chosen pointRank hcore.1
  let lower := (ball p).filter (fun q => pointRank q < pointRank p)
  have hcount : 85 ≤ lower.card := by
    obtain ⟨x, y, hxy, hrow⟩ := hgrid p hp
    have hpseed : p ≠ seed := fun he => hseed (he ▸ hp)
    dsimp only [lower]
    rw [hxy] at hpseed ⊢
    exact lower_neighbors_of_checked_row x y hrow hpseed (hrows y)
  have hdis : Disjoint lower (chosen ∩ ball p) := by
    apply Finset.disjoint_left.mpr
    intro q hq hqb
    exact (not_lt_of_ge (hpmin q (Finset.mem_inter.mp hqb).1)) (Finset.mem_filter.mp hq).2
  have hsub : lower ∪ (chosen ∩ ball p) ⊆ ball p :=
    Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_right
  have hsum := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hsum
  have hball : (ball p).card = 169 := by
    simp [ball, Fintype.card_prod]
  have hcorep := hcore.2 p hp
  omega

end RadiusSix
