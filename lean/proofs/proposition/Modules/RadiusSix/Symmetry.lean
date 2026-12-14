import RadiusSix.Ball

namespace RadiusSix

def reflect (flag : Bool) (x : ℤ) : ℤ := if flag then -x else x

def symmetry (swap sx sy : Bool) (p : Point) : Point :=
  if swap then (reflect sx p.2, reflect sy p.1) else (reflect sx p.1, reflect sy p.2)

theorem symmetry_injective (swap sx sy : Bool) : Function.Injective (symmetry swap sx sy) := by
  intro p q h
  cases swap <;> cases sx <;> cases sy <;>
    simp [symmetry, reflect, Prod.ext_iff] at h ⊢ <;> tauto

def symmetryEmb (swap sx sy : Bool) : Point ↪ Point :=
  ⟨symmetry swap sx sy, symmetry_injective swap sx sy⟩

theorem mem_ball_symmetry (swap sx sy : Bool) (p q : Point) :
    symmetry swap sx sy q ∈ ball (symmetry swap sx sy p) ↔ q ∈ ball p := by
  rw [mem_ball, mem_ball]
  cases swap <;> cases sx <;> cases sy <;> simp [symmetry, reflect] <;> omega

theorem ball_map_symmetry (swap sx sy : Bool) (p : Point) :
    (ball p).map (symmetryEmb swap sx sy) = ball (symmetry swap sx sy p) := by
  have inv (q : Point) : ∃ r, symmetry swap sx sy r = q := by
    cases swap <;> cases sx <;> cases sy
    · exact ⟨q,rfl⟩
    · exact ⟨(q.1,-q.2),by simp [symmetry,reflect]⟩
    · exact ⟨(-q.1,q.2),by simp [symmetry,reflect]⟩
    · exact ⟨(-q.1,-q.2),by simp [symmetry,reflect]⟩
    · exact ⟨(q.2,q.1),by simp [symmetry,reflect]⟩
    · exact ⟨(-q.2,q.1),by simp [symmetry,reflect]⟩
    · exact ⟨(q.2,-q.1),by simp [symmetry,reflect]⟩
    · exact ⟨(-q.2,-q.1),by simp [symmetry,reflect]⟩
  ext q
  obtain ⟨r,rfl⟩ := inv q
  rw [mem_ball_symmetry]
  constructor
  · intro h
    obtain ⟨x,hx,heq⟩ := Finset.mem_map.mp h
    have hr : x = r := symmetry_injective swap sx sy heq
    exact hr ▸ hx
  · intro h
    exact Finset.mem_map.mpr ⟨r,h,rfl⟩

def canonical (p : Point) : Point :=
  (min (p.1.natAbs : ℤ) (p.2.natAbs : ℤ),
    max (p.1.natAbs : ℤ) (p.2.natAbs : ℤ))

theorem canonical_symmetry (swap sx sy : Bool) (p : Point) :
    canonical (symmetry swap sx sy p) = canonical p := by
  cases swap <;> cases sx <;> cases sy <;>
    simp [canonical, symmetry, reflect, min_comm, max_comm]

theorem canonical_in_orbit (p : Point) :
    ∃ swap sx sy : Bool, symmetry swap sx sy p = canonical p := by
  have hx : reflect (decide (p.1 < 0)) p.1 = (p.1.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    by_cases h : p.1 < 0 <;> simp [reflect, h, abs_of_neg, abs_of_nonneg, le_of_not_gt]
  have hy : reflect (decide (p.2 < 0)) p.2 = (p.2.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    by_cases h : p.2 < 0 <;> simp [reflect, h, abs_of_neg, abs_of_nonneg, le_of_not_gt]
  by_cases h : (p.1.natAbs : ℤ) ≤ (p.2.natAbs : ℤ)
  · exact ⟨false,decide (p.1 < 0),decide (p.2 < 0),
      by
        change (reflect (decide (p.1 < 0)) p.1, reflect (decide (p.2 < 0)) p.2) = _
        rw [hx,hy,canonical,min_eq_left h,max_eq_right h]⟩
  · have h' := le_of_not_ge h
    exact ⟨true,decide (p.2 < 0),decide (p.1 < 0),
      by
        change (reflect (decide (p.2 < 0)) p.2, reflect (decide (p.1 < 0)) p.1) = _
        rw [hx,hy,canonical,min_eq_right h',max_eq_left h']⟩

end RadiusSix
