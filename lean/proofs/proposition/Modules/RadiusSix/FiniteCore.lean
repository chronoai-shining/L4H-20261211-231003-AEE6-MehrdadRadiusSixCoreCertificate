import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Max

namespace RadiusSix

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- The closed neighborhoods of all chosen points meet the same threshold. -/
def IsCore (threshold : ℕ) (ball : V → Finset V) (chosen : Finset V) : Prop :=
  chosen.Nonempty ∧ ∀ p ∈ chosen, threshold ≤ (chosen ∩ ball p).card

theorem survives_delete {threshold : ℕ} {ball : V → Finset V}
    {chosen available : Finset V} {p : V}
    (hcore : IsCore threshold ball chosen) (hsub : chosen ⊆ available)
    (hdegree : (available ∩ ball p).card < threshold) :
    chosen ⊆ available.erase p := by
  intro x hx
  refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
  intro hxp
  subst x
  have hinter : chosen ∩ ball p ⊆ available ∩ ball p := by
    intro q hq
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_inter.mpr ⟨hsub ha,hb⟩
  have hle := Finset.card_le_card hinter
  exact (not_lt_of_ge ((hcore.2 p hx).trans hle)) hdegree

theorem erase_all_possible {threshold : ℕ} {ball : V → Finset V}
    {chosen available : Finset V}
    (hcore : IsCore threshold ball chosen) (hsub : chosen ⊆ available) :
    ∀ deletions : List V,
      (∀ i : Fin deletions.length,
        (((deletions.take i.val).foldl Finset.erase available) ∩ ball deletions[i]).card
          < threshold) →
      chosen ⊆ deletions.foldl Finset.erase available := by
  intro deletions
  induction deletions generalizing available with
  | nil =>
    intro _
    exact hsub
  | cons p rest ih =>
    intro h
    have hfirst : (available ∩ ball p).card < threshold := by
      simpa using h (0 : Fin (rest.length + 1))
    have hsub' := survives_delete hcore hsub hfirst
    apply ih hsub'
    intro i
    simpa using h i.succ

theorem forces_neighbors {threshold : ℕ} {ball : V → Finset V}
    {chosen available : Finset V} {p : V}
    (hcore : IsCore threshold ball chosen) (hsub : chosen ⊆ available)
    (hp : p ∈ chosen) (hdegree : (available ∩ ball p).card = threshold) :
    available ∩ ball p ⊆ chosen := by
  have hle : chosen ∩ ball p ⊆ available ∩ ball p := by
    intro q hq
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_inter.mpr ⟨hsub ha,hb⟩
  have heq : chosen ∩ ball p = available ∩ ball p :=
    Finset.eq_of_subset_of_card_le hle (hdegree ▸ hcore.2 p hp)
  simpa only [← heq] using Finset.inter_subset_left (s₁ := chosen) (s₂ := ball p)

omit [DecidableEq V] in
theorem sector_bound {selected allowed : Finset V} {coefficient : V → ℤ}
    (hsub : selected ⊆ allowed)
    (hlower : 387 ≤ ∑ q ∈ selected, coefficient q)
    (hover : (∑ q ∈ allowed, max 0 (coefficient q - 17)) = 42) :
    21 ≤ selected.card := by
  have hterm (q : V) : coefficient q ≤ 17 + max 0 (coefficient q - 17) := by
    have h := le_max_right 0 (coefficient q - 17)
    omega
  have h1 := Finset.sum_le_sum fun q (_ : q ∈ selected) => hterm q
  rw [Finset.sum_add_distrib, Finset.sum_const, Int.nsmul_eq_mul] at h1
  have h2 : (∑ q ∈ selected, max 0 (coefficient q - 17)) ≤
      ∑ q ∈ allowed, max 0 (coefficient q - 17) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => le_max_left _ _)
  omega

end RadiusSix
