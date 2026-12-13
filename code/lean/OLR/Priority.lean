import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Cases

/-!
# Group B: fee priority under binding capacity (Corollary 25)
-/

open Finset

namespace OLR

variable {ι : Type*} [DecidableEq ι]

/-- The priority property of a fee-priority rule: an excluded element never has a strictly higher
fee than an included one. -/
def Priority (W I : Finset ι) (fee : ι → ℝ) : Prop :=
  ∀ w ∈ W \ I, ∀ w' ∈ I, ¬ (fee w > fee w')

/-- **B1.** With `B - 1` strictly higher-fee wrappers `F` present, the higher of the two designated
wrappers is included and the lower is excluded. Needs `B ≥ 1` (so that `B - 1` is the true count). -/
theorem B1_priority (W F I : Finset ι) (fee : ι → ℝ) (B : ℕ) (hB : 1 ≤ B) (u u' : ι)
    (hIW : I ⊆ W) (hIcard : I.card = min B W.card) (hprio : Priority W I fee)
    (hW : W = insert u (insert u' F)) (huu' : u ≠ u') (hu : u ∉ F) (hu' : u' ∉ F)
    (hFcard : F.card = B - 1) (hF : ∀ w ∈ F, fee w > fee u) (hfee : fee u > fee u') :
    u ∈ I ∧ u' ∉ I := by
  have hWcard : W.card = B + 1 := by
    rw [hW, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hu', hFcard]
    · omega
    · simp [huu', hu]
  have hIB : I.card = B := by rw [hIcard, hWcard]; omega
  have hdiff : (W \ I).card = 1 := by
    rw [Finset.card_sdiff_of_subset hIW, hWcard, hIB]; omega
  -- `u'` is excluded
  have hu'I : u' ∉ I := by
    intro hu'I
    obtain ⟨w0, hw0⟩ : (W \ I).Nonempty := by
      rw [← Finset.card_pos, hdiff]; omega
    have hw0W : w0 ∈ W := (Finset.mem_sdiff.mp hw0).1
    have := hprio w0 hw0 u' hu'I
    rw [hW] at hw0W
    simp only [Finset.mem_insert] at hw0W
    rcases hw0W with rfl | rfl | h
    · exact this hfee
    · exact (Finset.mem_sdiff.mp hw0).2 hu'I
    · exact this (lt_trans hfee (hF _ h))
  refine ⟨?_, hu'I⟩
  by_contra huI
  have hu'W : u' ∈ W := by rw [hW]; simp
  have huW : u ∈ W := by rw [hW]; simp
  have hsub : ({u, u'} : Finset ι) ⊆ W \ I := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨huW, huI⟩
    · exact Finset.mem_sdiff.mpr ⟨hu'W, hu'I⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair huu', hdiff] at this
  omega

/-- **B2 (static swap gap is 1).** In world 0 the two designated fees are `(fee u, fee u')`, in
world 1 they are swapped, `F` and the capacity are unchanged. The inclusion indicator of `u` is `1`
in world 0 and `0` in world 1. -/
theorem B2_swap_gap (W F I0 I1 : Finset ι) (fee : ι → ℝ) (B : ℕ) (hB : 1 ≤ B) (u u' : ι)
    (hW : W = insert u (insert u' F)) (huu' : u ≠ u') (hu : u ∉ F) (hu' : u' ∉ F)
    (hFcard : F.card = B - 1) (hF : ∀ w ∈ F, fee w > fee u) (hfee : fee u > fee u')
    (hI0W : I0 ⊆ W) (hI0card : I0.card = min B W.card) (hprio0 : Priority W I0 fee)
    (hI1W : I1 ⊆ W) (hI1card : I1.card = min B W.card)
    (hprio1 : Priority W I1 (fee ∘ Equiv.swap u u')) :
    (if u ∈ I0 then (1 : ℝ) else 0) = 1 ∧ (if u ∈ I1 then (1 : ℝ) else 0) = 0 := by
  have h0 := B1_priority W F I0 fee B hB u u' hI0W hI0card hprio0 hW huu' hu hu' hFcard hF hfee
  have hW' : W = insert u' (insert u F) := by
    rw [hW]; ext x; simp only [Finset.mem_insert]; tauto
  have hFswap : ∀ w ∈ F, (fee ∘ Equiv.swap u u') w > (fee ∘ Equiv.swap u u') u' := by
    intro w hw
    have h1 : w ≠ u := fun h => hu (h ▸ hw)
    have h2 : w ≠ u' := fun h => hu' (h ▸ hw)
    simp only [Function.comp, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact hF w hw
  have hfee' : (fee ∘ Equiv.swap u u') u' > (fee ∘ Equiv.swap u u') u := by
    simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hfee
  have h1 := B1_priority W F I1 (fee ∘ Equiv.swap u u') B hB u' u hI1W hI1card hprio1 hW' huu'.symm
    hu' hu hFcard hFswap hfee'
  refine ⟨by simp [h0.1], by simp [h1.2]⟩

end OLR
