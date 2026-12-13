import OLR.Stat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Group D: the order-induced option (Proposition 34)
-/

open Finset BigOperators

set_option linter.deprecated false
set_option linter.unusedVariables false

namespace OLR

variable {X O : Type*} [Fintype X] [Fintype O]

/-- Gain of a rule `a`. -/
noncomputable def gain (π : X → ℝ) (K : X → O → ℝ) (d : X → ℝ) (a : O → ℝ) : ℝ :=
  ∑ x, π x * d x * (∑ o, K x o * a o) - max 0 (∑ x, π x * d x)

/-- `E[d⁺]` and `E[d⁻]` on the content space. -/
noncomputable def Ep (π : X → ℝ) (d : X → ℝ) : ℝ := ∑ x, π x * max (d x) 0
noncomputable def Em (π : X → ℝ) (d : X → ℝ) : ℝ := ∑ x, π x * max (-(d x)) 0

/-- Standing hypotheses of Proposition 34. -/
structure Setting (π : X → ℝ) (K : X → O → ℝ) (ε : ℝ) : Prop where
  hπ : IsProb π
  hK : ∀ x, IsProb (K x)
  htv : ∀ x x', 0 < π x → 0 < π x' → tv (K x) (K x') ≤ ε

/-- **D1.** -/
theorem D1 {π : X → ℝ} {K : X → O → ℝ} {ε : ℝ} (S : Setting π K ε) {x x' : X}
    (hx : 0 < π x) (hx' : 0 < π x') (a : O → ℝ) (ha0 : ∀ o, 0 ≤ a o) (ha1 : ∀ o, a o ≤ 1) :
    |∑ o, (K x o - K x' o) * a o| ≤ ε :=
  (A0_le_tv (K x) (K x') a (by rw [(S.hK x).2, (S.hK x').2]) ha0 ha1).trans (S.htv x x' hx hx')

lemma kx_bounds {π : X → ℝ} {K : X → O → ℝ} {ε : ℝ} (S : Setting π K ε) (a : O → ℝ)
    (ha0 : ∀ o, 0 ≤ a o) (ha1 : ∀ o, a o ≤ 1) (x : X) :
    0 ≤ ∑ o, K x o * a o ∧ ∑ o, K x o * a o ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun o _ => mul_nonneg ((S.hK x).1 o) (ha0 o)
  · calc ∑ o, K x o * a o ≤ ∑ o, K x o * 1 :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ha1 o) ((S.hK x).1 o)
      _ = 1 := by simp [(S.hK x).2]

lemma sum_pd_eq (π d : _ → ℝ) : ∑ x : X, π x * d x = Ep π d - Em π d := by
  unfold Ep Em
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub]
  congr 1
  rcases le_total 0 (d x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma exists_support {π : X → ℝ} (hπ : IsProb π) : ∃ x, 0 < π x := by
  by_contra h
  push Not at h
  have : ∑ x, π x = 0 :=
    Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hπ.1 x)
  rw [hπ.2] at this; norm_num at this

/-- **D2.** Main bound. -/
theorem D2 {π : X → ℝ} {K : X → O → ℝ} {ε : ℝ} (S : Setting π K ε) (d : X → ℝ)
    (a : O → ℝ) (ha0 : ∀ o, 0 ≤ a o) (ha1 : ∀ o, a o ≤ 1) :
    gain π K d a ≤ ε * min (Ep π d) (Em π d) := by
  classical
  set k : X → ℝ := fun x => ∑ o, K x o * a o with hk
  have hkb := kx_bounds S a ha0 ha1
  have hkk : ∀ x x', 0 < π x → 0 < π x' → |k x - k x'| ≤ ε := fun x x' hx hx' => by
    have := D1 S hx hx' a ha0 ha1
    simp only [hk]
    rwa [show ∑ o, K x o * a o - ∑ o, K x' o * a o = ∑ o, (K x o - K x' o) * a o by
      simp only [sub_mul, Finset.sum_sub_distrib]]
  have hπ0 := S.hπ.1
  obtain ⟨x1, hx1⟩ := exists_support S.hπ
  set Sup := univ.filter (fun x : X => 0 < π x) with hSup
  have hSne : Sup.Nonempty := ⟨x1, by simp [hSup, hx1]⟩
  have hsum : ∑ x, π x * d x = Ep π d - Em π d := sum_pd_eq π d
  have hg : gain π K d a = ∑ x, π x * (d x * k x) - max 0 (Ep π d - Em π d) := by
    unfold gain; rw [← hsum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by simp only [hk]; ring
  -- termwise bounds
  have hterm1 : ∀ (x : X) (δ : ℝ), (0 < π x → 0 ≤ δ ∧ δ ≤ ε) →
      π x * (-(d x) * δ) ≤ π x * (ε * max (-(d x)) 0) := by
    intro x δ h
    rcases (hπ0 x).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · obtain ⟨hδ0, hδε⟩ := h h0
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      have hm : 0 ≤ max (-(d x)) 0 := le_max_right _ _
      calc -(d x) * δ ≤ max (-(d x)) 0 * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0
        _ ≤ max (-(d x)) 0 * ε := mul_le_mul_of_nonneg_left hδε hm
        _ = ε * max (-(d x)) 0 := by ring
  have hterm2 : ∀ (x : X) (δ : ℝ), (0 < π x → 0 ≤ δ ∧ δ ≤ ε) →
      π x * (d x * δ) ≤ π x * (ε * max (d x) 0) := by
    intro x δ h
    rcases (hπ0 x).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · obtain ⟨hδ0, hδε⟩ := h h0
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      have hm : 0 ≤ max (d x) 0 := le_max_right _ _
      calc d x * δ ≤ max (d x) 0 * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0
        _ ≤ max (d x) 0 * ε := mul_le_mul_of_nonneg_left hδε hm
        _ = ε * max (d x) 0 := by ring
  by_cases hcase : 0 ≤ Ep π d - Em π d
  · -- case `E d ≥ 0`
    obtain ⟨x0, hx0S, hx0max⟩ := Finset.exists_max_image Sup k hSne
    have hx0 : 0 < π x0 := by simpa [hSup] using hx0S
    have hδ : ∀ x, 0 < π x → 0 ≤ k x0 - k x ∧ k x0 - k x ≤ ε := fun x hx =>
      ⟨by have := hx0max x (by simp [hSup, hx]); linarith,
       by have := hkk x0 x hx0 hx; exact (abs_le.mp this).1 |> fun h => by linarith [(abs_le.mp this).2]⟩
    have h1 : ∑ x, π x * (d x * k x) - (Ep π d - Em π d)
        = ∑ x, π x * (-(d x) * (k x0 - k x)) + (k x0 - 1) * (Ep π d - Em π d) := by
      rw [← hsum]
      have : ∑ x, π x * (-(d x) * (k x0 - k x)) = -(k x0) * ∑ x, π x * d x + ∑ x, π x * (d x * k x) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [this]; ring
    have h2 : ∑ x, π x * (-(d x) * (k x0 - k x)) ≤ ε * Em π d := by
      calc _ ≤ ∑ x, π x * (ε * max (-(d x)) 0) :=
            Finset.sum_le_sum fun x _ => hterm1 x _ (hδ x)
        _ = ε * Em π d := by
            unfold Em; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
    have h3 : (k x0 - 1) * (Ep π d - Em π d) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [(hkb x0).2]) hcase
    have hmin : min (Ep π d) (Em π d) = Em π d := min_eq_right (by linarith)
    rw [hg, max_eq_right hcase, hmin]
    linarith
  · -- case `E d < 0`
    push Not at hcase
    obtain ⟨x0, hx0S, hx0min⟩ := Finset.exists_min_image Sup k hSne
    have hx0 : 0 < π x0 := by simpa [hSup] using hx0S
    have hδ : ∀ x, 0 < π x → 0 ≤ k x - k x0 ∧ k x - k x0 ≤ ε := fun x hx =>
      ⟨by have := hx0min x (by simp [hSup, hx]); linarith,
       by have := hkk x x0 hx hx0; exact (abs_le.mp this).2⟩
    have h1 : ∑ x, π x * (d x * k x)
        = ∑ x, π x * (d x * (k x - k x0)) + k x0 * (Ep π d - Em π d) := by
      rw [← hsum]
      have : ∑ x, π x * (d x * (k x - k x0)) = ∑ x, π x * (d x * k x) - k x0 * ∑ x, π x * d x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [this]; ring
    have h2 : ∑ x, π x * (d x * (k x - k x0)) ≤ ε * Ep π d := by
      calc _ ≤ ∑ x, π x * (ε * max (d x) 0) :=
            Finset.sum_le_sum fun x _ => hterm2 x _ (hδ x)
        _ = ε * Ep π d := by
            unfold Ep; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
    have h3 : k x0 * (Ep π d - Em π d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hkb x0).1 hcase.le
    have hmin : min (Ep π d) (Em π d) = Ep π d := min_eq_left (by linarith)
    rw [hg, max_eq_left hcase.le, hmin]
    linarith

/-- **D3.** Oscillation bound. -/
theorem D3 {π : X → ℝ} (hπ : IsProb π) (d : X → ℝ) (α β : ℝ)
    (hd : ∀ x, 0 < π x → α ≤ d x ∧ d x ≤ β) :
    min (Ep π d) (Em π d) ≤ (β - α) / 4 := by
  classical
  have hπ0 := hπ.1
  obtain ⟨x1, hx1⟩ := exists_support hπ
  have hαβ : α ≤ β := (hd x1 hx1).1.trans (hd x1 hx1).2
  set q : ℝ := ∑ x, π x * (if 0 < d x then 1 else 0) with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (by split_ifs <;> norm_num)
  have hq1 : q ≤ 1 := by
    calc q ≤ ∑ x, π x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hπ0 x)
      _ = 1 := by simp [hπ.2]
  have hq' : ∑ x, π x * (if 0 < d x then 0 else 1) = 1 - q := by
    have : ∀ x, π x * (if 0 < d x then 0 else 1) = π x - π x * (if 0 < d x then 1 else 0) := by
      intro x; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib, hπ.2]
  have hA : Ep π d ≤ β * q := by
    unfold Ep
    calc ∑ x, π x * max (d x) 0 ≤ ∑ x, π x * (β * (if 0 < d x then 1 else 0)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rcases (hπ0 x).eq_or_lt with h0 | h0
          · rw [← h0]; simp
          · refine mul_le_mul_of_nonneg_left ?_ h0.le
            by_cases h : 0 < d x
            · rw [max_eq_left h.le, if_pos h]; linarith [(hd x h0).2]
            · rw [max_eq_right (not_lt.mp h), if_neg h]; simp
      _ = β * q := by
          rw [hq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  have hB : Em π d ≤ (-α) * (1 - q) := by
    unfold Em
    calc ∑ x, π x * max (-(d x)) 0 ≤ ∑ x, π x * ((-α) * (if 0 < d x then 0 else 1)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rcases (hπ0 x).eq_or_lt with h0 | h0
          · rw [← h0]; simp
          · refine mul_le_mul_of_nonneg_left ?_ h0.le
            by_cases h : 0 < d x
            · rw [max_eq_right (by linarith), if_pos h]; simp
            · rw [max_eq_left (by linarith [not_lt.mp h]), if_neg h]; linarith [(hd x h0).1]
      _ = (-α) * (1 - q) := by
          rw [← hq', Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  by_cases hβ : β ≤ 0
  · calc min (Ep π d) (Em π d) ≤ Ep π d := min_le_left _ _
      _ ≤ β * q := hA
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ hq0
      _ ≤ (β - α) / 4 := by linarith
  by_cases hα : 0 ≤ α
  · calc min (Ep π d) (Em π d) ≤ Em π d := min_le_right _ _
      _ ≤ (-α) * (1 - q) := hB
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      _ ≤ (β - α) / 4 := by linarith
  push Not at hβ hα
  by_contra hcon
  push Not at hcon
  have hc1 : (β - α) / 4 < Ep π d := lt_of_lt_of_le hcon (min_le_left _ _)
  have hc2 : (β - α) / 4 < Em π d := lt_of_lt_of_le hcon (min_le_right _ _)
  have e1 : (β - α) / 4 < β * q := lt_of_lt_of_le hc1 hA
  have e2 : (β - α) / 4 < (-α) * (1 - q) := lt_of_lt_of_le hc2 hB
  nlinarith [mul_lt_mul_of_pos_left e1 (show 0 < -α by linarith),
    mul_lt_mul_of_pos_left e2 hβ, sq_nonneg (β + α)]

/-! ## D4: exogenous randomness and Jensen -/

section D4
variable {Ω : Type*} [Fintype Ω]

/-- Expectation under the joint weight `π x * K x o * w x ω` (so `ω` is independent of the view
given `x`). -/
noncomputable def EJ (π : X → ℝ) (K : X → O → ℝ) (w : X → Ω → ℝ) (f : X → O → Ω → ℝ) : ℝ :=
  ∑ x, ∑ o, ∑ ω, π x * K x o * w x ω * f x o ω

/-- The conditional payoff difference `d x = ∑_ω w x ω D x ω`. -/
noncomputable def dOf (w : X → Ω → ℝ) (D : X → Ω → ℝ) (x : X) : ℝ := ∑ ω, w x ω * D x ω

/-- **D4 (identity).** `E[D a(O)] = ∑ π d (∑ K a)`. -/
theorem D4_identity (π : X → ℝ) (K : X → O → ℝ) (w : X → Ω → ℝ) (D : X → Ω → ℝ) (a : O → ℝ) :
    EJ π K w (fun x o ω => D x ω * a o) = ∑ x, π x * dOf w D x * (∑ o, K x o * a o) := by
  unfold EJ dOf
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (∑ ω, w x ω * D x ω) * (∑ o, K x o * a o) = ∑ ω, ∑ o, (w x ω * D x ω) * (K x o * a o) :=
    Finset.sum_mul_sum _ _ _ _
  calc ∑ o, ∑ ω, π x * K x o * w x ω * (D x ω * a o)
      = π x * ∑ ω, ∑ o, (w x ω * D x ω) * (K x o * a o) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by ring
    _ = π x * dOf w D x * (∑ o, K x o * a o) := by
        rw [← this]; unfold dOf; ring

lemma EJ_pos_part {π : X → ℝ} {K : X → O → ℝ} (hK : ∀ x, IsProb (K x)) (w : X → Ω → ℝ)
    (g : X → Ω → ℝ) :
    EJ π K w (fun x o ω => g x ω) = ∑ x, π x * ∑ ω, w x ω * g x ω := by
  unfold EJ
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ o, ∑ ω, π x * K x o * w x ω * g x ω
      = ∑ o, K x o * (π x * ∑ ω, w x ω * g x ω) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ = π x * ∑ ω, w x ω * g x ω := by
        rw [← Finset.sum_mul, (hK x).2, one_mul]

/-- **D4 (Jensen).** `E[d⁺] ≤ E[D⁺]` and `E[d⁻] ≤ E[D⁻]`. -/
theorem D4_jensen {π : X → ℝ} {K : X → O → ℝ} (hπ : ∀ x, 0 ≤ π x) (hK : ∀ x, IsProb (K x))
    (w : X → Ω → ℝ) (hw : ∀ x, ∀ ω, 0 ≤ w x ω) (D : X → Ω → ℝ) :
    Ep π (dOf w D) ≤ EJ π K w (fun x o ω => max (D x ω) 0) ∧
      Em π (dOf w D) ≤ EJ π K w (fun x o ω => max (-(D x ω)) 0) := by
  rw [EJ_pos_part hK w (fun x ω => max (D x ω) 0), EJ_pos_part hK w (fun x ω => max (-(D x ω)) 0)]
  constructor
  · refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hπ x)
    refine max_le ?_ (Finset.sum_nonneg fun ω _ => mul_nonneg (hw x ω) (le_max_right _ _))
    exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw x ω)
  · refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hπ x)
    refine max_le ?_ (Finset.sum_nonneg fun ω _ => mul_nonneg (hw x ω) (le_max_right _ _))
    unfold dOf
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun ω _ => by
      calc -(w x ω * D x ω) = w x ω * (-(D x ω)) := by ring
        _ ≤ w x ω * max (-(D x ω)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hw x ω)

/-- **D4 (conclusion).** D2 with `D` in place of `d` on the right. -/
theorem D4_main {π : X → ℝ} {K : X → O → ℝ} {ε : ℝ} (S : Setting π K ε) (hε : 0 ≤ ε)
    (w : X → Ω → ℝ) (hw : ∀ x, ∀ ω, 0 ≤ w x ω) (D : X → Ω → ℝ)
    (a : O → ℝ) (ha0 : ∀ o, 0 ≤ a o) (ha1 : ∀ o, a o ≤ 1) :
    EJ π K w (fun x o ω => D x ω * a o) - max 0 (∑ x, π x * dOf w D x)
      ≤ ε * min (EJ π K w (fun x o ω => max (D x ω) 0)) (EJ π K w (fun x o ω => max (-(D x ω)) 0)) := by
  have h2 := D2 S (dOf w D) a ha0 ha1
  have hj := D4_jensen S.hπ.1 S.hK w hw D
  rw [D4_identity]
  unfold gain at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hε)
  exact min_le_min hj.1 hj.2

end D4

/-! ## D5: tightness -/

/-- `K x o = (1 + ε)/2` if `x = o`, else `(1 - ε)/2`. -/
noncomputable def KD5 (ε : ℝ) : Bool → Bool → ℝ := fun x o => if x = o then (1 + ε) / 2 else (1 - ε) / 2

theorem D5 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let π : Bool → ℝ := fun _ => 1 / 2
    let d : Bool → ℝ := fun x => if x then 1 else -1
    let a : Bool → ℝ := fun o => if o then 1 else 0
    Setting π (KD5 ε) ε ∧ tv (KD5 ε true) (KD5 ε false) = ε ∧
      gain π (KD5 ε) d a = ε / 2 ∧ ε * min (Ep π d) (Em π d) = ε / 2 ∧
      ε * ((1 - (-1)) / 4) = ε / 2 := by
  intro π d a
  have hK : ∀ x, IsProb (KD5 ε x) := by
    intro x
    refine ⟨fun o => ?_, ?_⟩
    · cases x <;> cases o <;> simp [KD5] <;> linarith
    · cases x <;> simp [KD5, Fintype.sum_bool] <;> ring
  have h1 : |(1 + ε) / 2 - (1 - ε) / 2| = ε := by
    rw [show (1 + ε) / 2 - (1 - ε) / 2 = ε by ring]; exact abs_of_nonneg hε0
  have h2 : |(1 - ε) / 2 - (1 + ε) / 2| = ε := by
    rw [show (1 - ε) / 2 - (1 + ε) / 2 = -ε by ring, abs_neg]; exact abs_of_nonneg hε0
  have htv : tv (KD5 ε true) (KD5 ε false) = ε := by
    unfold tv
    simp [Fintype.sum_bool, KD5, h1, h2]; ring
  have htv2 : tv (KD5 ε false) (KD5 ε true) = ε := by
    unfold tv
    simp [Fintype.sum_bool, KD5, h1, h2]; ring
  have htv' : ∀ x x' : Bool, tv (KD5 ε x) (KD5 ε x') ≤ ε := by
    intro x x'
    cases x <;> cases x'
    · simp [tv]; exact hε0
    · rw [htv2]
    · rw [htv]
    · simp [tv]; exact hε0
  refine ⟨⟨⟨fun _ => by norm_num, by simp [Fintype.sum_bool]; norm_num⟩, hK, fun x x' _ _ => htv' x x'⟩,
    htv, ?_, ?_, by ring⟩
  · unfold gain
    simp [π, d, a, KD5, Fintype.sum_bool]
    ring
  · unfold Ep Em
    simp [π, d, Fintype.sum_bool]
    norm_num
    ring

/-! ### D4 (oscillation form) -/

/-- D4 with the oscillation of `D` itself: `gain ≤ ε (β - α)/4` if `α ≤ D ≤ β` on the support. -/
theorem D4_osc {Ω : Type*} [Fintype Ω] {π : X → ℝ} {K : X → O → ℝ} {ε : ℝ} (S : Setting π K ε)
    (hε : 0 ≤ ε) (w : X → Ω → ℝ) (hw0 : ∀ x ω, 0 ≤ w x ω) (hw1 : ∀ x, ∑ ω, w x ω = 1)
    (D : X → Ω → ℝ) (α β : ℝ) (hD : ∀ x ω, 0 < π x * w x ω → α ≤ D x ω ∧ D x ω ≤ β)
    (a : O → ℝ) (ha0 : ∀ o, 0 ≤ a o) (ha1 : ∀ o, a o ≤ 1) :
    EJ π K w (fun x o ω => D x ω * a o) - max 0 (∑ x, π x * dOf w D x) ≤ ε * ((β - α) / 4) := by
  have h1 := D4_main S hε w hw0 D a ha0 ha1
  have hπ' : IsProb (fun xω : X × Ω => π xω.1 * w xω.1 xω.2) := by
    refine ⟨fun xω => mul_nonneg (S.hπ.1 _) (hw0 _ _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hw1, mul_one]
    exact S.hπ.2
  have h2 := D3 hπ' (fun xω : X × Ω => D xω.1 xω.2) α β (fun xω h => hD xω.1 xω.2 h)
  have e1 : Ep (fun xω : X × Ω => π xω.1 * w xω.1 xω.2) (fun xω => D xω.1 xω.2)
      = EJ π K w (fun x o ω => max (D x ω) 0) := by
    rw [EJ_pos_part S.hK w (fun x ω => max (D x ω) 0), Ep, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have e2 : Em (fun xω : X × Ω => π xω.1 * w xω.1 xω.2) (fun xω => D xω.1 xω.2)
      = EJ π K w (fun x o ω => max (-(D x ω)) 0) := by
    rw [EJ_pos_part S.hK w (fun x ω => max (-(D x ω)) 0), Em, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [e1, e2] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hε)

end OLR
