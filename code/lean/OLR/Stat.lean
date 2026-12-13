import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Group A (statistical cores) and R1

Total variation on finite types, advantage = test difference (A0), data processing (A1),
independent coins (A2), Theorem 18 arithmetic (A3), Lemma 19 (A4), and the erratum D-063 item (R1).
-/

open Finset BigOperators

namespace OLR

/-- Total variation of two real vectors on a finite type. -/
noncomputable def tv {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ := (1 / 2) * ∑ x, |P x - Q x|

/-- A probability vector. -/
def IsProb {α : Type*} [Fintype α] (P : α → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

section A0
variable {α : Type*} [Fintype α]

lemma tv_nonneg (P Q : α → ℝ) : 0 ≤ tv P Q := by
  unfold tv
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

/-- `Pr[correct]` of the guess "b' = 0 with probability `t(view)`". -/
noncomputable def prCorrect (P Q t : α → ℝ) : ℝ :=
  (1 / 2) * ∑ x, P x * t x + (1 / 2) * ∑ x, Q x * (1 - t x)

/-- **A0 (part 1).** Advantage equals a test difference. Only `∑ Q = 1` is used. -/
theorem A0_adv_eq (P Q t : α → ℝ) (hQ : ∑ x, Q x = 1) :
    |2 * prCorrect P Q t - 1| = |∑ x, (P x - Q x) * t x| := by
  unfold prCorrect
  congr 1
  have h1 : ∑ x, Q x * (1 - t x) = 1 - ∑ x, Q x * t x := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hQ]
  have h2 : ∑ x, (P x - Q x) * t x = ∑ x, P x * t x - ∑ x, Q x * t x := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

/-- **A0 (part 2).** `|∑ (P-Q) t| ≤ tv P Q` for a test `0 ≤ t ≤ 1` and `∑ P = ∑ Q`. -/
theorem A0_le_tv (P Q t : α → ℝ) (hPQ : ∑ x, P x = ∑ x, Q x)
    (ht0 : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1) :
    |∑ x, (P x - Q x) * t x| ≤ tv P Q := by
  have hz : ∑ x, (P x - Q x) = 0 := by rw [Finset.sum_sub_distrib, hPQ]; ring
  have : ∑ x, (P x - Q x) * t x = ∑ x, (P x - Q x) * (t x - 1 / 2) := by
    have : ∑ x, (P x - Q x) * (t x - 1 / 2) = ∑ x, (P x - Q x) * t x - (1 / 2) * ∑ x, (P x - Q x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, hz]; ring
  rw [this]
  unfold tv
  calc |∑ x, (P x - Q x) * (t x - 1 / 2)| ≤ ∑ x, |(P x - Q x) * (t x - 1 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |P x - Q x| * (1 / 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [ht0 x, ht1 x]
    _ = (1 / 2) * ∑ x, |P x - Q x| := by rw [← Finset.sum_mul]; ring

/-- **A0 (part 3).** Equality for the indicator of `{P > Q}`. -/
theorem A0_indicator_eq_tv [DecidableEq α] (P Q : α → ℝ) (hPQ : ∑ x, P x = ∑ x, Q x) :
    ∑ x, (P x - Q x) * (if Q x < P x then 1 else 0) = tv P Q := by
  have hz : ∑ x, (P x - Q x) = 0 := by rw [Finset.sum_sub_distrib, hPQ]; ring
  have key : ∀ x, |P x - Q x| = 2 * ((P x - Q x) * (if Q x < P x then 1 else 0)) - (P x - Q x) := by
    intro x
    by_cases h : Q x < P x
    · simp only [h, ↓reduceIte, mul_one]; rw [abs_of_pos (by linarith)]; ring
    · simp only [h, ↓reduceIte, mul_zero]; rw [abs_of_nonpos (by linarith)]; ring
  unfold tv
  rw [Finset.sum_congr rfl fun x _ => key x, Finset.sum_sub_distrib, hz, ← Finset.mul_sum]
  ring

end A0

section A1
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Pushforward of a vector along `f`. -/
noncomputable def push (f : α → β) (P : α → ℝ) (y : β) : ℝ := ∑ x ∈ Finset.univ.filter (fun x => f x = y), P x

/-- **A1.** Data processing. -/
theorem A1_data_processing (f : α → β) (P Q : α → ℝ) : tv (push f P) (push f Q) ≤ tv P Q := by
  unfold tv push
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ y, |∑ x ∈ Finset.univ.filter (fun x => f x = y), P x - ∑ x ∈ Finset.univ.filter (fun x => f x = y), Q x|
      = ∑ y, |∑ x ∈ Finset.univ.filter (fun x => f x = y), (P x - Q x)| := by
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), |P x - Q x| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |P x - Q x| := Finset.sum_fiberwise _ _ _

end A1

section A2
variable {α γ β : Type*} [Fintype α] [Fintype γ] [Fintype β] [DecidableEq β]

/-- Product of an arbitrary vector with a coin distribution. -/
def prodDist (P : α → ℝ) (C : γ → ℝ) : α × γ → ℝ := fun ac => P ac.1 * C ac.2

lemma tv_prodDist (P Q : α → ℝ) (C : γ → ℝ) (hC : IsProb C) :
    tv (prodDist P C) (prodDist Q C) = tv P Q := by
  unfold tv prodDist
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∀ c, |P a * C c - Q a * C c| = |P a - Q a| * C c := by
    intro c; rw [← sub_mul, abs_mul, abs_of_nonneg (hC.1 c)]
  simp only [this, ← Finset.mul_sum, hC.2, mul_one]

/-- **A2.** Independent coins add nothing. -/
theorem A2_independent_coins (P Q : α → ℝ) (C : γ → ℝ) (hC : IsProb C) (g : α × γ → β) :
    tv (push g (prodDist P C)) (push g (prodDist Q C)) ≤ tv P Q := by
  rw [← tv_prodDist P Q C hC]
  exact A1_data_processing g _ _

end A2

/-- **A3.** Theorem 18 arithmetic. -/
theorem A3_arith (q0 q1 : ℝ) :
    |2 * ((1 / 2) * q0 + (1 / 2) * (1 - q1)) - 1| = |q0 - q1| := by
  congr 1; ring

section A4

/-- **A4 (first half).** `Dswap ≤ Dmarg + Γ` (Lemma 19). -/
theorem A4_swap_le (q : ℝ → ℝ → ℝ) (S : Set ℝ) (Dm G : ℝ)
    (hD : ∀ f ∈ S, ∀ f' ∈ S, ∀ g ∈ S, |q f g - q f' g| ≤ Dm)
    (hG : ∀ f ∈ S, ∀ g ∈ S, ∀ g' ∈ S, |q f g - q f g'| ≤ G)
    {f f' : ℝ} (hf : f ∈ S) (hf' : f' ∈ S) :
    |q f f' - q f' f| ≤ Dm + G := by
  have h1 := hD f hf f' hf' f' hf'
  have h2 := hG f' hf' f' hf' f hf
  calc |q f f' - q f' f| = |(q f f' - q f' f') + (q f' f' - q f' f)| := by ring_nf
    _ ≤ |q f f' - q f' f'| + |q f' f' - q f' f| := abs_add_le _ _
    _ ≤ Dm + G := add_le_add h1 h2

/-- **A4 (second half).** `Dmarg ≤ Dswap + 2Γ` (Lemma 19). -/
theorem A4_marg_le (q : ℝ → ℝ → ℝ) (S : Set ℝ) (Ds G : ℝ)
    (hS : ∀ f ∈ S, ∀ f' ∈ S, |q f f' - q f' f| ≤ Ds)
    (hG : ∀ f ∈ S, ∀ g ∈ S, ∀ g' ∈ S, |q f g - q f g'| ≤ G)
    {f f' g : ℝ} (hf : f ∈ S) (hf' : f' ∈ S) (hg : g ∈ S) :
    |q f g - q f' g| ≤ Ds + 2 * G := by
  have h1 := hG f hf g hg f' hf'
  have h2 := hS f hf f' hf'
  have h3 := hG f' hf' f hf g hg
  have e : q f g - q f' g = (q f g - q f f') + (q f f' - q f' f) + (q f' f - q f' g) := by ring
  rw [e]
  calc |(q f g - q f f') + (q f f' - q f' f) + (q f' f - q f' g)|
      ≤ |(q f g - q f f') + (q f f' - q f' f)| + |q f' f - q f' g| := abs_add_le _ _
    _ ≤ |q f g - q f f'| + |q f f' - q f' f| + |q f' f - q f' g| := by
        gcongr; exact abs_add_le _ _
    _ ≤ Ds + 2 * G := by linarith

/-- Pair-insensitive case: `Γ = 0` makes the two gaps equal. -/
theorem A4_equal_of_pair_insensitive (q : ℝ → ℝ → ℝ) (S : Set ℝ) (D : ℝ)
    (hD : ∀ f ∈ S, ∀ f' ∈ S, ∀ g ∈ S, |q f g - q f' g| ≤ D)
    (hG : ∀ f ∈ S, ∀ g ∈ S, ∀ g' ∈ S, |q f g - q f g'| ≤ 0)
    {f f' : ℝ} (hf : f ∈ S) (hf' : f' ∈ S) :
    |q f f' - q f' f| ≤ D := by
  simpa using A4_swap_le q S D 0 hD hG hf hf'

end A4

section R1
variable {V : Type*} [Fintype V]

/-- Two probability vectors with disjoint supports have total variation distance `1`. -/
theorem R1_tv_one_of_disjoint (P Q : V → ℝ) (hP : IsProb P) (hQ : IsProb Q)
    (hdisj : ∀ v, P v = 0 ∨ Q v = 0) : tv P Q = 1 := by
  unfold tv
  have : ∀ v, |P v - Q v| = P v + Q v := by
    intro v
    rcases hdisj v with h | h
    · rw [h, zero_sub, abs_neg, abs_of_nonneg (hQ.1 v)]; ring
    · rw [h, sub_zero, abs_of_nonneg (hP.1 v)]; ring
  simp only [this, Finset.sum_add_distrib, hP.2, hQ.2]
  norm_num

variable {Ω X : Type*} [Fintype Ω] [DecidableEq V]

/-- **R1 (erratum D-063).** Distribution of a randomized view `view ω x` (coins `ω ~ w`) on content
assignment `x`. If the view determines which of two assignments `x0 x1` was used (the images never
meet, for any coins), then the two view distributions have `tv = 1`. -/
theorem R1_injective_view (view : Ω → X → V) (w : Ω → ℝ) (hw : IsProb w) (x0 x1 : X)
    (hinj : ∀ ω ω', view ω x0 ≠ view ω' x1) :
    tv (push (fun ω => view ω x0) w) (push (fun ω => view ω x1) w) = 1 := by
  have hprob : ∀ x, IsProb (push (fun ω => view ω x) w) := by
    intro x
    refine ⟨fun v => Finset.sum_nonneg fun ω _ => hw.1 ω, ?_⟩
    unfold push
    rw [Finset.sum_fiberwise (s := Finset.univ) (g := fun ω => view ω x) (f := w)]
    exact hw.2
  refine R1_tv_one_of_disjoint _ _ (hprob x0) (hprob x1) fun v => ?_
  by_contra hcon
  obtain ⟨h0, h1⟩ := not_or.mp hcon
  have e0 : ∃ ω ∈ Finset.univ.filter (fun ω => view ω x0 = v), w ω ≠ 0 := by
    by_contra hh
    exact h0 (Finset.sum_eq_zero fun ω hω => by_contra fun hne => hh ⟨ω, hω, hne⟩)
  have e1 : ∃ ω ∈ Finset.univ.filter (fun ω => view ω x1 = v), w ω ≠ 0 := by
    by_contra hh
    exact h1 (Finset.sum_eq_zero fun ω hω => by_contra fun hne => hh ⟨ω, hω, hne⟩)
  obtain ⟨ω0, hω0, -⟩ := e0
  obtain ⟨ω1, hω1, -⟩ := e1
  rw [Finset.mem_filter] at hω0 hω1
  exact hinj ω0 ω1 (hω0.2.trans hω1.2.symm)

/-- Deterministic special case: injective view map on the two content assignments. -/
theorem R1_deterministic (view : X → V) (x0 x1 : X) (h : view x0 ≠ view x1) :
    tv (fun v : V => if view x0 = v then (1 : ℝ) else 0) (fun v => if view x1 = v then 1 else 0) = 1 := by
  refine R1_tv_one_of_disjoint _ _ ⟨fun v => by by_cases h : view x0 = v <;> simp [h], ?_⟩
    ⟨fun v => by by_cases h : view x1 = v <;> simp [h], ?_⟩ fun v => ?_
  · simp
  · simp
  · by_cases h0 : view x0 = v
    · right; have : view x1 ≠ v := fun h1 => h (h0.trans h1.symm); simp [this]
    · left; simp [h0]

end R1

end OLR
