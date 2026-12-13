import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Cases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Group C: the unit-capacity frontier (Lemmas 32, 33, Theorem 28, Corollary 29) and R2, R3
-/

open Finset BigOperators

set_option linter.deprecated false
set_option linter.unusedVariables false

namespace OLR

/-! ## Definitions -/

/-- Leakage coefficient `ℓ^(m)_j` (0-indexed: `j : Fin n` is the paper's index `j+1`). -/
noncomputable def ell (n m : ℕ) (j : Fin n) : ℝ :=
  ((min (j.val + 1) (min (m / 2) (n - (j.val + 1))) : ℕ) : ℝ) / ((j.val : ℝ) + 1)

/-- Mean of the top `j+1` entries. -/
noncomputable def vbar {n : ℕ} (v : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∑ k ∈ univ.filter (fun k : Fin n => k ≤ j), v k) / ((j.val : ℝ) + 1)

/-- Uniform lottery over the top `j+1` ranks (the paper's `u^{(j)}`). -/
noncomputable def ulot {n : ℕ} (j k : Fin n) : ℝ := if k ≤ j then 1 / ((j.val : ℝ) + 1) else 0

/-- The functional `𝓛` on 0-indexed vectors. -/
noncomputable def Lfun (n h : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin n => i.val < h), p i
    - ∑ i ∈ univ.filter (fun i : Fin n => n - h ≤ i.val), p i

/-- Half the `ℓ¹` distance between `p` and `p ∘ σ`. -/
noncomputable def halfNorm {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (1 / 2) * ∑ i, |p i - p (σ i)|

/-- Total variation with a "none" outcome, for sub-probability vectors. -/
noncomputable def tvOut {n : ℕ} (μ ν : Fin n → ℝ) : ℝ :=
  (1 / 2) * (∑ i, |μ i - ν i| + |∑ i, μ i - ∑ i, ν i|)

/-- The simplex. -/
def InSimplex {n : ℕ} (lam : Fin n → ℝ) : Prop := (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1

/-! ## C1 -/

/-- **C1.** Coefficient identity (natural subtraction, as `max 0 (j - n + h)`). The hypothesis
`1 ≤ j` is not needed, but `2h ≤ n` is (see `C1_fails_without`). -/
theorem C1_coeff (n h j : ℕ) (hjn : j ≤ n) (hh : 2 * h ≤ n) :
    min j h - (j - (n - h)) = min j (min h (n - j)) := by omega

/-- Without `2h ≤ n` the identity fails: `n = 2`, `h = 2`, `j = 1`. -/
theorem C1_fails_without : ¬ (min 1 2 - (1 - (2 - 2)) = min 1 (min 2 (2 - 1))) := by decide

/-! ## C2: Abel decomposition -/

/-- `p` extended by `p n = 0` (and `0` beyond). -/
noncomputable def pext {n : ℕ} (p : Fin n → ℝ) (i : ℕ) : ℝ := if hi : i < n then p ⟨i, hi⟩ else 0

/-- Abel weights `λ_j = (j+1)(p_j - p_{j+1})`. -/
noncomputable def lam {n : ℕ} (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ((j.val : ℝ) + 1) * (pext p j.val - pext p (j.val + 1))

lemma card_filter_le_fin {n : ℕ} (j : Fin n) : (univ.filter (fun k : Fin n => k ≤ j)).card = j.val + 1 := by
  have : univ.filter (fun k : Fin n => k ≤ j) = Finset.Iic j := by ext k; simp
  rw [this, Fin.card_Iic]

lemma sum_ulot {n : ℕ} (j : Fin n) : ∑ k, ulot j k = 1 := by
  unfold ulot
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_le_fin]
  have : ((j.val : ℝ) + 1) ≠ 0 := by positivity
  simp only [nsmul_eq_mul]
  push_cast
  field_simp

lemma vbar_eq_sum_ulot {n : ℕ} (v : Fin n → ℝ) (j : Fin n) : vbar v j = ∑ k, ulot j k * v k := by
  unfold vbar ulot
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  ring

lemma telescope (P : ℕ → ℝ) (k n : ℕ) (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico k n, (P j - P (j + 1)) = P k - P n := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

lemma pext_lt {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : pext p i.val = p i := by
  simp [pext]

lemma pext_ge {n : ℕ} (p : Fin n → ℝ) : pext p n = 0 := by simp [pext]

/-- **C2 (decomposition).** `p = ∑ λ_j u_j`, for every `p` (no hypotheses needed). -/
theorem C2_decomp {n : ℕ} (p : Fin n → ℝ) (k : Fin n) : p k = ∑ j, lam p j * ulot j k := by
  have h1 : ∀ j : Fin n, lam p j * ulot j k = if k ≤ j then pext p j.val - pext p (j.val + 1) else 0 := by
    intro j
    unfold lam ulot
    have : ((j.val : ℝ) + 1) ≠ 0 := by positivity
    by_cases h : k ≤ j
    · simp only [h, ↓reduceIte]; field_simp
    · simp only [h, ↓reduceIte, mul_zero]
  simp only [h1]
  have h2 : ∀ x : Fin n, (if k ≤ x then pext p x.val - pext p (x.val + 1) else 0)
      = (fun i : ℕ => if k.val ≤ i then pext p i - pext p (i + 1) else 0) x.val := by
    intro x; simp only [Fin.val_fin_le]
  rw [Finset.sum_congr rfl fun x _ => h2 x,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if k.val ≤ i then pext p i - pext p (i + 1) else 0) n,
    ← Finset.sum_filter]
  have h3 : (Finset.range n).filter (fun i => k.val ≤ i) = Finset.Ico k.val n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h3, telescope _ _ _ k.isLt.le, pext_ge, pext_lt]; ring

/-- **C2 (nonnegativity of the weights).** Needs `p ≥ 0` (only `p (n-1) ≥ 0` is used): the paper's
`λ_n = n p_n ≥ 0` is not automatic for an antitone vector. -/
theorem C2_lam_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : Antitone p) (h0 : ∀ k, 0 ≤ p k) (j : Fin n) :
    0 ≤ lam p j := by
  unfold lam
  refine mul_nonneg (by positivity) ?_
  rw [pext_lt]
  by_cases h : j.val + 1 < n
  · have e : pext p (j.val + 1) = p ⟨j.val + 1, h⟩ := by simp [pext, h]
    rw [e]
    have : p ⟨j.val + 1, h⟩ ≤ p j := hp (by rw [Fin.le_def]; simp)
    linarith
  · have e : pext p (j.val + 1) = 0 := by simp [pext, h]
    rw [e]; linarith [h0 j]

/-- Without nonnegativity, `λ ≥ 0` fails: `n = 1`, `p = (-1)` is antitone and `λ_0 = -1`. -/
theorem C2_lam_nonneg_fails : ∃ p : Fin 1 → ℝ, Antitone p ∧ lam p 0 < 0 := by
  refine ⟨fun _ => -1, fun a b _ => le_refl _, ?_⟩
  simp [lam, pext]

/-- **C2.** `∑ p = ∑ λ`. -/
theorem C2_sum {n : ℕ} (p : Fin n → ℝ) : ∑ k, p k = ∑ j, lam p j := by
  calc ∑ k, p k = ∑ k, ∑ j, lam p j * ulot j k := Finset.sum_congr rfl fun k _ => C2_decomp p k
    _ = ∑ j, ∑ k, lam p j * ulot j k := Finset.sum_comm
    _ = ∑ j, lam p j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, sum_ulot, mul_one]

/-- **C2.** `∑ p v = ∑ λ v̄`. -/
theorem C2_dot {n : ℕ} (p v : Fin n → ℝ) : ∑ k, p k * v k = ∑ j, lam p j * vbar v j := by
  calc ∑ k, p k * v k = ∑ k, (∑ j, lam p j * ulot j k) * v k :=
        Finset.sum_congr rfl fun k _ => by rw [← C2_decomp p k]
    _ = ∑ k, ∑ j, lam p j * (ulot j k * v k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ k, lam p j * (ulot j k * v k) := Finset.sum_comm
    _ = ∑ j, lam p j * vbar v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, vbar_eq_sum_ulot]

/-! ## C3: linearity of `𝓛`, and `𝓛 (u_j) = ℓ_j` -/

theorem C3_add (n h : ℕ) (p q : Fin n → ℝ) :
    Lfun n h (fun i => p i + q i) = Lfun n h p + Lfun n h q := by
  unfold Lfun; simp only [Finset.sum_add_distrib]; ring

theorem C3_smul (n h : ℕ) (c : ℝ) (p : Fin n → ℝ) :
    Lfun n h (fun i => c * p i) = c * Lfun n h p := by
  unfold Lfun; simp only [← Finset.mul_sum]; ring

theorem C3_sub (n h : ℕ) (p q : Fin n → ℝ) :
    Lfun n h (fun i => p i - q i) = Lfun n h p - Lfun n h q := by
  unfold Lfun; simp only [Finset.sum_sub_distrib]; ring

/-- `𝓛` commutes with finite linear combinations. -/
theorem C3_sum {ι : Type*} (n h : ℕ) (s : Finset ι) (c : ι → ℝ) (f : ι → Fin n → ℝ) :
    Lfun n h (fun i => ∑ j ∈ s, c j * f j i) = ∑ j ∈ s, c j * Lfun n h (f j) := by
  unfold Lfun
  rw [Finset.sum_comm, Finset.sum_comm (s := univ.filter (fun i : Fin n => n - h ≤ i.val)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]

lemma card_fin_filter {n : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun i : Fin n => P i.val)).card = ((Finset.range n).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if P i then 1 else 0) n

/-- **C3.** `𝓛 (u_j) = ℓ_j`, for `2 ⌊m/2⌋ ≤ n` (this uses C1). -/
theorem C3_Lfun_ulot (n m : ℕ) (hm : m ≤ n) (j : Fin n) : Lfun n (m / 2) (ulot j) = ell n m j := by
  have hj := j.isLt
  have hh : 2 * (m / 2) ≤ n := by omega
  set h := m / 2 with hh_def
  have hJ : ((j.val : ℝ) + 1) ≠ 0 := by positivity
  have e1 : ∑ i ∈ univ.filter (fun i : Fin n => i.val < h), ulot j i
      = ((min (j.val + 1) h : ℕ) : ℝ) / ((j.val : ℝ) + 1) := by
    unfold ulot
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul]
    have : (univ.filter (fun i : Fin n => i.val < h ∧ i ≤ j)).card = min (j.val + 1) h := by
      have := card_fin_filter (n := n) (fun i => i < h ∧ i ≤ j.val)
      simp only [Fin.le_def] at this ⊢
      rw [this]
      have e : (Finset.range n).filter (fun i => i < h ∧ i ≤ j.val) = Finset.range (min (j.val + 1) h) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [e, Finset.card_range]
    rw [this]; ring
  have e2 : ∑ i ∈ univ.filter (fun i : Fin n => n - h ≤ i.val), ulot j i
      = (((j.val + 1) - (n - h) : ℕ) : ℝ) / ((j.val : ℝ) + 1) := by
    unfold ulot
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul]
    have : (univ.filter (fun i : Fin n => n - h ≤ i.val ∧ i ≤ j)).card = (j.val + 1) - (n - h) := by
      have := card_fin_filter (n := n) (fun i => n - h ≤ i ∧ i ≤ j.val)
      simp only [Fin.le_def] at this ⊢
      rw [this]
      have e : (Finset.range n).filter (fun i => n - h ≤ i ∧ i ≤ j.val) = Finset.Ico (n - h) (j.val + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [e, Nat.card_Ico]
    rw [this]; ring
  unfold Lfun ell
  rw [e1, e2, ← sub_div]
  congr 1
  have hc := C1_coeff n h (j.val + 1) (by omega) hh
  have hle : (j.val + 1) - (n - h) ≤ min (j.val + 1) h := by omega
  rw [← hc, Nat.cast_sub hle]

/-! ## C4: Lemma 32, upper bound -/

lemma halfNorm_eq_sum_max {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    halfNorm p σ = ∑ i, max (p i - p (σ i)) 0 := by
  have hz : ∑ i, (p i - p (σ i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ p]; ring
  have key : ∀ i, |p i - p (σ i)| = 2 * max (p i - p (σ i)) 0 - (p i - p (σ i)) := by
    intro i
    by_cases h : 0 ≤ p i - p (σ i)
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · push Not at h
      rw [abs_of_neg h, max_eq_right h.le]; ring
  unfold halfNorm
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, hz, ← Finset.mul_sum]
  ring

/-- Core combinatorial bound: a permutation moving `≤ m` points sends at most
`min (j+1) (m/2) (n-(j+1))` elements out of the top-`(j+1)` set. -/
lemma card_exit_le {n : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : σ.support.card ≤ m) (j : Fin n) :
    (univ.filter (fun i : Fin n => i ≤ j ∧ ¬ σ i ≤ j)).card
      ≤ min (j.val + 1) (min (m / 2) (n - (j.val + 1))) := by
  set E := univ.filter (fun i : Fin n => i ≤ j ∧ ¬ σ i ≤ j) with hE
  have hinj : Function.Injective σ := σ.injective
  have hIm : (E.image σ).card = E.card := Finset.card_image_of_injective _ hinj
  have hdisj : Disjoint E (E.image σ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hx hi
    exact hi.2 hx.1
  have hsub : E ∪ E.image σ ⊆ σ.support := by
    intro x hx
    rw [Equiv.Perm.mem_support]
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      intro h; exact hx.2 (by rw [h]; exact hx.1)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      intro h
      have : σ i = i := hinj h
      exact hi.2 (by rw [this]; exact hi.1)
  have h2 : 2 * E.card ≤ m := by
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hIm] at this
    omega
  have h3 : E.card ≤ j.val + 1 := by
    rw [← card_filter_le_fin j]
    refine Finset.card_le_card fun i hi => ?_
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have h4 : E.card ≤ n - (j.val + 1) := by
    rw [← hIm]
    have : (univ.filter (fun i : Fin n => ¬ i ≤ j)).card = n - (j.val + 1) := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
        Fintype.card_fin, card_filter_le_fin]
    rw [← this]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  omega

lemma halfNorm_ulot_le {n : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : σ.support.card ≤ m) (j : Fin n) :
    halfNorm (ulot j) σ ≤ ell n m j := by
  rw [halfNorm_eq_sum_max]
  have hJ : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  have hterm : ∀ i, max (ulot j i - ulot j (σ i)) 0
      = if (i ≤ j ∧ ¬ σ i ≤ j) then 1 / ((j.val : ℝ) + 1) else 0 := by
    intro i
    unfold ulot
    by_cases h1 : i ≤ j <;> by_cases h2 : σ i ≤ j <;> simp [h1, h2, hJ.le]
  simp only [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold ell
  have := card_exit_le m σ hσ j
  have h' : ((univ.filter (fun i : Fin n => i ≤ j ∧ ¬ σ i ≤ j)).card : ℝ)
      ≤ ((min (j.val + 1) (min (m / 2) (n - (j.val + 1))) : ℕ) : ℝ) := by exact_mod_cast this
  calc ((univ.filter (fun i : Fin n => i ≤ j ∧ ¬ σ i ≤ j)).card : ℝ) * (1 / ((j.val : ℝ) + 1))
      = ((univ.filter (fun i : Fin n => i ≤ j ∧ ¬ σ i ≤ j)).card : ℝ) / ((j.val : ℝ) + 1) := by ring
    _ ≤ _ := by gcongr

lemma Lfun_decomp {n : ℕ} (m : ℕ) (hm : m ≤ n) (p : Fin n → ℝ) :
    Lfun n (m / 2) p = ∑ j, lam p j * ell n m j := by
  have : p = fun i => ∑ j, lam p j * ulot j i := funext fun i => C2_decomp p i
  conv_lhs => rw [this]
  rw [C3_sum n (m / 2) univ (lam p) ulot]
  exact Finset.sum_congr rfl fun j _ => by rw [C3_Lfun_ulot n m hm j]

lemma halfNorm_le_Lfun_nonneg {n : ℕ} (m : ℕ) (hm : m ≤ n) (p : Fin n → ℝ) (hp : Antitone p)
    (h0 : ∀ k, 0 ≤ p k) (σ : Equiv.Perm (Fin n)) (hσ : σ.support.card ≤ m) :
    halfNorm p σ ≤ Lfun n (m / 2) p := by
  have hl := C2_lam_nonneg hp h0
  have hd : ∀ i, p i - p (σ i) = ∑ j, lam p j * (ulot j i - ulot j (σ i)) := by
    intro i
    have h1 := C2_decomp p i
    have h2 := C2_decomp p (σ i)
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  rw [Lfun_decomp m hm]
  calc halfNorm p σ = (1 / 2) * ∑ i, |∑ j, lam p j * (ulot j i - ulot j (σ i))| := by
        unfold halfNorm; simp only [hd]
    _ ≤ (1 / 2) * ∑ i, ∑ j, lam p j * |ulot j i - ulot j (σ i)| := by
        gcongr with i _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hl j)]
    _ = ∑ j, lam p j * halfNorm (ulot j) σ := by
        rw [Finset.sum_comm]
        unfold halfNorm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]; ring
    _ ≤ ∑ j, lam p j * ell n m j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (halfNorm_ulot_le m σ hσ j) (hl j)

lemma Lfun_const (n h : ℕ) (hh : h ≤ n) (c : ℝ) : Lfun n h (fun _ => c) = 0 := by
  unfold Lfun
  simp only [Finset.sum_const, nsmul_eq_mul]
  have e1 := card_fin_filter (n := n) (fun i => i < h)
  have e2 := card_fin_filter (n := n) (fun i => n - h ≤ i)
  have c1 : ((Finset.range n).filter (fun i => i < h)) = Finset.range h := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have c2 : ((Finset.range n).filter (fun i => n - h ≤ i)) = Finset.Ico (n - h) n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e1, e2, c1, c2, Finset.card_range, Nat.card_Ico]
  have : n - (n - h) = h := by omega
  rw [this]; ring

/-- **C4 (Lemma 32, upper bound, sorted case).** For antitone `p` (no nonnegativity needed) and any
`σ` moving at most `m ≤ n` points, `½ ‖p - p∘σ‖₁ ≤ 𝓛 p`. -/
theorem C4_halfNorm_le {n : ℕ} (m : ℕ) (hm : m ≤ n) (p : Fin n → ℝ) (hp : Antitone p)
    (σ : Equiv.Perm (Fin n)) (hσ : σ.support.card ≤ m) :
    halfNorm p σ ≤ Lfun n (m / 2) p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [halfNorm, Lfun]
  set c := p ⟨n - 1, by omega⟩ with hc
  have hge : ∀ k, c ≤ p k := fun k => hp (by rw [Fin.le_def]; have := k.isLt; show k.val ≤ n - 1; omega)
  have h := halfNorm_le_Lfun_nonneg m hm (fun i => p i - c) (fun a b hab => by
      have := hp hab; show p b - c ≤ p a - c; linarith) (fun k => by show 0 ≤ p k - c; linarith [hge k]) σ hσ
  have e1 : halfNorm (fun i => p i - c) σ = halfNorm p σ := by
    unfold halfNorm; simp
  have e2 : Lfun n (m / 2) (fun i => p i - c) = Lfun n (m / 2) p := by
    rw [C3_sub, Lfun_const n _ (by omega), sub_zero]
  rw [e1, e2] at h
  exact h

/-- **Lemma 32 needs `m ≤ n`.** For `n = 2`, `m = 4` (so `h = 2`) the bound `½‖p - p∘σ‖₁ ≤ 𝓛 p`
fails: `p = (1, 0)` and the transposition give `1 > 0 = 𝓛 p`. -/
theorem C4_fails_without_m_le_n :
    ∃ (p : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2)), Antitone p ∧ σ.support.card ≤ 4 ∧
      Lfun 2 (4 / 2) p < halfNorm p σ := by
  refine ⟨![1, 0], Equiv.swap 0 1, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | done | simp at hab ⊢ | norm_num
  · exact (Finset.card_le_univ _).trans (by simp)
  · simp [Lfun, halfNorm, Finset.sum_filter, Fin.sum_univ_two]

/-! ## C5: attainment -/

/-- Swap rank `i` with rank `n-1-i` for the first and the last `h` ranks. -/
def swapFun (n h : ℕ) (k : Fin n) : Fin n := if k.val < h ∨ n - h ≤ k.val then Fin.rev k else k

lemma swapFun_invol (n h : ℕ) (hh : 2 * h ≤ n) : Function.Involutive (swapFun n h) := by
  intro k
  unfold swapFun
  by_cases hk : k.val < h ∨ n - h ≤ k.val
  · have hk' : (Fin.rev k).val < h ∨ n - h ≤ (Fin.rev k).val := by
      rw [Fin.val_rev]; have := k.isLt; omega
    simp only [hk, hk', ↓reduceIte, Fin.rev_rev]
  · simp only [hk, ↓reduceIte]

/-- The attaining permutation of Lemma 32. -/
def swapPerm (n h : ℕ) (hh : 2 * h ≤ n) : Equiv.Perm (Fin n) := (swapFun_invol n h hh).toPerm

lemma swapPerm_apply (n h : ℕ) (hh : 2 * h ≤ n) (k : Fin n) : swapPerm n h hh k = swapFun n h k := rfl

lemma card_range_cond (n h : ℕ) (hh : h ≤ n) :
    (univ.filter (fun i : Fin n => i.val < h)).card = h ∧
    (univ.filter (fun i : Fin n => n - h ≤ i.val)).card = h := by
  constructor
  · rw [card_fin_filter (n := n) (fun i => i < h)]
    have : ((Finset.range n).filter (fun i => i < h)) = Finset.range h := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  · rw [card_fin_filter (n := n) (fun i => n - h ≤ i)]
    have : ((Finset.range n).filter (fun i => n - h ≤ i)) = Finset.Ico (n - h) n := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]; omega

/-- **C5 (support count).** `swapPerm` moves at most `2h ≤ m` points. The support is the set of
moved points (not of changed values), so equal entries of `p` do not matter. -/
theorem C5_support_card (n m : ℕ) (hm : m ≤ n) :
    (swapPerm n (m / 2) (by omega)).support.card ≤ m := by
  have hh : 2 * (m / 2) ≤ n := by omega
  have hsub : (swapPerm n (m / 2) hh).support ⊆
      univ.filter (fun i : Fin n => i.val < m / 2) ∪ univ.filter (fun i : Fin n => n - m / 2 ≤ i.val) := by
    intro x hx
    rw [Equiv.Perm.mem_support, swapPerm_apply] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    apply hx
    unfold swapFun
    rw [if_neg (by tauto)]
  have := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (univ.filter (fun i : Fin n => i.val < m / 2))
    (univ.filter (fun i : Fin n => n - m / 2 ≤ i.val))
  have hc := card_range_cond n (m / 2) (by omega)
  omega

/-- **C5 (attainment).** For antitone `p`, `swapPerm` attains `𝓛 p`. -/
theorem C5_attain (n m : ℕ) (hm : m ≤ n) (p : Fin n → ℝ) (hp : Antitone p) :
    halfNorm p (swapPerm n (m / 2) (by omega)) = Lfun n (m / 2) p := by
  have hh : 2 * (m / 2) ≤ n := by omega
  set h := m / 2 with hh_def
  rw [halfNorm_eq_sum_max]
  have hterm : ∀ i : Fin n, max (p i - p (swapPerm n h hh i)) 0
      = if i.val < h then p i - p (Fin.rev i) else 0 := by
    intro i
    rw [swapPerm_apply]
    unfold swapFun
    by_cases h1 : i.val < h
    · have hle : i ≤ Fin.rev i := by rw [Fin.le_def, Fin.val_rev]; omega
      have := hp hle
      rw [if_pos (Or.inl h1), if_pos h1]
      exact max_eq_left (by linarith)
    · rw [if_neg h1]
      by_cases h2 : n - h ≤ i.val
      · have hle : Fin.rev i ≤ i := by rw [Fin.le_def, Fin.val_rev]; have := i.isLt; omega
        have := hp hle
        rw [if_pos (Or.inr h2)]
        exact max_eq_right (by linarith)
      · rw [if_neg (by tauto)]; simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_filter]
  unfold Lfun
  rw [Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_equiv Fin.revPerm (fun i => ?_) (fun i _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
  have := i.isLt; omega

/-! ## C6: Lemma 32 for unsorted vectors; C7: rearrangement -/

lemma halfNorm_conj {n : ℕ} (p : Fin n → ℝ) (τ σ : Equiv.Perm (Fin n)) :
    halfNorm (fun k => p (τ k)) (τ⁻¹ * σ * τ) = halfNorm p σ := by
  unfold halfNorm
  congr 1
  rw [← Equiv.sum_comp τ (fun i => |p i - p (σ i)|)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Equiv.Perm.mul_apply]

lemma card_support_conj' {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    (τ⁻¹ * σ * τ).support.card = σ.support.card := by
  have := Equiv.Perm.card_support_conj (σ := τ⁻¹) (τ := σ)
  simpa using this

lemma card_support_conj'' {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    (τ * σ * τ⁻¹).support.card = σ.support.card := Equiv.Perm.card_support_conj

/-- The decreasing rearrangement `q = p ∘ τ`. -/
noncomputable def decr {n : ℕ} (p : Fin n → ℝ) : Equiv.Perm (Fin n) := Tuple.sortDesc p

lemma decr_antitone {n : ℕ} (p : Fin n → ℝ) : Antitone (fun k => p (decr p k)) :=
  Tuple.antitone_sortDesc p

/-- **C6.** For any `p`, the maximum over `σ` moving at most `m` points of `½‖p - p∘σ‖₁` equals
`𝓛` of the decreasing rearrangement of `p`. -/
theorem C6_max {n : ℕ} (m : ℕ) (hm : m ≤ n) (p : Fin n → ℝ) :
    IsGreatest {x : ℝ | ∃ σ : Equiv.Perm (Fin n), σ.support.card ≤ m ∧ x = halfNorm p σ}
      (Lfun n (m / 2) (fun k => p (decr p k))) := by
  set q : Fin n → ℝ := fun k => p (decr p k) with hq
  have hqa : Antitone q := decr_antitone p
  constructor
  · refine ⟨(decr p) * swapPerm n (m / 2) (by omega) * (decr p)⁻¹, ?_, ?_⟩
    · rw [card_support_conj'']; exact C5_support_card n m hm
    · have e : (decr p)⁻¹ * ((decr p) * swapPerm n (m / 2) (by omega) * (decr p)⁻¹) * (decr p)
          = swapPerm n (m / 2) (by omega) := by simp [mul_assoc]
      rw [← C5_attain n m hm q hqa, ← halfNorm_conj p (decr p), e]
  · rintro x ⟨σ, hσ, rfl⟩
    rw [← halfNorm_conj p (decr p) σ]
    exact C4_halfNorm_le m hm q hqa _ (by rw [card_support_conj']; exact hσ)

/-- **C7.** Rearrangement: for antitone `v`, `∑ p v ≤ ∑ q v` for the decreasing rearrangement `q`. -/
theorem C7_rearrangement {n : ℕ} (p v : Fin n → ℝ) (hv : Antitone v) :
    ∑ k, p k * v k ≤ ∑ k, p (decr p k) * v k := by
  have hmv : Monovary (fun k => p (decr p k)) v := (decr_antitone p).monovary hv
  have := hmv.sum_smul_comp_perm_le_sum_smul (σ := decr p)
  simp only [smul_eq_mul] at this
  calc ∑ k, p k * v k = ∑ k, p (decr p k) * v (decr p k) :=
        (Equiv.sum_comp (decr p) (fun i => p i * v i)).symm
    _ ≤ _ := this

/-! ## C8: Lemma 33 -/

lemma ell_last {n : ℕ} (m : ℕ) (j : Fin n) (hj : j.val + 1 = n) : ell n m j = 0 := by
  unfold ell; rw [hj]; simp

lemma vbar_nonneg {n : ℕ} (v : Fin n → ℝ) (hv : ∀ k, 0 ≤ v k) (j : Fin n) : 0 ≤ vbar v j := by
  unfold vbar
  exact div_nonneg (Finset.sum_nonneg fun k _ => hv k) (by positivity)

/-- **C8(a).** From a rank vector to a simplex weight. Needs `v ≥ 0` (only `∑ v ≥ 0` is used). -/
theorem C8a {n : ℕ} (m : ℕ) (hm : m ≤ n) (hn : 0 < n) (v : Fin n → ℝ) (hv0 : ∀ k, 0 ≤ v k)
    (ε : ℝ) (p : Fin n → ℝ) (hp : Antitone p) (hp0 : ∀ k, 0 ≤ p k) (hps : ∑ k, p k ≤ 1)
    (hL : Lfun n (m / 2) p ≤ ε) :
    ∃ l : Fin n → ℝ, InSimplex l ∧ ∑ j, l j * ell n m j ≤ ε ∧ ∑ k, p k * v k ≤ ∑ j, l j * vbar v j := by
  set last : Fin n := ⟨n - 1, by omega⟩ with hlast
  have hll : last.val + 1 = n := by simp [hlast]; omega
  have hlam := C2_lam_nonneg hp hp0
  have hsum : ∑ j, lam p j = ∑ k, p k := (C2_sum p).symm
  refine ⟨fun j => lam p j + (if j = last then 1 - ∑ k, p k else 0), ⟨fun j => ?_, ?_⟩, ?_, ?_⟩
  · have := hlam j
    by_cases h : j = last
    · subst h; simp only [if_true]; linarith
    · simp only [h, if_false]; linarith
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hsum]; ring
  · have : ∀ j, (lam p j + (if j = last then 1 - ∑ k, p k else 0)) * ell n m j
        = lam p j * ell n m j := by
      intro j
      by_cases h : j = last
      · subst h; rw [ell_last m _ hll]; ring
      · simp [h]
    simp only [this]
    rw [← Lfun_decomp m hm p]; exact hL
  · have : ∑ j, (lam p j + (if j = last then 1 - ∑ k, p k else 0)) * vbar v j
        = ∑ j, lam p j * vbar v j + (1 - ∑ k, p k) * vbar v last := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [this, ← C2_dot]
    have := mul_nonneg (sub_nonneg.mpr hps) (vbar_nonneg v hv0 last)
    linarith

lemma ulot_antitone {n : ℕ} (j : Fin n) : Antitone (ulot j) := by
  intro a b hab
  unfold ulot
  by_cases hb : b ≤ j
  · have ha : a ≤ j := hab.trans hb
    simp [ha, hb]
  · by_cases ha : a ≤ j
    · simp only [ha, hb, ↓reduceIte]; positivity
    · simp [ha, hb]

lemma ulot_nonneg {n : ℕ} (j k : Fin n) : 0 ≤ ulot j k := by
  unfold ulot; split_ifs <;> positivity

/-- **C8(b).** From a simplex weight to a rank vector. -/
theorem C8b {n : ℕ} (m : ℕ) (hm : m ≤ n) (v : Fin n → ℝ) (ε : ℝ) (l : Fin n → ℝ)
    (hl : InSimplex l) (hε : ∑ j, l j * ell n m j ≤ ε) :
    let p : Fin n → ℝ := fun k => ∑ j, l j * ulot j k
    Antitone p ∧ (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ Lfun n (m / 2) p ≤ ε ∧
      ∑ k, p k * v k = ∑ j, l j * vbar v j := by
  intro p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ulot_antitone j hab) (hl.1 j)
  · intro k; exact Finset.sum_nonneg fun j _ => mul_nonneg (hl.1 j) (ulot_nonneg j k)
  · calc ∑ k, p k = ∑ j, ∑ k, l j * ulot j k := Finset.sum_comm
      _ = ∑ j, l j := Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, sum_ulot, mul_one]
      _ = 1 := hl.2
  · have : Lfun n (m / 2) p = ∑ j, l j * ell n m j := by
      show Lfun n (m / 2) (fun k => ∑ j, l j * ulot j k) = _
      rw [C3_sum n (m / 2) univ l ulot]
      exact Finset.sum_congr rfl fun j _ => by rw [C3_Lfun_ulot n m hm j]
    rw [this]; exact hε
  · calc ∑ k, p k * v k = ∑ k, ∑ j, l j * (ulot j k * v k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ k, l j * (ulot j k * v k) := Finset.sum_comm
      _ = ∑ j, l j * vbar v j := Finset.sum_congr rfl fun j _ => by
          rw [← Finset.mul_sum, vbar_eq_sum_ulot]

/-! ## C9: Theorem 28 on one orbit -/

/-- A mechanism on one orbit: profile `τ` (user `i` pays `v (τ i)`) ↦ sub-probability vector. -/
def IsMech {n : ℕ} (M : Equiv.Perm (Fin n) → Fin n → ℝ) : Prop :=
  ∀ τ, (∀ i, 0 ≤ M τ i) ∧ ∑ i, M τ i ≤ 1

/-- `(ε, m)`-swap privacy. `τ * σ` is the profile in which user `i` pays `v (τ (σ i))`. -/
def IsSwapPrivate {n : ℕ} (m : ℕ) (ε : ℝ) (M : Equiv.Perm (Fin n) → Fin n → ℝ) : Prop :=
  ∀ τ σ : Equiv.Perm (Fin n), σ.support.card ≤ m → tvOut (M τ) (M (τ * σ)) ≤ ε

/-- Average welfare over the orbit. -/
noncomputable def avgWelfare {n : ℕ} (v : Fin n → ℝ) (M : Equiv.Perm (Fin n) → Fin n → ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∑ τ, ∑ i, M τ i * v (τ i)

/-- The averaged rank vector `p k = (1/n!) ∑_τ M τ (τ⁻¹ k)`. -/
noncomputable def rankAvg {n : ℕ} (M : Equiv.Perm (Fin n) → Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∑ τ, M τ (τ⁻¹ k)

lemma card_perm_fin (n : ℕ) : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
  rw [Fintype.card_perm, Fintype.card_fin]

lemma fact_pos (n : ℕ) : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n

lemma welfare_eq_rankAvg {n : ℕ} (v : Fin n → ℝ) (M : Equiv.Perm (Fin n) → Fin n → ℝ) :
    avgWelfare v M = ∑ k, rankAvg M k * v k := by
  unfold avgWelfare rankAvg
  have h1 : ∀ τ : Equiv.Perm (Fin n), ∑ i, M τ i * v (τ i) = ∑ k, M τ (τ⁻¹ k) * v k := by
    intro τ
    rw [← Equiv.sum_comp τ⁻¹ (fun i => M τ i * v (τ i))]
    exact Finset.sum_congr rfl fun k _ => by simp
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]; ring

lemma rankAvg_nonneg {n : ℕ} {M : Equiv.Perm (Fin n) → Fin n → ℝ} (hM : IsMech M) (k : Fin n) :
    0 ≤ rankAvg M k := by
  unfold rankAvg
  exact mul_nonneg (by have := fact_pos n; positivity)
    (Finset.sum_nonneg fun τ _ => (hM τ).1 _)

lemma rankAvg_sum_le {n : ℕ} {M : Equiv.Perm (Fin n) → Fin n → ℝ} (hM : IsMech M) :
    ∑ k, rankAvg M k ≤ 1 := by
  unfold rankAvg
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : ∀ τ : Equiv.Perm (Fin n), ∑ k, M τ (τ⁻¹ k) ≤ 1 := by
    intro τ
    rw [Equiv.sum_comp τ⁻¹ (fun i => M τ i)]
    exact (hM τ).2
  have h2 : ∑ τ : Equiv.Perm (Fin n), ∑ k, M τ (τ⁻¹ k) ≤ (n.factorial : ℝ) := by
    calc _ ≤ ∑ τ : Equiv.Perm (Fin n), (1 : ℝ) := Finset.sum_le_sum fun τ _ => h1 τ
      _ = _ := by simp [card_perm_fin]
  have hN := fact_pos n
  calc (1 / (n.factorial : ℝ)) * _ ≤ (1 / (n.factorial : ℝ)) * (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 := by field_simp

lemma sum_abs_le_two_tvOut {n : ℕ} (μ ν : Fin n → ℝ) : ∑ i, |μ i - ν i| ≤ 2 * tvOut μ ν := by
  unfold tvOut; nlinarith [abs_nonneg (∑ i, μ i - ∑ i, ν i)]

/-- The averaged rank vector is `(ε, m)`-private for every rank permutation. -/
theorem C9_halfNorm_avg_le {n : ℕ} (m : ℕ) (ε : ℝ) (M : Equiv.Perm (Fin n) → Fin n → ℝ)
    (hpriv : IsSwapPrivate m ε M) (σ' : Equiv.Perm (Fin n)) (hσ' : σ'.support.card ≤ m) :
    halfNorm (rankAvg M) σ' ≤ ε := by
  have hN := fact_pos n
  set N : ℝ := (n.factorial : ℝ) with hNdef
  -- reindexing `τ = σ' * ρ`
  have hshift : ∀ k, rankAvg M (σ' k) = (1 / N) * ∑ ρ : Equiv.Perm (Fin n), M (σ' * ρ) (ρ⁻¹ k) := by
    intro k
    unfold rankAvg
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft σ') (fun τ : Equiv.Perm (Fin n) => M τ (τ⁻¹ (σ' k)))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp [Equiv.Perm.mul_apply, mul_inv_rev]
  have hd : ∀ k, rankAvg M k - rankAvg M (σ' k)
      = (1 / N) * ∑ ρ : Equiv.Perm (Fin n), (M ρ (ρ⁻¹ k) - M (σ' * ρ) (ρ⁻¹ k)) := by
    intro k
    rw [hshift k, Finset.sum_sub_distrib]
    unfold rankAvg; ring
  have hper : ∀ ρ : Equiv.Perm (Fin n),
      ∑ k, |M ρ (ρ⁻¹ k) - M (σ' * ρ) (ρ⁻¹ k)| ≤ 2 * ε := by
    intro ρ
    rw [Equiv.sum_comp ρ⁻¹ (fun i => |M ρ i - M (σ' * ρ) i|)]
    have e : σ' * ρ = ρ * (ρ⁻¹ * σ' * ρ) := by simp [mul_assoc]
    rw [e]
    have := sum_abs_le_two_tvOut (M ρ) (M (ρ * (ρ⁻¹ * σ' * ρ)))
    have h2 := hpriv ρ (ρ⁻¹ * σ' * ρ) (by rw [card_support_conj']; exact hσ')
    linarith
  unfold halfNorm
  simp only [hd]
  calc (1 / 2 : ℝ) * ∑ k, |(1 / N) * ∑ ρ : Equiv.Perm (Fin n), (M ρ (ρ⁻¹ k) - M (σ' * ρ) (ρ⁻¹ k))|
      ≤ (1 / 2 : ℝ) * ∑ k, (1 / N) * ∑ ρ : Equiv.Perm (Fin n), |M ρ (ρ⁻¹ k) - M (σ' * ρ) (ρ⁻¹ k)| := by
        gcongr with k _
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = (1 / 2 : ℝ) * ((1 / N) * ∑ ρ : Equiv.Perm (Fin n), ∑ k, |M ρ (ρ⁻¹ k) - M (σ' * ρ) (ρ⁻¹ k)|) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 2 : ℝ) * ((1 / N) * ∑ ρ : Equiv.Perm (Fin n), (2 * ε)) := by
        gcongr with ρ _
        exact hper ρ
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_perm_fin, ← hNdef]; field_simp

/-- **C9 (Theorem 28 on one orbit).** For antitone `v ≥ 0`, any `(ε, m)`-swap-private mechanism has
average welfare at most `∑ λ v̄` for some `λ` in the simplex with `∑ λ ℓ ≤ ε`. Strict
antitonicity of `v` is not needed. -/
theorem C9_orbit {n : ℕ} (m : ℕ) (hm : m ≤ n) (hn : 0 < n) (v : Fin n → ℝ) (hv : Antitone v)
    (hv0 : ∀ k, 0 ≤ v k) (ε : ℝ) (M : Equiv.Perm (Fin n) → Fin n → ℝ) (hM : IsMech M)
    (hpriv : IsSwapPrivate m ε M) :
    ∃ l : Fin n → ℝ, InSimplex l ∧ ∑ j, l j * ell n m j ≤ ε ∧ avgWelfare v M ≤ ∑ j, l j * vbar v j := by
  set p := rankAvg M with hp
  set q : Fin n → ℝ := fun k => p (decr p k) with hq
  have hLq : Lfun n (m / 2) q ≤ ε := by
    obtain ⟨σ, hσ, he⟩ := (C6_max m hm p).1
    rw [he]; exact C9_halfNorm_avg_le m ε M hpriv σ hσ
  have hq0 : ∀ k, 0 ≤ q k := fun k => rankAvg_nonneg hM _
  have hqs : ∑ k, q k ≤ 1 := by
    have : ∑ k, q k = ∑ k, p k := Equiv.sum_comp (decr p) p
    rw [this]; exact rankAvg_sum_le hM
  obtain ⟨l, hl, hl1, hl2⟩ := C8a m hm hn v hv0 ε q (decr_antitone p) hq0 hqs hLq
  refine ⟨l, hl, hl1, ?_⟩
  rw [welfare_eq_rankAvg]
  exact (C7_rearrangement p v hv).trans hl2

/-! ## C10: achievability -/

theorem C10_achievability {n : ℕ} (m : ℕ) (hm : m ≤ n) (v : Fin n → ℝ) (ε : ℝ) (l : Fin n → ℝ)
    (hl : InSimplex l) (hε : ∑ j, l j * ell n m j ≤ ε) :
    let p : Fin n → ℝ := fun k => ∑ j, l j * ulot j k
    let M : Equiv.Perm (Fin n) → Fin n → ℝ := fun τ i => p (τ i)
    IsMech M ∧ IsSwapPrivate m ε M ∧ (∀ τ, ∑ i, M τ i * v (τ i) = ∑ j, l j * vbar v j) ∧
      avgWelfare v M = ∑ j, l j * vbar v j := by
  intro p M
  obtain ⟨hpa, hp0, hps, hpL, hpv⟩ := C8b m hm v ε l hl hε
  have hsumτ : ∀ τ : Equiv.Perm (Fin n), ∑ i, M τ i = 1 := by
    intro τ
    show ∑ i, p (τ i) = 1
    rw [Equiv.sum_comp τ p]; exact hps
  have hW : ∀ τ : Equiv.Perm (Fin n), ∑ i, M τ i * v (τ i) = ∑ j, l j * vbar v j := by
    intro τ
    show ∑ i, p (τ i) * v (τ i) = _
    rw [Equiv.sum_comp τ (fun i => p i * v i)]; exact hpv
  refine ⟨fun τ => ⟨fun i => hp0 _, (hsumτ τ).le⟩, ?_, hW, ?_⟩
  · intro τ σ hσ
    unfold tvOut
    have h1 : ∑ i, M τ i = ∑ i, M (τ * σ) i := by rw [hsumτ, hsumτ]
    rw [h1, sub_self, abs_zero, add_zero]
    have hh : halfNorm p (τ * σ * τ⁻¹) ≤ Lfun n (m / 2) p :=
      C4_halfNorm_le m hm p hpa _ (by rw [card_support_conj'']; exact hσ)
    have e : halfNorm p (τ * σ * τ⁻¹) = (1 / 2) * ∑ i, |M τ i - M (τ * σ) i| := by
      have := halfNorm_conj p τ (τ * σ * τ⁻¹)
      rw [← this]
      unfold halfNorm
      have e2 : τ⁻¹ * (τ * σ * τ⁻¹) * τ = σ := by simp [mul_assoc]
      rw [e2]
      simp [M, Equiv.Perm.mul_apply]
    rw [← e]; linarith
  · unfold avgWelfare
    simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_perm_fin]; have := fact_pos n; field_simp

/-! ## The program of Lemma 33 and Corollary 29 -/

/-- Feasible weights of the program `Φ_{m,ε}`. -/
def Feasible (n m : ℕ) (ε : ℝ) (l : Fin n → ℝ) : Prop := InSimplex l ∧ ∑ j, l j * ell n m j ≤ ε

/-- The set of values of the program. -/
def progSet (n m : ℕ) (v : Fin n → ℝ) (ε : ℝ) : Set ℝ :=
  {x | ∃ l, Feasible n m ε l ∧ x = ∑ j, l j * vbar v j}

lemma ell_nonneg {n : ℕ} (m : ℕ) (j : Fin n) : 0 ≤ ell n m j := by
  unfold ell; positivity

/-- Dual certificate: `v̄_j ≤ a + b ℓ_j` for all `j` (with `b ≥ 0`) bounds the program by `a + b ε`. -/
lemma certificate {n m : ℕ} (v : Fin n → ℝ) (ε a b : ℝ) (hb : 0 ≤ b)
    (hc : ∀ j, vbar v j ≤ a + b * ell n m j) {l : Fin n → ℝ} (hl : Feasible n m ε l) :
    ∑ j, l j * vbar v j ≤ a + b * ε := by
  calc ∑ j, l j * vbar v j ≤ ∑ j, l j * (a + b * ell n m j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hl.1.1 j)
    _ = a * ∑ j, l j + b * ∑ j, l j * ell n m j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ a + b * ε := by
        rw [hl.1.2]; nlinarith [hl.2]

/-- Indicator vector `e_i`. -/
def ebas {n : ℕ} (i : Fin n) : Fin n → ℝ := fun j => if j = i then 1 else 0

lemma sum_ebas_mul {n : ℕ} (i : Fin n) (f : Fin n → ℝ) : ∑ j, ebas i j * f j = f i := by
  simp [ebas]

lemma ell_pos {n : ℕ} (m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) (j : Fin n) (hj : j.val + 1 < n) :
    0 < ell n m j := by
  unfold ell
  have : 1 ≤ min (j.val + 1) (min (m / 2) (n - (j.val + 1))) := by omega
  have h : (1 : ℝ) ≤ ((min (j.val + 1) (min (m / 2) (n - (j.val + 1))) : ℕ) : ℝ) := by exact_mod_cast this
  positivity

lemma vbar_le_first {n : ℕ} (v : Fin n → ℝ) (hv : Antitone v) (hn : 0 < n) (j : Fin n) :
    vbar v j ≤ v ⟨0, hn⟩ := by
  unfold vbar
  have hJ : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hJ]
  calc ∑ k ∈ univ.filter (fun k : Fin n => k ≤ j), v k
      ≤ ∑ k ∈ univ.filter (fun k : Fin n => k ≤ j), v ⟨0, hn⟩ :=
        Finset.sum_le_sum fun k _ => hv (by rw [Fin.le_def]; simp)
    _ = v ⟨0, hn⟩ * ((j.val : ℝ) + 1) := by
        rw [Finset.sum_const, card_filter_le_fin]; simp [mul_comm]

/-- **C11(i), `ε = 0`.** Every feasible `λ` is supported on the last index, so the value is the mean. -/
theorem C11_i_zero {n : ℕ} (m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) (v : Fin n → ℝ) (l : Fin n → ℝ)
    (hl : Feasible n m 0 l) :
    (∀ j : Fin n, j.val + 1 < n → l j = 0) ∧
      ∑ j, l j * vbar v j = vbar v ⟨n - 1, by omega⟩ := by
  have hn : 0 < n := by omega
  have hz : ∀ j ∈ (univ : Finset (Fin n)), l j * ell n m j = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hl.1.1 j) (ell_nonneg m j)).mp ?_ 
    exact le_antisymm hl.2 (Finset.sum_nonneg fun j _ => mul_nonneg (hl.1.1 j) (ell_nonneg m j))
  have h0 : ∀ j : Fin n, j.val + 1 < n → l j = 0 := by
    intro j hj
    have := hz j (Finset.mem_univ j)
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (ell_pos m hm2 hmn j hj).ne'
  refine ⟨h0, ?_⟩
  set last : Fin n := ⟨n - 1, by omega⟩
  have : ∀ j, l j * vbar v j = l j * vbar v last := by
    intro j
    by_cases h : j = last
    · rw [h]
    · have : j.val + 1 < n := by
        have h1 : j.val ≠ n - 1 := fun hh => h (Fin.ext hh)
        have := j.isLt; omega
      rw [h0 j this]; ring
  simp only [this]
  rw [← Finset.sum_mul, hl.1.2, one_mul]

/-- **C11(i), `ε = 0`, the value is exactly the mean** (as a set). -/
theorem C11_i_zero_value {n : ℕ} (m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) (v : Fin n → ℝ) :
    progSet n m v 0 = {vbar v ⟨n - 1, by omega⟩} := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact (C11_i_zero m hm2 hmn v l hl).2
  · intro hx
    have hx : x = vbar v ⟨n - 1, by omega⟩ := hx
    refine ⟨ebas ⟨n - 1, by omega⟩, ⟨⟨fun j => by unfold ebas; split_ifs <;> norm_num, ?_⟩, ?_⟩, ?_⟩
    · simp [ebas]
    · rw [sum_ebas_mul, ell_last m _ (by simp; omega)]
    · rw [hx, sum_ebas_mul]

/-- **C11(i), `ε = 1`.** The first-best `e_0` is feasible and no feasible value exceeds `v 0`. -/
theorem C11_i_one {n : ℕ} (m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) (v : Fin n → ℝ) (hv : Antitone v) :
    IsGreatest (progSet n m v 1) (v ⟨0, by omega⟩) := by
  have hn : 0 < n := by omega
  constructor
  · refine ⟨ebas ⟨0, hn⟩, ⟨⟨fun j => by unfold ebas; split_ifs <;> norm_num, by simp [ebas]⟩, ?_⟩, ?_⟩
    · rw [sum_ebas_mul]
      unfold ell
      have : min (0 + 1) (min (m / 2) (n - (0 + 1))) = 1 := by simp; omega
      simp [this]
    · rw [sum_ebas_mul]
      unfold vbar
      have : (univ.filter (fun k : Fin n => k ≤ ⟨0, hn⟩)) = {⟨0, hn⟩} := by
        ext k; simp [Fin.le_def, Fin.ext_iff]
      simp [this]
  · rintro x ⟨l, hl, rfl⟩
    calc ∑ j, l j * vbar v j ≤ ∑ j, l j * v ⟨0, hn⟩ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (vbar_le_first v hv hn j) (hl.1.1 j)
      _ = v ⟨0, hn⟩ := by rw [← Finset.sum_mul, hl.1.2, one_mul]

/-- **C8(a) needs `v ≥ 0`** (only `∑ v ≥ 0` is used). Counterexample: `n = m = 2`, `v = (-1, -2)`,
`ε = 0`, `p = 0`. Every feasible `λ` has value `mean v = -3/2 < 0 = ∑ p v`. -/
theorem C8a_fails_without_v_nonneg :
    ¬ ∃ l : Fin 2 → ℝ, InSimplex l ∧ ∑ j, l j * ell 2 2 j ≤ 0 ∧
      ∑ k, (0 : ℝ) * (![-1, -2] : Fin 2 → ℝ) k ≤ ∑ j, l j * vbar (![-1, -2] : Fin 2 → ℝ) j := by
  rintro ⟨l, hl, hε, hle⟩
  have := (C11_i_zero (n := 2) 2 le_rfl le_rfl (![-1, -2] : Fin 2 → ℝ) l ⟨hl, hε⟩).2
  rw [this] at hle
  have hb : vbar (![-1, -2] : Fin 2 → ℝ) ⟨2 - 1, by omega⟩ = -3 / 2 := by
    simp [vbar, Finset.sum_filter, Fin.sum_univ_two]; norm_num
  rw [hb] at hle
  simp at hle
  linarith

/-! ### C11(ii): `m = 2` -/

/-- Partial sums `s_j = ∑_{k ≤ j} (v_k - c)`. -/
noncomputable def sPart {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (j : Fin n) : ℝ :=
  ∑ k ∈ univ.filter (fun k : Fin n => k ≤ j), (v k - c)

lemma vbar_sub_const {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (j : Fin n) :
    vbar v j - c = sPart v c j / ((j.val : ℝ) + 1) := by
  unfold vbar sPart
  have hJ : ((j.val : ℝ) + 1) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_le_fin]
  simp only [nsmul_eq_mul]
  push_cast
  field_simp

lemma ell_two {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ell n 2 j = if j.val + 1 < n then 1 / ((j.val : ℝ) + 1) else 0 := by
  unfold ell
  by_cases h : j.val + 1 < n
  · have : min (j.val + 1) (min (2 / 2) (n - (j.val + 1))) = 1 := by omega
    rw [this]; simp [h]
  · have h' : j.val + 1 = n := by have := j.isLt; omega
    have : min (j.val + 1) (min (2 / 2) (n - (j.val + 1))) = 0 := by omega
    rw [this]; simp [h]

/-- Initial-segment property of the set of fees above a level `c`. -/
lemma initseg {n : ℕ} (v : Fin n → ℝ) (hv : Antitone v) (c : ℝ) (k : Fin n) :
    c < v k ↔ k.val < (univ.filter (fun k : Fin n => c < v k)).card := by
  constructor
  · intro hk
    have : Finset.Iic k ⊆ univ.filter (fun k : Fin n => c < v k) := by
      intro x hx
      simp only [Finset.mem_Iic] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hk (hv hx)
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro hk
    by_contra hcon
    push Not at hcon
    have : univ.filter (fun k : Fin n => c < v k) ⊆ Finset.Iio k := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_Iio]
      by_contra hxk
      push Not at hxk
      have := hv hxk
      linarith
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

lemma sPart_le_max {n : ℕ} (v : Fin n → ℝ) (hv : Antitone v) (c : ℝ) (r : ℕ)
    (hr : r = (univ.filter (fun k : Fin n => c < v k)).card) (h1 : 1 ≤ r) (h2 : r ≤ n) (j : Fin n) :
    sPart v c j ≤ sPart v c ⟨r - 1, by omega⟩ := by
  set j' : Fin n := ⟨r - 1, by omega⟩ with hj'
  have hpos : ∀ k : Fin n, k.val < r → 0 < v k - c := fun k hk => by
    have := (initseg v hv c k).mpr (by omega); linarith
  have hneg : ∀ k : Fin n, r ≤ k.val → v k - c ≤ 0 := fun k hk => by
    have := (initseg v hv c k).not.mpr (by omega); push Not at this; linarith
  unfold sPart
  rcases le_total j j' with h | h
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans h
    · intro k hk _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have : k.val ≤ r - 1 := by
        rw [Fin.le_def] at hk; simpa [hj'] using hk
      exact (hpos k (by omega)).le
  · have hsub : univ.filter (fun k : Fin n => k ≤ j') ⊆ univ.filter (fun k : Fin n => k ≤ j) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans h
    rw [← Finset.sum_sdiff hsub]
    have : ∑ k ∈ univ.filter (fun k : Fin n => k ≤ j) \ univ.filter (fun k : Fin n => k ≤ j'), (v k - c) ≤ 0 := by
      refine Finset.sum_nonpos fun k hk => ?_
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have : r ≤ k.val := by
        have := hk.2; rw [Fin.le_def] at this; simp [hj'] at this; omega
      exact hneg k this
    linarith

lemma sPart_nonneg_at {n : ℕ} (v : Fin n → ℝ) (hv : Antitone v) (c : ℝ) (r : ℕ)
    (hr : r = (univ.filter (fun k : Fin n => c < v k)).card) (h1 : 1 ≤ r) (h2 : r ≤ n) :
    0 ≤ sPart v c ⟨r - 1, by omega⟩ := by
  unfold sPart
  refine Finset.sum_nonneg fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
  have := (initseg v hv c k).mpr (by omega)
  linarith

lemma vbar_last_eq {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    vbar v ⟨n - 1, by omega⟩ = (∑ k, v k) / (n : ℝ) := by
  unfold vbar
  have : univ.filter (fun k : Fin n => k ≤ ⟨n - 1, by omega⟩) = univ := by
    ext k; simp [Fin.le_def]; omega
  rw [this]
  congr 1
  simp only [Nat.cast_sub hn]; push_cast; ring

lemma mean_lt_first {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : StrictAnti v) :
    vbar v ⟨n - 1, by omega⟩ < v ⟨0, by omega⟩ := by
  rw [vbar_last_eq (by omega), div_lt_iff₀ (by positivity : (0 : ℝ) < n)]
  have : 0 < ∑ k, (v ⟨0, by omega⟩ - v k) := by
    refine Finset.sum_pos' (fun k _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    · have := hv.antitone (show (⟨0, by omega⟩ : Fin n) ≤ k from by rw [Fin.le_def]; simp)
      linarith
    · have := hv (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ from by rw [Fin.lt_def]; simp)
      linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

lemma last_lt_mean {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : StrictAnti v) :
    v ⟨n - 1, by omega⟩ < vbar v ⟨n - 1, by omega⟩ := by
  rw [vbar_last_eq (by omega), lt_div_iff₀ (by positivity : (0 : ℝ) < n)]
  have : 0 < ∑ k, (v k - v ⟨n - 1, by omega⟩) := by
    refine Finset.sum_pos' (fun k _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · have := hv.antitone (show k ≤ (⟨n - 1, by omega⟩ : Fin n) from by rw [Fin.le_def]; have := k.isLt; simp; omega)
      linarith
    · have := hv (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ from by rw [Fin.lt_def]; simp; omega)
      linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- Number of fees strictly above the mean. -/
noncomputable def rAbove {n : ℕ} (v : Fin n → ℝ) (hn : 0 < n) : ℕ :=
  (univ.filter (fun k : Fin n => vbar v ⟨n - 1, by omega⟩ < v k)).card

/-- **C11(ii), counting.** For `n ≥ 2` and strictly decreasing `v`, `1 ≤ r ≤ n - 1`. -/
theorem C11_ii_r_bounds {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : StrictAnti v) :
    1 ≤ rAbove v (by omega) ∧ rAbove v (by omega) ≤ n - 1 := by
  have hanti := hv.antitone
  have h1 := (initseg v hanti (vbar v ⟨n - 1, by omega⟩) ⟨0, by omega⟩).mp (mean_lt_first hn v hv)
  have h2 : ¬ (vbar v ⟨n - 1, by omega⟩ < v ⟨n - 1, by omega⟩) := not_lt.mpr (last_lt_mean hn v hv).le
  have h3 := (initseg v hanti (vbar v ⟨n - 1, by omega⟩) ⟨n - 1, by omega⟩).not.mp h2
  unfold rAbove
  simp only at h1 h3
  omega

/-- **C11(ii), key identity.** `v̄_j - mean = ℓ^{(2)}_j · s_j`. -/
theorem C11_ii_key {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (j : Fin n) :
    vbar v j - vbar v ⟨n - 1, by omega⟩ = ell n 2 j * sPart v (vbar v ⟨n - 1, by omega⟩) j := by
  by_cases h : j.val + 1 < n
  · rw [vbar_sub_const, ell_two hn]
    simp only [h, if_true]; ring
  · have hj : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.isLt; simp; omega)
    have hell : ell n 2 j = 0 := ell_last 2 j (by have := j.isLt; omega)
    rw [hell, zero_mul, hj, sub_self]

/-- `s_j` is maximized at `j = r - 1`. -/
theorem C11_ii_max {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : StrictAnti v) (j : Fin n) :
    sPart v (vbar v ⟨n - 1, by omega⟩) j
      ≤ sPart v (vbar v ⟨n - 1, by omega⟩) ⟨rAbove v (by omega) - 1, by have := C11_ii_r_bounds hn v hv; omega⟩ := by
  have hb := C11_ii_r_bounds hn v hv
  exact sPart_le_max v hv.antitone _ (rAbove v (by omega)) rfl hb.1 (by omega) j

lemma sum_two_ebas {n : ℕ} (a b : Fin n) (α β : ℝ) (f : Fin n → ℝ) :
    ∑ j, (α * ebas a j + β * ebas b j) * f j = α * f a + β * f b := by
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_ebas_mul]

/-- **C11(ii).** Upper bound for `m = 2`: every feasible `λ` has value `≤ mean + ε s_{r-1}`. -/
theorem C11_ii_upper {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : StrictAnti v) (ε : ℝ)
    (l : Fin n → ℝ) (hl : Feasible n 2 ε l) :
    ∑ j, l j * vbar v j ≤ vbar v ⟨n - 1, by omega⟩ +
      ε * sPart v (vbar v ⟨n - 1, by omega⟩) ⟨rAbove v (by omega) - 1, by have := C11_ii_r_bounds hn v hv; omega⟩ := by
  have hb := C11_ii_r_bounds hn v hv
  set c := vbar v ⟨n - 1, by omega⟩ with hc
  set S := sPart v c ⟨rAbove v (by omega) - 1, by omega⟩ with hS
  have hS0 : 0 ≤ S := sPart_nonneg_at v hv.antitone c (rAbove v (by omega)) rfl hb.1 (by omega)
  have hmax := C11_ii_max hn v hv
  have h1 : ∀ j, l j * vbar v j = l j * c + l j * ell n 2 j * sPart v c j := by
    intro j
    have := C11_ii_key hn v j
    rw [← hc] at this
    have : vbar v j = c + ell n 2 j * sPart v c j := by linarith
    rw [this]; ring
  have h2 : ∑ j, l j * vbar v j = c + ∑ j, l j * ell n 2 j * sPart v c j := by
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hl.1.2, one_mul]
  have h3 : ∑ j, l j * ell n 2 j * sPart v c j ≤ ∑ j, l j * ell n 2 j * S :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hmax j) (mul_nonneg (hl.1.1 j) (ell_nonneg 2 j))
  have h4 : ∑ j, l j * ell n 2 j * S ≤ ε * S := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hl.2 hS0
  linarith

/-- **C11(ii).** Attainment for `0 ≤ ε ≤ 1/r`. -/
theorem C11_ii_attain {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : StrictAnti v) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / (rAbove v (by omega) : ℝ)) :
    ∃ l : Fin n → ℝ, Feasible n 2 ε l ∧ ∑ j, l j * vbar v j =
      vbar v ⟨n - 1, by omega⟩ +
      ε * sPart v (vbar v ⟨n - 1, by omega⟩) ⟨rAbove v (by omega) - 1, by have := C11_ii_r_bounds hn v hv; omega⟩ := by
  have hb := C11_ii_r_bounds hn v hv
  set r := rAbove v (by omega : 0 < n) with hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hb.1
  set a : Fin n := ⟨r - 1, by omega⟩ with ha
  set b : Fin n := ⟨n - 1, by omega⟩ with hbdef
  have hεr : ε * r ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hε1 hr0.le
    rwa [one_div, inv_mul_cancel₀ hr0.ne'] at this
  have hell_a : ell n 2 a = 1 / (r : ℝ) := by
    rw [ell_two hn]
    have : a.val + 1 < n := by simp [ha]; omega
    rw [if_pos this]
    congr 1
    show ((r - 1 : ℕ) : ℝ) + 1 = r
    rw [Nat.cast_sub hb.1]; push_cast; ring
  have hell_b : ell n 2 b = 0 := ell_last 2 b (by simp [hbdef]; omega)
  refine ⟨fun j => (ε * r) * ebas a j + (1 - ε * r) * ebas b j, ⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
  · have h1 : 0 ≤ ebas a j := by unfold ebas; split_ifs <;> norm_num
    have h2 : 0 ≤ ebas b j := by unfold ebas; split_ifs <;> norm_num
    have := mul_nonneg (mul_nonneg hε0 hr0.le) h1
    have := mul_nonneg (sub_nonneg.mpr hεr) h2
    simp only; linarith
  · have := sum_two_ebas a b (ε * r) (1 - ε * r) (fun _ => 1)
    simp only [mul_one] at this
    rw [show ∑ j, ((ε * r) * ebas a j + (1 - ε * r) * ebas b j) = _ from this]; ring
  · rw [sum_two_ebas, hell_a, hell_b]
    have : ε * r * (1 / (r : ℝ)) = ε := by field_simp
    linarith
  · rw [sum_two_ebas]
    have key := C11_ii_key hn v a
    rw [← hbdef] at key
    have hvb : vbar v a = vbar v b + ell n 2 a * sPart v (vbar v b) a := by linarith
    rw [hvb, hell_a]
    field_simp
    ring

/-- **C11(ii), the value** for `m = 2`, `0 ≤ ε ≤ 1/r`. -/
theorem C11_ii_value {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) (hv : StrictAnti v) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / (rAbove v (by omega) : ℝ)) :
    IsGreatest (progSet n 2 v ε)
      (vbar v ⟨n - 1, by omega⟩ +
        ε * sPart v (vbar v ⟨n - 1, by omega⟩) ⟨rAbove v (by omega) - 1, by have := C11_ii_r_bounds hn v hv; omega⟩) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨l, hl, he⟩ := C11_ii_attain hn v hv ε hε0 hε1
    exact ⟨l, hl, he.symm⟩
  · rintro x ⟨l, hl, rfl⟩
    exact C11_ii_upper hn v hv ε l hl

/-! ### C11(iii): two users -/

theorem C11_iii (v : Fin 2 → ℝ) (hv : Antitone v) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsGreatest (progSet 2 2 v ε) (((1 + ε) / 2) * v 0 + ((1 - ε) / 2) * v 1) := by
  have hv01 : v 1 ≤ v 0 := hv (by decide)
  have e0 : ell 2 2 0 = 1 := by simp [ell]
  have e1 : ell 2 2 1 = 0 := by simp [ell]
  have b0 : vbar v 0 = v 0 := by simp [vbar, Finset.sum_filter, Fin.sum_univ_two]
  have b1 : vbar v 1 = (v 0 + v 1) / 2 := by
    simp [vbar, Finset.sum_filter, Fin.sum_univ_two]; norm_num
  constructor
  · refine ⟨![ε, 1 - ε], ⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩
    · fin_cases j <;> simp <;> linarith
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two, e0, e1]
    · simp [Fin.sum_univ_two, b0, b1]; ring
  · rintro x ⟨l, hl, rfl⟩
    have h1 := hl.2
    have h2 := hl.1.2
    have h3 := hl.1.1 0
    have h4 := hl.1.1 1
    simp only [Fin.sum_univ_two, e0, e1] at h1 h2 ⊢
    rw [b0, b1]
    have h1' : l 0 ≤ ε := by linarith
    have h5 : l 1 = 1 - l 0 := by linarith
    rw [h5]
    nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 hv01)]

/-! ### C11(iv): `m = n` -/

theorem C11_iv {n : ℕ} (j : Fin n) :
    ell n n j = if j.val + 1 ≤ n / 2 then 1 else ((n : ℝ) - ((j.val : ℝ) + 1)) / ((j.val : ℝ) + 1) := by
  have hj := j.isLt
  have hJ : ((j.val : ℝ) + 1) ≠ 0 := by positivity
  unfold ell
  by_cases h : j.val + 1 ≤ n / 2
  · have : min (j.val + 1) (min (n / 2) (n - (j.val + 1))) = j.val + 1 := by omega
    rw [this, if_pos h]; push_cast; field_simp
  · have : min (j.val + 1) (min (n / 2) (n - (j.val + 1))) = n - (j.val + 1) := by omega
    rw [this, if_neg h]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- A uniform lottery over the top `J ≥ 1` users leaks at most `ε` iff it excludes at most the
lowest `ε/(1+ε)` fraction: `(n-J)/J ≤ ε ↔ n - J ≤ n ε/(1+ε)`. -/
theorem C11_iv_fraction (n J ε : ℝ) (hJ : 0 < J) (hε : 0 ≤ ε) :
    (n - J) / J ≤ ε ↔ n - J ≤ n * (ε / (1 + ε)) := by
  have h1 : 0 < 1 + ε := by linarith
  rw [div_le_iff₀ hJ, mul_div_assoc', le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-! ## R2: the frontier depends on `m` -/

/-- `v = (4, 3, 1, 0)`. -/
def vR2 : Fin 4 → ℝ := ![4, 3, 1, 0]

lemma vbar_R2 : vbar vR2 0 = 4 ∧ vbar vR2 1 = 7 / 2 ∧ vbar vR2 2 = 8 / 3 ∧ vbar vR2 3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [vbar, vR2, Finset.sum_filter, Fin.sum_univ_four] <;> norm_num

lemma ell_R2_m2 : ell 4 2 0 = 1 ∧ ell 4 2 1 = 1 / 2 ∧ ell 4 2 2 = 1 / 3 ∧ ell 4 2 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ell] <;> norm_num

lemma ell_R2_m4 : ell 4 4 0 = 1 ∧ ell 4 4 1 = 1 ∧ ell 4 4 2 = 1 / 3 ∧ ell 4 4 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ell] <;> norm_num

/-- **R2, `m = 2`.** Value `7/2`; certificate `v̄_j ≤ 3 + ℓ^{(2)}_j`, attained at `λ = e_1`. -/
theorem R2_m2 : IsGreatest (progSet 4 2 vR2 (1 / 2)) (7 / 2) := by
  obtain ⟨b0, b1, b2, b3⟩ := vbar_R2
  obtain ⟨e0, e1, e2, e3⟩ := ell_R2_m2
  have cert : ∀ j, vbar vR2 j ≤ 3 + 1 * ell 4 2 j := by
    intro j; fin_cases j <;> simp [b0, b1, b2, b3, e0, e1, e2, e3] <;> norm_num
  refine ⟨⟨ebas 1, ⟨⟨fun j => by unfold ebas; split_ifs <;> norm_num, by simp [ebas]⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [sum_ebas_mul, e1]
  · rw [sum_ebas_mul, b1]
  · rintro x ⟨l, hl, rfl⟩
    have := certificate (m := 2) vR2 (1 / 2) 3 1 (by norm_num) cert hl
    linarith

/-- **R2, `m = 4`.** Value `3`; certificate `v̄_j ≤ 2 + 2 ℓ^{(4)}_j`, attained at `λ = ¼ e_0 + ¾ e_2`. -/
theorem R2_m4 : IsGreatest (progSet 4 4 vR2 (1 / 2)) 3 := by
  obtain ⟨b0, b1, b2, b3⟩ := vbar_R2
  obtain ⟨e0, e1, e2, e3⟩ := ell_R2_m4
  have cert : ∀ j, vbar vR2 j ≤ 2 + 2 * ell 4 4 j := by
    intro j; fin_cases j <;> simp [b0, b1, b2, b3, e0, e1, e2, e3] <;> norm_num
  refine ⟨⟨fun j => (1 / 4) * ebas 0 j + (3 / 4) * ebas 2 j, ⟨⟨fun j => ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have h1 : 0 ≤ ebas 0 j := by unfold ebas; split_ifs <;> norm_num
    have h2 : 0 ≤ ebas 2 j := by unfold ebas; split_ifs <;> norm_num
    simp only; linarith
  · have := sum_two_ebas (0 : Fin 4) 2 (1 / 4) (3 / 4) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; norm_num
  · rw [sum_two_ebas, e0, e2]; norm_num
  · rw [sum_two_ebas, b0, b2]; norm_num
  · rintro x ⟨l, hl, rfl⟩
    have := certificate (m := 4) vR2 (1 / 2) 2 2 (by norm_num) cert hl
    linarith

/-- The frontier depends on `m`: at `ε = 1/2` the values differ (`7/2 ≠ 3`). -/
theorem R2_depends_on_m : (7 / 2 : ℝ) ≠ 3 := by norm_num

/-! ## R3: boosting the top bidder is not optimal at full OLR -/

/-- `v = (3, 2, 0)`. -/
def vR3 : Fin 3 → ℝ := ![3, 2, 0]

lemma vbar_R3 : vbar vR3 0 = 3 ∧ vbar vR3 1 = 5 / 2 ∧ vbar vR3 2 = 5 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [vbar, vR3, Finset.sum_filter, Fin.sum_univ_three] <;> norm_num

lemma ell_R3 : ell 3 3 0 = 1 ∧ ell 3 3 1 = 1 / 2 ∧ ell 3 3 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ell] <;> norm_num

/-- **R3 (value).** `n = 3`, `m = 3`, `ε = 1/2`: value `5/2`, certificate `v̄_j ≤ 2 + ℓ_j`,
attained at `λ = e_1`. -/
theorem R3_value : IsGreatest (progSet 3 3 vR3 (1 / 2)) (5 / 2) := by
  obtain ⟨b0, b1, b2⟩ := vbar_R3
  obtain ⟨e0, e1, e2⟩ := ell_R3
  have cert : ∀ j, vbar vR3 j ≤ 2 + 1 * ell 3 3 j := by
    intro j; fin_cases j <;> simp [b0, b1, b2, e0, e1, e2] <;> norm_num
  refine ⟨⟨ebas 1, ⟨⟨fun j => by unfold ebas; split_ifs <;> norm_num, by simp [ebas]⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [sum_ebas_mul, e1]
  · rw [sum_ebas_mul, b1]
  · rintro x ⟨l, hl, rfl⟩
    have := certificate (m := 3) vR3 (1 / 2) 2 1 (by norm_num) cert hl
    linarith

/-- The rule "include the top bidder with extra probability `ε = 1/2`, otherwise uniform":
rank vector `p = ε e_0 + (1-ε) (1/3, 1/3, 1/3) = (2/3, 1/6, 1/6)`. -/
noncomputable def ruleR3 : Fin 3 → ℝ := fun k => (1 / 2) * (if k = 0 then 1 else 0) + (1 / 2) * (1 / 3)

lemma ruleR3_eq : ruleR3 = fun k => ∑ j, ![(1 / 2 : ℝ), 0, 1 / 2] j * ulot j k := by
  funext k
  fin_cases k <;> simp [ruleR3, ulot, Fin.sum_univ_three] <;> norm_num

/-- **R3 (rule).** The rule is `(1/2, 3)`-swap-private, and its welfare is `7/3 < 5/2`. -/
theorem R3_rule :
    let M : Equiv.Perm (Fin 3) → Fin 3 → ℝ := fun τ i => ruleR3 (τ i)
    IsMech M ∧ IsSwapPrivate 3 (1 / 2) M ∧ (∀ τ, ∑ i, M τ i * vR3 (τ i) = 7 / 3) ∧
      avgWelfare vR3 M = 7 / 3 ∧ (7 / 3 : ℝ) < 5 / 2 := by
  intro M
  obtain ⟨b0, b1, b2⟩ := vbar_R3
  obtain ⟨e0, e1, e2⟩ := ell_R3
  have hl : InSimplex (![(1 / 2 : ℝ), 0, 1 / 2] : Fin 3 → ℝ) := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> simp
    · simp [Fin.sum_univ_three]; norm_num
  have hε : ∑ j, (![(1 / 2 : ℝ), 0, 1 / 2] : Fin 3 → ℝ) j * ell 3 3 j ≤ 1 / 2 := by
    simp [Fin.sum_univ_three, e0, e1, e2]
  have := C10_achievability 3 le_rfl vR3 (1 / 2) _ hl hε
  have hM : M = fun τ i => (fun k => ∑ j, ![(1 / 2 : ℝ), 0, 1 / 2] j * ulot j k) (τ i) := by
    funext τ i; simp only [M]; rw [ruleR3_eq]
  have hval : ∑ j, (![(1 / 2 : ℝ), 0, 1 / 2] : Fin 3 → ℝ) j * vbar vR3 j = 7 / 3 := by
    simp [Fin.sum_univ_three, b0, b1, b2]; norm_num
  rw [hM]
  refine ⟨this.1, this.2.1, fun τ => ?_, ?_, by norm_num⟩
  · rw [this.2.2.1 τ, hval]
  · rw [this.2.2.2, hval]

/-- The maximum of the program is attained (compactness of the feasible set). This is the
existence half of the paper's "`λ*` maximizer". -/
theorem program_attained {n : ℕ} (m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) (v : Fin n → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) :
    ∃ l, Feasible n m ε l ∧ ∀ l', Feasible n m ε l' → ∑ j, l' j * vbar v j ≤ ∑ j, l j * vbar v j := by
  have hn : 0 < n := by omega
  set F : Set (Fin n → ℝ) := {l | Feasible n m ε l} with hF
  have hFeq : F = (⋂ j, {l : Fin n → ℝ | 0 ≤ l j}) ∩ {l | ∑ j, l j = 1} ∩ {l | ∑ j, l j * ell n m j ≤ ε} := by
    ext l; simp [hF, Feasible, InSimplex, and_assoc]
  have hclosed : IsClosed F := by
    rw [hFeq]
    refine ((isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter ?_).inter ?_
    · exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)
        continuous_const
  have hcompact : IsCompact F := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      hclosed ?_
    intro l hl j _
    refine ⟨hl.1.1 j, ?_⟩
    have := Finset.single_le_sum (f := l) (fun i _ => hl.1.1 i) (Finset.mem_univ j)
    linarith [hl.1.2]
  have hne : F.Nonempty := by
    refine ⟨ebas ⟨n - 1, by omega⟩, ⟨fun j => by unfold ebas; split_ifs <;> norm_num, by simp [ebas]⟩, ?_⟩
    rw [sum_ebas_mul, ell_last m _ (by simp; omega)]; exact hε
  obtain ⟨l, hlF, hmax⟩ := hcompact.exists_isMaxOn hne
    ((continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).continuousOn
      (f := fun l : Fin n → ℝ => ∑ j, l j * vbar v j))
  exact ⟨l, hlF, fun l' hl' => isMaxOn_iff.mp hmax l' hl'⟩

/-! ## C12 (stretch): two-point support -/

section C12
variable {n : ℕ}

/-- Support of a weight vector. -/
noncomputable def supp (l : Fin n → ℝ) : Finset (Fin n) := univ.filter (fun j => l j ≠ 0)

lemma neg_of_nonzero (p q r : ℝ) (h1 : p + q + r = 0) (h3 : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    p < 0 ∨ q < 0 ∨ r < 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hp, hq, hr⟩ := hc
  have : p = 0 := by linarith
  have : q = 0 := by linarith
  have : r = 0 := by linarith
  rcases h3 with h | h | h <;> contradiction

lemma exists_direction (ea eb ec wa wb wc : ℝ) :
    ∃ p q r : ℝ, p + q + r = 0 ∧ p * ea + q * eb + r * ec = 0 ∧ 0 ≤ p * wa + q * wb + r * wc ∧
      (p < 0 ∨ q < 0 ∨ r < 0) := by
  have key : ∃ p q r : ℝ, p + q + r = 0 ∧ p * ea + q * eb + r * ec = 0 ∧ (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) := by
    by_cases h : eb - ec = 0 ∧ ec - ea = 0 ∧ ea - eb = 0
    · refine ⟨1, -1, 0, by ring, ?_, Or.inl one_ne_zero⟩
      have := h.2.2; linarith
    · refine ⟨eb - ec, ec - ea, ea - eb, by ring, by ring, ?_⟩
      by_contra hc
      push Not at hc
      exact h ⟨hc.1, hc.2.1, hc.2.2⟩
  obtain ⟨p, q, r, h1, h2, h3⟩ := key
  rcases le_total 0 (p * wa + q * wb + r * wc) with hw | hw
  · exact ⟨p, q, r, h1, h2, hw, neg_of_nonzero p q r h1 h3⟩
  · refine ⟨-p, -q, -r, by linarith, by linarith, by linarith, ?_⟩
    refine neg_of_nonzero _ _ _ (by linarith) ?_
    rcases h3 with h | h | h
    · exact Or.inl (neg_ne_zero.mpr h)
    · exact Or.inr (Or.inl (neg_ne_zero.mpr h))
    · exact Or.inr (Or.inr (neg_ne_zero.mpr h))

/-- Generic ratio-test step: move along `d` until some coordinate of `T` hits zero. -/
lemma ratio_step (l d : Fin n → ℝ) (T : Finset (Fin n)) (hT : ∀ j, j ∉ T → d j = 0)
    (hl : ∀ j, 0 ≤ l j) (hneg : ∃ j ∈ T, d j < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ j, 0 ≤ l j + t * d j) ∧ ∃ j0 ∈ T, l j0 + t * d j0 = 0 := by
  classical
  set N := T.filter (fun j => d j < 0) with hN
  have hNne : N.Nonempty := by
    obtain ⟨j, hj, hd⟩ := hneg
    exact ⟨j, by simp [hN, hj, hd]⟩
  obtain ⟨j0, hj0N, hmin⟩ := Finset.exists_min_image N (fun j => l j / (-(d j))) hNne
  have hj0 : j0 ∈ T ∧ d j0 < 0 := by simpa [hN] using hj0N
  set t := l j0 / (-(d j0)) with ht
  have hdpos : 0 < -(d j0) := by linarith [hj0.2]
  have ht0 : 0 ≤ t := div_nonneg (hl j0) hdpos.le
  refine ⟨t, ht0, fun j => ?_, j0, hj0.1, ?_⟩
  · by_cases hdj : d j < 0
    · have hjT : j ∈ T := by
        by_contra hjT; have := hT j hjT; linarith
      have hjN : j ∈ N := by simp [hN, hjT, hdj]
      have := hmin j hjN
      have hdj' : 0 < -(d j) := by linarith
      have h3 := (le_div_iff₀ hdj').mp this
      have h4 : t * d j = -(t * (-(d j))) := by ring
      linarith
    · push Not at hdj
      nlinarith [hl j, mul_nonneg ht0 hdj]
  · have : t * (-(d j0)) = l j0 := by rw [ht]; exact div_mul_cancel₀ _ hdpos.ne'
    linarith

lemma sum_three_ebas (a b c : Fin n) (p q r : ℝ) (f : Fin n → ℝ) :
    ∑ j, (p * ebas a j + q * ebas b j + r * ebas c j) * f j = p * f a + q * f b + r * f c := by
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_ebas_mul]

/-- One exchange step: three support points can be reduced to two. -/
lemma reduce_support (e w l : Fin n → ℝ) (ε : ℝ) (hl0 : ∀ j, 0 ≤ l j) (hl1 : ∑ j, l j = 1)
    (hle : ∑ j, l j * e j ≤ ε) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : l a ≠ 0) (hb : l b ≠ 0) (hc : l c ≠ 0) :
    ∃ l' : Fin n → ℝ, (∀ j, 0 ≤ l' j) ∧ ∑ j, l' j = 1 ∧ ∑ j, l' j * e j ≤ ε ∧
      ∑ j, l j * w j ≤ ∑ j, l' j * w j ∧ (supp l').card < (supp l).card := by
  classical
  obtain ⟨p, q, r, h1, h2, h3, hneg⟩ := exists_direction (e a) (e b) (e c) (w a) (w b) (w c)
  set d : Fin n → ℝ := fun j => p * ebas a j + q * ebas b j + r * ebas c j with hd
  have hda : d a = p := by simp [hd, ebas, hab, hac]
  have hdb : d b = q := by simp [hd, ebas, hab.symm, hbc]
  have hdc : d c = r := by simp [hd, ebas, hac.symm, hbc.symm]
  have hsum : ∑ j, d j = 0 := by
    have := sum_three_ebas a b c p q r (fun _ => 1)
    simp only [mul_one] at this; rw [this]; exact h1
  have hse : ∑ j, d j * e j = 0 := by rw [sum_three_ebas]; exact h2
  have hsw : 0 ≤ ∑ j, d j * w j := by rw [sum_three_ebas]; exact h3
  have hT : ∀ j, j ∉ ({a, b, c} : Finset (Fin n)) → d j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hd, ebas, hj.1, hj.2.1, hj.2.2]
  have hnegd : ∃ j ∈ ({a, b, c} : Finset (Fin n)), d j < 0 := by
    rcases hneg with h | h | h
    · exact ⟨a, by simp, by rw [hda]; exact h⟩
    · exact ⟨b, by simp, by rw [hdb]; exact h⟩
    · exact ⟨c, by simp, by rw [hdc]; exact h⟩
  obtain ⟨t, ht0, hnn, j0, hj0T, hj0⟩ := ratio_step l d {a, b, c} hT hl0 hnegd
  refine ⟨fun j => l j + t * d j, hnn, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hl1]; ring
  · have : ∑ j, (l j + t * d j) * e j = ∑ j, l j * e j + t * ∑ j, d j * e j := by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [this, hse]; linarith
  · have : ∑ j, (l j + t * d j) * w j = ∑ j, l j * w j + t * ∑ j, d j * w j := by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [this]; nlinarith
  · -- support shrinks strictly
    have hsub : supp (fun j => l j + t * d j) ⊆ supp l := by
      intro j hj
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro hlj
      by_cases hjT : j ∈ ({a, b, c} : Finset (Fin n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hjT
        rcases hjT with rfl | rfl | rfl <;> contradiction
      · rw [hlj, hT j hjT] at hj; simp at hj
    have hj0S : j0 ∈ supp l := by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj0T
      rcases hj0T with rfl | rfl | rfl <;> assumption
    have hj0n : j0 ∉ supp (fun j => l j + t * d j) := by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact hj0
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨j0, hj0S, hj0n⟩)

/-- **C12.** Every feasible `λ` can be replaced by one with at most two nonzero entries and no
smaller value. (General: any nonnegative leakage vector `e` and any value vector `w`.) -/
theorem C12_two_point (e w : Fin n → ℝ) (ε : ℝ) :
    ∀ N : ℕ, ∀ l : Fin n → ℝ, (∀ j, 0 ≤ l j) → ∑ j, l j = 1 → ∑ j, l j * e j ≤ ε →
      (supp l).card ≤ N →
      ∃ l' : Fin n → ℝ, (∀ j, 0 ≤ l' j) ∧ ∑ j, l' j = 1 ∧ ∑ j, l' j * e j ≤ ε ∧
        (supp l').card ≤ 2 ∧ ∑ j, l j * w j ≤ ∑ j, l' j * w j := by
  intro N
  induction N with
  | zero =>
    intro l hl0 hl1 hle hc
    exact ⟨l, hl0, hl1, hle, by omega, le_rfl⟩
  | succ N ih =>
    intro l hl0 hl1 hle hc
    by_cases h2 : (supp l).card ≤ 2
    · exact ⟨l, hl0, hl1, hle, h2, le_rfl⟩
    · push Not at h2
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.mp h2
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
      obtain ⟨l1, h10, h11, h1e, h1w, h1c⟩ :=
        reduce_support e w l ε hl0 hl1 hle a b c hab hac hbc ha hb hc'
      obtain ⟨l', h0, h1, hE, hcard, hw⟩ := ih l1 h10 h11 h1e (by omega)
      exact ⟨l', h0, h1, hE, hcard, h1w.trans hw⟩

/-- **C12 for the program of Lemma 33.** -/
theorem C12_program (m : ℕ) (v : Fin n → ℝ) (ε : ℝ) (l : Fin n → ℝ) (hl : Feasible n m ε l) :
    ∃ l' : Fin n → ℝ, Feasible n m ε l' ∧ (supp l').card ≤ 2 ∧
      ∑ j, l j * vbar v j ≤ ∑ j, l' j * vbar v j := by
  obtain ⟨l', h0, h1, hE, hc, hw⟩ :=
    C12_two_point (ell n m) (vbar v) ε _ l hl.1.1 hl.1.2 hl.2 le_rfl
  exact ⟨l', ⟨⟨h0, h1⟩, hE⟩, hc, hw⟩

end C12

/-! ## C13 (stretch): exchangeable priors -/

section C13
variable {n : ℕ}

/-- The program value `Φ_{m,ε}(v)` (a supremum; bounded by `v 0`). -/
noncomputable def Phi (n m : ℕ) (ε : ℝ) (v : Fin n → ℝ) : ℝ := sSup (progSet n m v ε)

lemma le_Phi {n m : ℕ} (hn : 0 < n) (ε : ℝ) (v : Fin n → ℝ) (hv : Antitone v) {l : Fin n → ℝ}
    (hl : Feasible n m ε l) : ∑ j, l j * vbar v j ≤ Phi n m ε v := by
  refine le_csSup ⟨v ⟨0, hn⟩, ?_⟩ ⟨l, hl, rfl⟩
  rintro x ⟨l', hl', rfl⟩
  calc ∑ j, l' j * vbar v j ≤ ∑ j, l' j * v ⟨0, hn⟩ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (vbar_le_first v hv hn j) (hl'.1.1 j)
    _ = v ⟨0, hn⟩ := by rw [← Finset.sum_mul, hl'.1.2, one_mul]

/-- **C13.** Expected welfare of any `(ε, m)`-swap-private mechanism under a finitely supported
exchangeable prior is at most `E[Φ]`, where `Φ` is the program value at the sorted profile.
Distinctness of coordinates is not used in this direction. -/
theorem C13_exchangeable (m : ℕ) (hm : m ≤ n) (hn : 0 < n) (ε : ℝ)
    (Sup : Finset (Fin n → ℝ)) (μ : (Fin n → ℝ) → ℝ)
    (hμ0 : ∀ f ∈ Sup, 0 ≤ μ f) (hnonneg : ∀ f ∈ Sup, ∀ i, 0 ≤ f i)
    (hclosed : ∀ f ∈ Sup, ∀ τ : Equiv.Perm (Fin n), (f ∘ τ) ∈ Sup)
    (hexch : ∀ f ∈ Sup, ∀ τ : Equiv.Perm (Fin n), μ (f ∘ τ) = μ f)
    (M : (Fin n → ℝ) → Fin n → ℝ)
    (hM : ∀ f ∈ Sup, (∀ i, 0 ≤ M f i) ∧ ∑ i, M f i ≤ 1)
    (hpriv : ∀ f ∈ Sup, ∀ σ : Equiv.Perm (Fin n), σ.support.card ≤ m → tvOut (M f) (M (f ∘ σ)) ≤ ε) :
    ∑ f ∈ Sup, μ f * (∑ i, M f i * f i)
      ≤ ∑ f ∈ Sup, μ f * Phi n m ε (fun k => f (decr f k)) := by
  classical
  set W : (Fin n → ℝ) → ℝ := fun f => ∑ i, M f i * f i with hW
  set N : ℝ := (n.factorial : ℝ) with hN
  have hNpos : 0 < N := fact_pos n
  -- Step 1: invariance under reindexing by τ
  have step1 : ∀ τ : Equiv.Perm (Fin n),
      ∑ f ∈ Sup, μ f * W f = ∑ f ∈ Sup, μ f * W (f ∘ τ) := by
    intro τ
    refine Finset.sum_nbij' (fun g => g ∘ ⇑(τ⁻¹)) (fun f => f ∘ ⇑τ) ?_ ?_ ?_ ?_ ?_
    · intro g hg; exact hclosed g hg τ⁻¹
    · intro f hf; exact hclosed f hf τ
    · intro g hg; funext i; simp
    · intro f hf; funext i; simp
    · intro g hg
      have h1 : (g ∘ ⇑(τ⁻¹)) ∘ ⇑τ = g := by funext i; simp
      have := hexch g hg τ⁻¹
      simp only [h1]
      rw [this]
  -- Step 2: average over τ
  have hE : N * ∑ f ∈ Sup, μ f * W f = ∑ f ∈ Sup, ∑ τ : Equiv.Perm (Fin n), μ f * W (f ∘ τ) := by
    calc N * ∑ f ∈ Sup, μ f * W f = ∑ τ : Equiv.Perm (Fin n), ∑ f ∈ Sup, μ f * W f := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_perm_fin]
      _ = ∑ τ : Equiv.Perm (Fin n), ∑ f ∈ Sup, μ f * W (f ∘ τ) := Finset.sum_congr rfl fun τ _ => step1 τ
      _ = _ := Finset.sum_comm
  have step2 : ∑ f ∈ Sup, μ f * W f
      = ∑ f ∈ Sup, μ f * ((1 / N) * ∑ τ : Equiv.Perm (Fin n), W (f ∘ τ)) := by
    have hp : ∀ f, μ f * ((1 / N) * ∑ τ : Equiv.Perm (Fin n), W (f ∘ τ))
        = (1 / N) * ∑ τ : Equiv.Perm (Fin n), μ f * W (f ∘ τ) := fun f => by
      rw [← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl fun f _ => hp f, ← Finset.mul_sum, ← hE]
    field_simp
  rw [step2]
  refine Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left ?_ (hμ0 f hf)
  -- Step 3: orbit bound
  set v : Fin n → ℝ := fun k => f (decr f k) with hv
  have hva : Antitone v := decr_antitone f
  have hv0 : ∀ k, 0 ≤ v k := fun k => hnonneg f hf _
  have hvτ : ∀ τ : Equiv.Perm (Fin n), (v ∘ ⇑τ) = f ∘ ⇑(decr f * τ) := by
    intro τ; funext i; simp [hv]
  have hvmem : ∀ τ : Equiv.Perm (Fin n), (v ∘ ⇑τ) ∈ Sup := by
    intro τ; rw [hvτ]; exact hclosed f hf _
  set Mv : Equiv.Perm (Fin n) → Fin n → ℝ := fun τ => M (v ∘ ⇑τ) with hMv
  have hMvmech : IsMech Mv := fun τ => hM _ (hvmem τ)
  have hMvpriv : IsSwapPrivate m ε Mv := by
    intro τ σ hσ
    have := hpriv (v ∘ ⇑τ) (hvmem τ) σ hσ
    simpa [hMv, Function.comp_assoc] using this
  obtain ⟨l, hl, hl1, hl2⟩ := C9_orbit m hm hn v hva hv0 ε Mv hMvmech hMvpriv
  have hfeas : Feasible n m ε l := ⟨hl, hl1⟩
  have hle := le_Phi hn ε v hva hfeas
  refine le_trans (le_of_eq ?_) (hl2.trans hle)
  -- `(1/N) ∑_τ W (f ∘ τ) = avgWelfare v Mv`
  have hreidx : ∑ τ : Equiv.Perm (Fin n), W (f ∘ ⇑τ)
      = ∑ τ : Equiv.Perm (Fin n), ∑ i, Mv τ i * v (τ i) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (decr f)⁻¹) (fun τ : Equiv.Perm (Fin n) => ∑ i, Mv τ i * v (τ i))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : f ∘ ⇑τ = v ∘ ⇑((decr f)⁻¹ * τ) := by
      funext i; simp [hv]
    simp only [hW, hMv, Equiv.coe_mulLeft, Function.comp_apply]
    rw [e]
    simp [hv]
  unfold avgWelfare
  rw [hreidx]

end C13

end OLR
