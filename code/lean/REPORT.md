# Lean 4 formalization of "What the Realized Order Reveals": results

This directory formalizes the finite, quantitative results of the extended version of *What the
Realized Order Reveals* in Lean 4 with Mathlib: the leakage lower bound and its supporting lemmas
(Section 4), the privacy-welfare frontier for unit capacity (Section 5), and the order-induced option
(Section 6). Everything is stated over `ℝ`, finite index types and `Finset.sum`; no measure theory is
used. The library is `OLR`, in `OLR/Stat.lean` (statistical cores), `OLR/Priority.lean` (fee
priority), `OLR/Frontier.lean` (the frontier) and `OLR/Option.lean` (the order-induced option).

There is no `sorry`, no `admit` and no added `axiom`. `#print axioms` for every main theorem is in
section 5 and in `AXIOMS.txt`. Items are labelled by group: A (statistical cores), B (fee priority),
C (frontier), D (order-induced option), R (numerical regression checks). The labels prefix the Lean
theorem names.

**Summary.** All items A0 to D5 and R1 to R3 are proved, together with two further results: C12
(optimal weights can be taken with at most two nonzero entries) and C13 (the upper bound for
exchangeable priors). Where a statement of the paper needs a hypothesis it does not state, the
hypothesis is listed in section 3; where dropping it makes the statement false, a counterexample is
proved in Lean (section 4). The one genuine erratum is in Section 5 of the paper: **Lemma 32
(`lem:maxtv`) is false for `m > n`** (`C4_fails_without_m_le_n`). The proof of Lemma 33 (`lem:lp`)
breaks at the same place, namely the coefficient identity (`C1_fails_without`); the statement of
Lemma 33 for `m > n` was not separately refuted. Two smaller points: "`λ_j ≥ 0`" in the proof of
Lemma 33 needs `p ≥ 0` (`C2_lam_nonneg_fails`), and the program equality of Lemma 33 needs `v ≥ 0`,
which the paper does state (`C8a_fails_without_v_nonneg` shows it is necessary). Everything else
holds as stated, in some cases under weaker hypotheses than the paper assumes (section 3, item 9).

## 1. Toolchain and build

| | |
|---|---|
| Lean | 4.36.0 (`leanprover/lean4:v4.36.0`, commit 611c117bfaf7) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`) |
| Build | `cd code/lean && lake exe cache get && lake build` (library `OLR`, files listed in `OLR.lean`); then `lake env lean Axioms.lean` for the axioms |
| Build time | About 60 s wall-clock for the four files with Mathlib already built (Stat about 20 s, Priority about 10 s, Frontier about 25 to 35 s, Option about 15 s). From a fresh clone, including the Mathlib clone and cache download, 3 to 5 min. |

Only targeted Mathlib imports are used; a full `import Mathlib` is avoided because it is slow.

Verification of the build from scratch (13 Dec 2026): the repository was cloned from GitHub (commit
`f14271e`) into an empty directory, and `lake exe cache get && lake build` was run in `code/lean` with
network access. Lake cloned Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, as pinned in
`lake-manifest.json`, the cache was fetched, and all 3596 build jobs completed without errors.
`lake env lean Axioms.lean` on that build gives output identical to `AXIOMS.txt`. `.gitignore`
excludes `.lake/`.

Naming conventions. `ulot j k` is the uniform lottery `u^{(j)}_k` over the top `j+1` ranks (0-indexed
throughout: rank `0` is the highest fee, and the paper's index `j` is `j.val + 1`). `decr p` is the
decreasing rearrangement of `p`, built from `Tuple.sortDesc` (the stable version of `sort ∘ revPerm`;
they coincide for injective `p`). `Feasible n m ε l` says `l` is in the simplex with `∑ l ℓ ≤ ε`;
`progSet n m v ε` is the set of program values and `Phi` is its supremum. `halfNorm p σ` is
`½ ∑ |p i - p (σ i)|`, `tvOut` is total variation with a "none" outcome, and `Lfun` is the functional
`𝓛` of Lemma 33.

## 2. Status table

Paper references: Thm 18 = `thm:bound`, Lem 19 = `lem:marg`, Cor 25 = `cor:priority` (Section 4);
Thm 28 = `thm:frontier`, Cor 29 = `cor:frontier`, Lem 32 = `lem:maxtv`, Lem 33 = `lem:lp`, and
`lem:sym` (Section 5); Prop 34 = `prop:option` (Section 6).

| Item | Paper ref | Lean name(s) | Status | Notes |
|---|---|---|---|---|
| A0 | Thm 18 | `A0_adv_eq`, `A0_le_tv`, `A0_indicator_eq_tv` (Stat) | proved | First part needs only `∑ Q = 1`; tv bound needs `∑ P = ∑ Q`. Equality for the indicator of `{Q < P}`. |
| A1 | Props 10/11/20 | `A1_data_processing` | proved | `push` via fibre sums. |
| A2 | Props 10/11/20 | `A2_independent_coins`, `tv_prodDist` | proved | `C` must be a probability vector (nonneg, sum 1). |
| A3 | Thm 18 | `A3_arith` | proved | |
| A4 | Lem 19 | `A4_swap_le`, `A4_marg_le`, `A4_equal_of_pair_insensitive` | proved | The three sups must range over one common set `S` of fees. |
| B1 | Cor 25 | `B1_priority` (Priority) | proved with added hypothesis | `B ≥ 1`; without it `B - 1` truncates. |
| B2 | Cor 25 | `B2_swap_gap` | proved | World 1 = fees composed with `Equiv.swap u u'`; indicator is 1 then 0. |
| C1 | Lem 33 | `C1_coeff`, `C1_fails_without` (Frontier) | proved with added hypothesis | Needs `2h ≤ n`; `1 ≤ j` is **not** needed. `n=2,h=2,j=1` is a counterexample without `2h ≤ n`. |
| C2 | Lem 33 | `C2_decomp`, `C2_lam_nonneg`, `C2_lam_nonneg_fails`, `C2_sum`, `C2_dot` | proved with added hypothesis | Decomposition and the two identities hold for **every** `p`. `λ_j ≥ 0` needs `p ≥ 0` (only `p_{n-1} ≥ 0` is used). |
| C3 | Lem 33 | `C3_add`, `C3_smul`, `C3_sub`, `C3_sum`, `C3_Lfun_ulot` | proved | Needs `m ≤ n` (through C1). |
| C4 | Lem 32 | `C4_halfNorm_le`, `C4_fails_without_m_le_n` | proved with added hypothesis | Needs `m ≤ n`. Nonnegativity of `p` is **not** needed. |
| C5 | Lem 32 | `C5_support_card`, `C5_attain`, `swapPerm` | proved | Support counted as moved points; needs `m ≤ n`. |
| C6 | Lem 32 | `C6_max` | proved | `IsGreatest` of the set of half-norms; conjugation `halfNorm_conj`, `card_support_conj'`. |
| C7 | Lem 33 | `C7_rearrangement` | proved | Via `Monovary.sum_smul_comp_perm_le_sum_smul`. |
| C8 | Lem 33 | `C8a`, `C8b`, `C8a_fails_without_v_nonneg` | proved with added hypothesis | (a) needs `v ≥ 0` (only `∑ v ≥ 0` used) and `0 < n`; counterexample without it. |
| C9 | Thm 28 | `C9_orbit`, `C9_halfNorm_avg_le` | proved | `v` antitone and `≥ 0` suffice; strictness not needed. `n ≥ 1`. |
| C10 | Thm 28 | `C10_achievability` | proved | `M τ i = p (τ i)`; welfare is exactly `∑ λ v̄` at every `τ` and on average. |
| C11(i) | Cor 29.1 | `C11_i_zero`, `C11_i_zero_value`, `C11_i_one` | proved with added hypotheses | `2 ≤ m ≤ n` (so `n ≥ 2`, `⌊m/2⌋ ≥ 1`). `ε = 0`: `progSet = {mean}`. `ε = 1`: `IsGreatest _ (v 0)`. |
| C11(ii) | Cor 29.2 | `C11_ii_r_bounds`, `C11_ii_key`, `C11_ii_max`, `C11_ii_upper`, `C11_ii_attain`, `C11_ii_value`, `ell_two` | proved with added hypotheses | `n ≥ 2`, `v` strictly antitone. The upper bound holds for **all** `ε ≥ 0`; `ε ≤ 1/r` is only needed for attainment. |
| C11(iii) | Cor 29.3 | `C11_iii` | proved | `0 ≤ ε ≤ 1`. |
| C11(iv) | Cor 29.4 | `C11_iv`, `C11_iv_fraction` | proved | Also the "lowest `ε/(1+ε)` fraction" equivalence. |
| C12 | Thm 28 / Lem 33 | `C12_two_point`, `C12_program`, `program_attained` | proved | Exchange argument (3 support points to 2); general for any `e ≥ 0`, any `w`. `program_attained` adds existence of an exact maximizer by compactness. |
| C13 | Thm 28 | `C13_exchangeable`, `Phi`, `le_Phi` | proved (upper-bound half) | See notes below. |
| D1 | Prop 34 | `D1` (Option) | proved | |
| D2 | Prop 34 | `D2` | proved | No `ε ≥ 0` hypothesis needed (it follows from the support). |
| D3 | Prop 34 | `D3` | proved | |
| D4 | Prop 34 | `D4_identity`, `D4_jensen`, `D4_main`, `D4_osc` | proved with added hypothesis | `D4_main`/`D4_osc` assume `ε ≥ 0` explicitly (derivable from the setting). `D4_osc` is the oscillation form with `D`'s own range. |
| D5 | Prop 34 | `D5` | proved | For every `ε ∈ [0,1]`: hypothesis tight (`tv = ε`), `gain = ε/2 = ε·min(E D⁺, E D⁻) = ε(β-α)/4`. |
| R1 | Prop 14 (admissible assignments) | `R1_tv_one_of_disjoint`, `R1_injective_view`, `R1_deterministic` (Stat) | proved | Randomized view `view ω x`; if the images of the two assignments never meet, `tv = 1`. |
| R2 | Sec. 5 (frontier depends on `m`) | `R2_m2`, `R2_m4`, `R2_depends_on_m` | proved | Values `7/2` (m=2, certificate `v̄_j ≤ 3 + ℓ_j`, `λ = e_1`) and `3` (m=4, certificate `v̄_j ≤ 2 + 2ℓ_j`, `λ = ¼e_0 + ¾e_2`). `IsGreatest`. |
| R3 | Sec. 5 (boosting the top bidder) | `R3_value`, `R3_rule`, `ruleR3` | proved | Value `5/2`. The rule `½e_0 + ½·uniform = (2/3, 1/6, 1/6)` is `(1/2,3)`-swap-private, welfare exactly `7/3 < 5/2` at every `τ`. |

Notes on C13. `C13_exchangeable` states: for a finitely supported prior `μ` on profiles
`Fin n → ℝ` (support closed under coordinate permutations, `μ(f∘τ) = μ(f)`, nonnegative fees) and
any mechanism `M` that is `(ε,m)`-swap-private on the support, `E[W(M;f)] ≤ E[Φ(sorted f)]`.
Distinctness of coordinates is not used in this direction (orbit averaging over permutations replaces
a ranking of users). The paper's full "sup = E[Φ]" is covered per orbit by C9 (upper bound) together
with C10 and `program_attained` (attainment), but the combined equality for a prior is not stated as
a single theorem, and integrable (not finitely supported) priors are not formalized.

## 3. Hypotheses needed beyond the paper's statements

Each entry names the place in the paper where the statement should change.

1. **`m ≤ n` for Lemma 32 and Lemma 33** (Section 5, `lem:maxtv` and `lem:lp`; also used in C1, C3,
   C5, C10). Both lemmas are stated for arbitrary `m`, while Theorem 28 assumes `2 ≤ m ≤ n`. Without
   it Lemma 32 is false (section 4). Fix: add "`m ≤ n`" to both lemma statements, or put
   `h = ⌊min(m,n)/2⌋`.
2. **`p ≥ 0` (only `p_n ≥ 0` is used) for `λ_j ≥ 0`** (Section 5, proof of `lem:lp`, the sentence
   "Every such `p` is uniquely `p = ∑ λ_j u^{(j)}` with `λ_j = j(p_j - p_{j+1}) ≥ 0`"). Here
   `λ_n = n p_n`. In the program `p ≥ 0` is a constraint, so the lemma is correct, but the sentence
   should say "with `p ≥ 0`". Lean: `C2_lam_nonneg_fails` (`n = 1`, `p = (-1)`). The decomposition
   itself and the identities `∑ p = ∑ λ` and `∑ p v = ∑ λ v̄` hold for every `p`.
3. **`v ≥ 0` for the program equality of Lemma 33.** The statement of `lem:lp` already has
   `v_n ≥ 0`. Only `∑ v ≥ 0` is used, and `C8a_fails_without_v_nonneg` shows the hypothesis cannot be
   dropped (`n = m = 2`, `v = (-1,-2)`, `ε = 0`). No change needed; optionally weaken to `v̄_{(n)} ≥ 0`.
4. **`n ≥ 2` and non-constant fees** for Corollary 29, items 1 and 2 (Section 5, `cor:frontier`).
   `1 ≤ r ≤ n-1` needs non-constant fees; `ℓ_1 = 1` needs `n ≥ 2` and `m ≥ 2`; "only the uniform
   lottery is feasible at `ε = 0`" needs `⌊m/2⌋ ≥ 1`. The theorem's hypotheses cover all of this, but
   the corollary should repeat `n ≥ 2`.
5. **`ε ≤ 1/r` is needed only for attainment in Corollary 29, item 2.** The upper bound
   `Φ ≤ f̄ + ε ∑_{k≤r}(f_(k) - f̄)` holds for every `ε ≥ 0` (`C11_ii_upper`). The statement
   "then `Φ = ...`" is correct as written.
6. **`B ≥ 1`** for Corollary 25 (Section 4), where `F.card = B - 1`.
7. **`C` is a probability vector** in A2, and **`∑ P = ∑ Q`** in the total-variation bound of A0.
   Both are implicit in the paper (the objects are probability distributions).
8. **`ε ≥ 0`** in `D4_main` and `D4_osc`, as an explicit hypothesis. It follows from the setting when
   the support is nonempty.
9. **Hypotheses that are not needed** (the paper is stronger than stated): strict antitonicity of `v`
   in the upper bound of Theorem 28 (C9, C13); nonnegativity of `p` in Lemma 32 (C4 to C6); `1 ≤ j`
   in the coefficient identity C1.

## 4. Statements that fail without their hypotheses

With the standing hypotheses of the paper (`2 ≤ m ≤ n`) every formalized statement holds. The
following are false if the named hypothesis is dropped, each with a counterexample proved in Lean:

| Statement | Lean counterexample | Smallest instance |
|---|---|---|
| Lemma 32 (`lem:maxtv`) for arbitrary `m` | `C4_fails_without_m_le_n` | `n = 2`, `m = 4` (`h = 2`), `p = (1,0)`, `σ` the transposition: `½‖p - p∘σ‖₁ = 1`, but `∑_{i≤h}(p_[i] - p_[n+1-i]) = (1-0) + (0-1) = 0`, i.e. `𝓛 p = 0`. |
| Coefficient identity C1 without `2h ≤ n` | `C1_fails_without` | `n = 2`, `h = 2`, `j = 1`: `min 1 2 - (1 - 0) = 0 ≠ 1 = min 1 (min 2 1)`. |
| `λ_j ≥ 0` for antitone `p` | `C2_lam_nonneg_fails` | `n = 1`, `p = (-1)`: `λ_0 = -1`. |
| C8(a) without `v ≥ 0` | `C8a_fails_without_v_nonneg` | `n = m = 2`, `v = (-1,-2)`, `ε = 0`, `p = 0`: every feasible `λ` has value `-3/2 < 0`. |

## 5. `#print axioms` output (every main theorem; also in `AXIOMS.txt`)

Only `propext`, `Classical.choice` and `Quot.sound` appear (`C1_coeff` uses fewer). There is no
`sorryAx`.

```
'OLR.A0_adv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.A0_le_tv' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.A0_indicator_eq_tv' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.A1_data_processing' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.A2_independent_coins' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.A3_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.A4_swap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.A4_marg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.R1_injective_view' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.B1_priority' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.B2_swap_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C1_coeff' depends on axioms: [propext, Quot.sound]
'OLR.C2_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C2_lam_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C2_lam_nonneg_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C3_Lfun_ulot' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C4_halfNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C4_fails_without_m_le_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C5_support_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C5_attain' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C6_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C7_rearrangement' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C8a' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C8b' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C9_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C10_achievability' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_i_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_i_zero_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_i_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_ii_r_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_ii_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_ii_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_ii_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_ii_attain' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_ii_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_iii' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_iv' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C12_two_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C12_program' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C13_exchangeable' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.program_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.D1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.D2' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.D3' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.D4_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.D4_jensen' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.D4_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.D4_osc' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.D5' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.R2_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.R2_m4' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.R3_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.R3_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C1_fails_without' does not depend on any axioms
'OLR.C8a_fails_without_v_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C9_halfNorm_avg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.C11_iv_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.R1_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound]
'OLR.R2_depends_on_m' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Repairs and observations on the paper's proofs (statements survive)

1. **Lemma 32, silent use of `m ≤ n`** (Section 5, proof of `lem:maxtv`). Two steps need `2h ≤ n`:
   "adding the terms `p_[i] - p_[n+1-i] ≥ 0` for `k < i ≤ h` only increases it" (the terms are
   negative once `i > n/2`), and "swaps the `i`-th largest with the `i`-th smallest for each `i ≤ h`,
   which moves `2h ≤ m` coordinates" (the pairs overlap when `2h > n`). The formal proof uses `m ≤ n`
   at exactly these points (`C5_support_card`, `C5_attain`) and in `C3_Lfun_ulot`.
2. **A different proof route for the upper bound of Lemma 32.** The formalization does not follow the
   `T ∩ σ(T)` cancellation. Instead: (a) Abel-decompose `p = ∑ λ_j u_j`; (b) bound
   `½‖u_j - u_j∘σ‖₁ ≤ ℓ_j` directly (`card_exit_le`: the set of elements leaving the top `j` has a
   disjoint image of equal size inside `σ.support`, so `2·#exit ≤ m`, `#exit ≤ j` and
   `#exit ≤ n - j`); (c) subadditivity of the half-norm; (d) linearity of `𝓛`. Nonnegativity of `p`
   is removed by subtracting `p_{n-1}`: a constant has zero half-norm, and `𝓛(const) = 0` because the
   top and bottom `h`-blocks have equal size. Hence the hypothesis `p ≥ 0` in Lemma 32 is unnecessary.
3. **Support count.** The attaining permutation (`swapPerm`) is an involution on `Fin n` that
   reverses the first and last `h` ranks. Its support is a subset of those `2h` points regardless of
   ties among the entries of `p`, so `support.card ≤ 2h ≤ m`. The support is the set of moved points,
   not of changed values; only the subset bound is needed and proved.
4. **Lemma 33 relies on three side conditions:** `2h ≤ n` (for `𝓛(u^{(j)}) = ℓ_j`), `p ≥ 0` (for
   `λ ≥ 0`) and `v ≥ 0` (for padding mass onto `λ_n`). All three hold under the program's constraints
   and the hypotheses of Theorem 28; they are exactly where a variant with `m > n`, signed `p` or
   negative fees would break.
5. **Symmetrization and ranking.** In the paper's route, `lem:sym` and the rank-vector discussion
   need a ranking of users by fee, hence distinct coordinates. The formal proof of the upper bound
   (C9) averages `M τ (τ⁻¹ k)` over all `τ` instead, never ranks users, and works with ties. The
   reindexing is `τ = σ' * ρ` together with `σ' * ρ = ρ * (ρ⁻¹ σ' ρ)`. The convention `τ * σ` for
   "profile `τ` with the fees of the users moved by `σ` permuted" agrees with the paper's
   `(σ f)_i = f_{σ⁻¹ i}`, because the set of `σ` with support at most `m` is closed under inverses.
6. **Corollary 29, item 2** is correct as stated (1-indexed `r`, maximum of `s_j` at `j = r`); the
   `C11_ii_*` theorems are the 0-indexed versions (`r - 1`). The key identity
   `v̄_j - v̄_{(n)} = ℓ_j s_j` holds for all `j`, including `j = n`, where both sides are `0`.
7. **Proposition 34** needs no repair. The case split on the sign of `E[d]` is mirrored by `D2`. The
   bound `V^ord ≤ ε osc(D)/4` is in terms of `osc(D)`, the range of `D` (not of `d`); `D4_osc` proves
   it for the range of `D` via `D3` on the product space `X × Ω`.
8. **Two-index maximizer in Theorem 28.** `C12_program` (every feasible `λ` is dominated by one with at
   most two nonzero entries) together with `program_attained` (an exact maximizer exists, by
   compactness of the feasible set) formalizes the paper's appeal to basic solutions of a linear
   program. The program in `lem:lp` first appears with the constraint `∑ λ_j ≤ 1`; `C8a` reduces it to
   the equality form before C12 applies.

## 7. Scope

Not covered:

* The combined statement "sup = E[Φ]" for a prior as a single theorem (the upper bound for finitely
  supported exchangeable priors and the per-orbit attainment are proved separately), and integrable
  or continuous priors.
* The computational reductions of the paper (IND-CCA and zero-knowledge hybrids, the zero-knowledge
  step of Proposition 14, Lemma 23 as a cryptographic reduction, and the bound of Proposition 36).
  Group A covers their statistical skeleton.
