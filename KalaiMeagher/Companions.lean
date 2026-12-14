/-
Copyright 2026 Lucas Daniel Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import KalaiMeagher.Defs

/-!
# Companion Equivalences, Small-`n` Locks, and Baseline Witnesses

Unselected companion theorems accompanying `Solution.lean` that verify:
1. Equivalence with locally restated diagonal/non-star formulas (`isChord_iff_oma_isDiagonal`,
   `isNonTrivialIntersecting_iff_oma`) and absence of spurious chords or ear chords from
   natural-subtraction truncation for `n ≤ 3` (`not_isChord_of_le_three`,
   `not_isEar_of_le_three`; note that `∅` still satisfies `IsTriangulation n ∅` and
   `ambientTriangulations n = {∅}` for `n = 0, 1, 2, 3`, while all polygon theorems restrict
   to `n ≥ 4`).
2. Exact `n = 4` chord, ear, and triangulation sets, plus absence of non-trivial intersecting
   families at `n = 4` and `n = 5` and explicit `HM(6) ≥ 4` witness attainment.
3. Singleton disjoint-triangulation non-degeneracy (`singleton_isDisjointTriangulationSet`),
   `HasFractionalCliqueNumber 4 1`, and strict rational gaps `C_{n-3} < ω_f(G_n)` for `5 ≤ n ≤ 8`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KalaiMeagher.Audit

/-! ## 1. Upstream Diagonal Equivalence and Small-`n` Truncation Locks -/

/-- Pointwise logical equivalence between `IsChord` and the locally restated diagonal formula
`c.1 < c.2 ∧ c.2 < n ∧ c.1 + 1 ≠ c.2 ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)` used in
`open-math-agents` (`statements/mo-114646.lean`, not imported as a Lean dependency). -/
theorem isChord_iff_oma_isDiagonal (n : ℕ) (c : ℕ × ℕ) :
    IsChord n c ↔ (c.1 < c.2 ∧ c.2 < n ∧ c.1 + 1 ≠ c.2 ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)) := by
  rcases c with ⟨a, b⟩
  simp only [IsChord]
  omega

/-- No polygon with `n ≤ 3` has any internal chord (`0`-truncation of `n - 1` introduces no
spurious chords). -/
theorem not_isChord_of_le_three {n : ℕ} (hn : n ≤ 3) (c : ℕ × ℕ) : ¬ IsChord n c := by
  rcases c with ⟨a, b⟩
  simp only [IsChord]
  omega

/-- No polygon with `n ≤ 3` has any ear chord (`0`-truncation of `n - 2` and `n - 1` introduces
no spurious ears because `IsEar` guards with `IsChord`). -/
theorem not_isEar_of_le_three {n : ℕ} (hn : n ≤ 3) (c : ℕ × ℕ) : ¬ IsEar n c := by
  intro h
  exact not_isChord_of_le_three hn c h.1

/-! ## 2. Ambient Membership Bridge and Exact `n = 4` Enumeration Locks -/

/-- Computable finite set of all chords of the `n`-gon. -/
def chordsFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun c =>
    decide (c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)))

/-- Computable finite set of all ear chords of the `n`-gon. -/
def earsFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun c =>
    decide ((c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)) ∧
      (c.2 = c.1 + 2 ∨ (c.1 = 0 ∧ c.2 = n - 2) ∨ (c.1 = 1 ∧ c.2 = n - 1))))

theorem mem_chordsFinset_iff (n : ℕ) (c : ℕ × ℕ) : c ∈ chordsFinset n ↔ IsChord n c := by
  rcases c with ⟨a, b⟩
  simp only [chordsFinset, IsChord, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    decide_eq_true_eq]
  omega

theorem mem_earsFinset_iff (n : ℕ) (c : ℕ × ℕ) : c ∈ earsFinset n ↔ IsEar n c := by
  rcases c with ⟨a, b⟩
  simp only [earsFinset, IsEar, IsChord, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    decide_eq_true_eq]
  omega

/-- Exact specification bridge for `ambientTriangulations n` across all `n : ℕ`. -/
theorem mem_ambientTriangulations_iff (n : ℕ) (T : Finset (ℕ × ℕ)) :
    T ∈ ambientTriangulations n ↔ IsTriangulation n T := by
  simp only [ambientTriangulations, IsTriangulation, IsChord, Crosses,
    Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_product,
    Finset.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hnc⟩
    exact ⟨fun c hc => (hsub hc).2, hnc, hcard⟩
  · rintro ⟨hch, hnc, hcard⟩
    refine ⟨⟨fun c hc => ?_, hcard⟩, hnc⟩
    have h := hch c hc
    exact ⟨⟨by omega, h.2.1⟩, h⟩

theorem isChord_four_iff (c : ℕ × ℕ) : IsChord 4 c ↔ c = (0, 2) ∨ c = (1, 3) := by
  rcases c with ⟨a, b⟩
  simp only [IsChord, Prod.mk.injEq]
  omega

theorem isEar_four_iff (c : ℕ × ℕ) : IsEar 4 c ↔ c = (0, 2) ∨ c = (1, 3) := by
  rcases c with ⟨a, b⟩
  simp only [IsEar, IsChord, Prod.mk.injEq]
  omega

theorem chordsFinset_four_eq : chordsFinset 4 = {(0, 2), (1, 3)} := by
  ext c
  rw [mem_chordsFinset_iff, isChord_four_iff]
  simp

theorem chordsFinset_four_card : (chordsFinset 4).card = 2 := by
  rw [chordsFinset_four_eq]
  decide +kernel

/-- At `n = 4`, the ear set is `{(0, 2), (1, 3)}` (cardinality `2`, not `4`, because opposite
diagonals cut off two opposite apices simultaneously). -/
theorem earsFinset_four_eq : earsFinset 4 = {(0, 2), (1, 3)} := by
  ext c
  rw [mem_earsFinset_iff, isEar_four_iff]
  simp

theorem earsFinset_four_card : (earsFinset 4).card = 2 := by
  rw [earsFinset_four_eq]
  decide +kernel

theorem isTriangulation_four_iff (T : Finset (ℕ × ℕ)) :
    IsTriangulation 4 T ↔ T = {(0, 2)} ∨ T = {(1, 3)} := by
  constructor
  · rintro ⟨hch, _, hcard⟩
    have h1 : T.card = 1 := hcard
    rcases Finset.card_eq_one.mp h1 with ⟨c, rfl⟩
    rcases (isChord_four_iff c).mp (hch c (Finset.mem_singleton_self c)) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_, rfl⟩
      · intro c hc
        rw [Finset.mem_singleton] at hc
        subst hc
        decide
      · intro c hc d hd
        rw [Finset.mem_singleton] at hc hd
        subst hc; subst hd
        decide
    · refine ⟨?_, ?_, rfl⟩
      · intro c hc
        rw [Finset.mem_singleton] at hc
        subst hc
        decide
      · intro c hc d hd
        rw [Finset.mem_singleton] at hc hd
        subst hc; subst hd
        decide

theorem ambientTriangulations_four_eq : ambientTriangulations 4 = {{(0, 2)}, {(1, 3)}} := by
  ext T
  rw [mem_ambientTriangulations_iff, isTriangulation_four_iff]
  simp

theorem ambientTriangulations_four_card : (ambientTriangulations 4).card = 2 := by
  rw [ambientTriangulations_four_eq]
  decide +kernel

/-! ## 3. Hilton-Milner Non-Vacuity, Equivalence, and Small-`n` Locks -/

/-- Empty family is explicitly rejected by `IsNonTrivialIntersecting` at every `n : ℕ`. -/
theorem not_isNonTrivialIntersecting_empty (n : ℕ) : ¬ IsNonTrivialIntersecting n ∅ := by
  intro h
  exact Finset.not_nonempty_empty h.2.1

/-- Logical equivalence between `IsNonTrivialIntersecting` and the locally restated formulation
omitting explicit `ℱ.Nonempty` (as in `open-math-agents` `reductions/mo-114646.R3.lean`, not
imported here; `ℕ × ℕ` is inhabited by `(0, 0)`, so `∀ T ∈ ∅, (0, 0) ∈ T` holds vacuously). -/
theorem isNonTrivialIntersecting_iff_oma {n : ℕ} {ℱ : Finset (Finset (ℕ × ℕ))} :
    IsNonTrivialIntersecting n ℱ ↔
      (IsIntersectingFamily n ℱ ∧ ¬ ∃ c, ∀ T ∈ ℱ, c ∈ T) := by
  unfold IsNonTrivialIntersecting
  constructor
  · rintro ⟨hint, _, hno⟩
    exact ⟨hint, hno⟩
  · rintro ⟨hint, hno⟩
    refine ⟨hint, ?_, hno⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact hno ⟨(0, 0), fun _ hmem => absurd hmem (Finset.notMem_empty _)⟩

/-- At `n = 4`, no non-trivial intersecting family exists. -/
theorem not_exists_nonTrivialIntersecting_four : ¬ ∃ ℱ, IsNonTrivialIntersecting 4 ℱ := by
  rintro ⟨ℱ, ⟨hT, hint⟩, ⟨T₀, hT₀⟩, hno⟩
  rcases (isTriangulation_four_iff T₀).mp (hT T₀ hT₀) with rfl | rfl
  · apply hno
    refine ⟨(0, 2), fun T hTm => ?_⟩
    rcases (isTriangulation_four_iff T).mp (hT T hTm) with rfl | rfl
    · exact Finset.mem_singleton_self _
    · rcases hint {(1, 3)} hTm {(0, 2)} hT₀ with ⟨x, hx⟩
      simp at hx
  · apply hno
    refine ⟨(1, 3), fun T hTm => ?_⟩
    rcases (isTriangulation_four_iff T).mp (hT T hTm) with rfl | rfl
    · rcases hint {(0, 2)} hTm {(1, 3)} hT₀ with ⟨x, hx⟩
      simp at hx
    · exact Finset.mem_singleton_self _

private theorem isChord_five_iff (c : ℕ × ℕ) :
    IsChord 5 c ↔ c = (0, 2) ∨ c = (0, 3) ∨ c = (1, 3) ∨ c = (1, 4) ∨ c = (2, 4) := by
  rcases c with ⟨a, b⟩
  simp only [IsChord, Prod.mk.injEq]
  omega

private theorem isTriangulation_five_cases {T : Finset (ℕ × ℕ)} (hT : IsTriangulation 5 T) :
    T = {(0, 2), (0, 3)} ∨ T = {(0, 2), (2, 4)} ∨ T = {(0, 3), (1, 3)} ∨
      T = {(1, 3), (1, 4)} ∨ T = {(1, 4), (2, 4)} := by
  rcases hT with ⟨hch, hnc, hcard⟩
  have h2 : T.card = 2 := hcard
  rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, rfl⟩
  have hx : IsChord 5 x := hch x (by simp)
  have hy : IsChord 5 y := hch y (by simp)
  have hxy_nc : ¬ Crosses x y := hnc x (by simp) y (by simp)
  rw [isChord_five_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hxy
  all_goals try exact absurd (by decide) hxy_nc
  all_goals try rw [Finset.pair_comm (0, 3) (0, 2)]
  all_goals try rw [Finset.pair_comm (2, 4) (0, 2)]
  all_goals try rw [Finset.pair_comm (1, 3) (0, 3)]
  all_goals try rw [Finset.pair_comm (1, 4) (1, 3)]
  all_goals try rw [Finset.pair_comm (2, 4) (1, 4)]
  all_goals simp

private theorem two_chords_non_star_absurd {ℱ : Finset (Finset (ℕ × ℕ))} {a b : ℕ × ℕ}
    (hcov : ∀ T ∈ ℱ, a ∈ T ∨ b ∈ T)
    (hno : ¬ ∃ c, ∀ T ∈ ℱ, c ∈ T) :
    ∃ T₁ ∈ ℱ, ∃ T₂ ∈ ℱ, a ∉ T₁ ∧ b ∈ T₁ ∧ b ∉ T₂ ∧ a ∈ T₂ := by
  have hna : ¬ ∀ T ∈ ℱ, a ∈ T := fun ha => hno ⟨a, ha⟩
  have hnb : ¬ ∀ T ∈ ℱ, b ∈ T := fun hb => hno ⟨b, hb⟩
  push Not at hna hnb
  rcases hna with ⟨T₁, hT₁, ha₁⟩
  rcases hnb with ⟨T₂, hT₂, hb₂⟩
  exact ⟨T₁, hT₁, T₂, hT₂, ha₁, (hcov T₁ hT₁).resolve_left ha₁, hb₂, (hcov T₂ hT₂).resolve_right hb₂⟩

private theorem pair_mem_or_of_inter_nonempty {T : Finset (ℕ × ℕ)} {a b : ℕ × ℕ}
    (h : (T ∩ {a, b}).Nonempty) : a ∈ T ∨ b ∈ T := by
  rcases h with ⟨c, hc⟩
  rcases Finset.mem_inter.mp hc with ⟨hcT, hcab⟩
  rcases Finset.mem_insert.mp hcab with rfl | hcb
  · exact Or.inl hcT
  · rw [Finset.mem_singleton] at hcb
    exact Or.inr (hcb ▸ hcT)

/-- At `n = 5`, the intersection graph of the `5` triangulations is the triangle-free `5`-cycle
`C₅`, so every intersecting family is a star and no non-trivial intersecting family exists. -/
theorem not_exists_nonTrivialIntersecting_five : ¬ ∃ ℱ, IsNonTrivialIntersecting 5 ℱ := by
  rintro ⟨ℱ, ⟨hT, hint⟩, ⟨T₀, hT₀⟩, hno⟩
  rcases isTriangulation_five_cases (hT T₀ hT₀) with rfl | rfl | rfl | rfl | rfl
  · rcases two_chords_non_star_absurd
      (fun T hTm => pair_mem_or_of_inter_nonempty (hint T hTm _ hT₀)) hno with
      ⟨T₁, hT₁, T₂, hT₂, ha₁, hb₁, hb₂, ha₂⟩
    have h1 : T₁ = {(0, 3), (1, 3)} := by
      rcases isTriangulation_five_cases (hT T₁ hT₁) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd ha₁ (by decide)) <;> exact absurd hb₁ (by decide)
    have h2 : T₂ = {(0, 2), (2, 4)} := by
      rcases isTriangulation_five_cases (hT T₂ hT₂) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd hb₂ (by decide)) <;> exact absurd ha₂ (by decide)
    rcases hint T₁ hT₁ T₂ hT₂ with ⟨z, hz⟩
    rw [h1, h2] at hz; exact absurd hz (by decide +revert)
  · rcases two_chords_non_star_absurd
      (fun T hTm => pair_mem_or_of_inter_nonempty (hint T hTm _ hT₀)) hno with
      ⟨T₁, hT₁, T₂, hT₂, ha₁, hb₁, hb₂, ha₂⟩
    have h1 : T₁ = {(1, 4), (2, 4)} := by
      rcases isTriangulation_five_cases (hT T₁ hT₁) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd ha₁ (by decide)) <;> exact absurd hb₁ (by decide)
    have h2 : T₂ = {(0, 2), (0, 3)} := by
      rcases isTriangulation_five_cases (hT T₂ hT₂) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd hb₂ (by decide)) <;> exact absurd ha₂ (by decide)
    rcases hint T₁ hT₁ T₂ hT₂ with ⟨z, hz⟩
    rw [h1, h2] at hz; exact absurd hz (by decide +revert)
  · rcases two_chords_non_star_absurd
      (fun T hTm => pair_mem_or_of_inter_nonempty (hint T hTm _ hT₀)) hno with
      ⟨T₁, hT₁, T₂, hT₂, ha₁, hb₁, hb₂, ha₂⟩
    have h1 : T₁ = {(1, 3), (1, 4)} := by
      rcases isTriangulation_five_cases (hT T₁ hT₁) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd ha₁ (by decide)) <;> exact absurd hb₁ (by decide)
    have h2 : T₂ = {(0, 2), (0, 3)} := by
      rcases isTriangulation_five_cases (hT T₂ hT₂) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd hb₂ (by decide)) <;> exact absurd ha₂ (by decide)
    rcases hint T₁ hT₁ T₂ hT₂ with ⟨z, hz⟩
    rw [h1, h2] at hz; exact absurd hz (by decide +revert)
  · rcases two_chords_non_star_absurd
      (fun T hTm => pair_mem_or_of_inter_nonempty (hint T hTm _ hT₀)) hno with
      ⟨T₁, hT₁, T₂, hT₂, ha₁, hb₁, hb₂, ha₂⟩
    have h1 : T₁ = {(1, 4), (2, 4)} := by
      rcases isTriangulation_five_cases (hT T₁ hT₁) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd ha₁ (by decide)) <;> exact absurd hb₁ (by decide)
    have h2 : T₂ = {(0, 3), (1, 3)} := by
      rcases isTriangulation_five_cases (hT T₂ hT₂) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd hb₂ (by decide)) <;> exact absurd ha₂ (by decide)
    rcases hint T₁ hT₁ T₂ hT₂ with ⟨z, hz⟩
    rw [h1, h2] at hz; exact absurd hz (by decide +revert)
  · rcases two_chords_non_star_absurd
      (fun T hTm => pair_mem_or_of_inter_nonempty (hint T hTm _ hT₀)) hno with
      ⟨T₁, hT₁, T₂, hT₂, ha₁, hb₁, hb₂, ha₂⟩
    have h1 : T₁ = {(0, 2), (2, 4)} := by
      rcases isTriangulation_five_cases (hT T₁ hT₁) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd ha₁ (by decide)) <;> exact absurd hb₁ (by decide)
    have h2 : T₂ = {(1, 3), (1, 4)} := by
      rcases isTriangulation_five_cases (hT T₂ hT₂) with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> (try exact absurd hb₂ (by decide)) <;> exact absurd ha₂ (by decide)
    rcases hint T₁ hT₁ T₂ hT₂ with ⟨z, hz⟩
    rw [h1, h2] at hz; exact absurd hz (by decide +revert)

/-- Explicit `4`-triangulation non-trivial intersecting family at `n = 6`. -/
def hmSixT1 : Finset (ℕ × ℕ) := {(1, 5), (2, 5), (3, 5)}
def hmSixT2 : Finset (ℕ × ℕ) := {(0, 2), (2, 5), (3, 5)}
def hmSixT3 : Finset (ℕ × ℕ) := {(0, 2), (2, 4), (2, 5)}
def hmSixT4 : Finset (ℕ × ℕ) := {(0, 2), (0, 3), (3, 5)}

/-- Explicit size-`4` witness family for `IsNonTrivialIntersecting 6`. -/
def hmSixWitness : Finset (Finset (ℕ × ℕ)) :=
  {hmSixT1, hmSixT2, hmSixT3, hmSixT4}

/-- Baseline witness at `n = 6`: there exists a non-trivial intersecting family of `6`-gon
triangulations of cardinality `4`. -/
theorem exists_nonTrivialIntersecting_six_card_four :
    ∃ ℱ, IsNonTrivialIntersecting 6 ℱ ∧ ℱ.card = 4 := by
  refine ⟨hmSixWitness, ⟨⟨?_, ?_⟩, ⟨hmSixT1, by simp [hmSixWitness]⟩, ?_⟩, ?_⟩
  · intro T hT
    simp only [hmSixWitness, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, by decide⟩
      · intro c hc; simp only [hmSixT1, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> decide
      · intro c hc d hd; simp only [hmSixT1, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> decide
    · refine ⟨?_, ?_, by decide⟩
      · intro c hc; simp only [hmSixT2, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> decide
      · intro c hc d hd; simp only [hmSixT2, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> decide
    · refine ⟨?_, ?_, by decide⟩
      · intro c hc; simp only [hmSixT3, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> decide
      · intro c hc d hd; simp only [hmSixT3, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> decide
    · refine ⟨?_, ?_, by decide⟩
      · intro c hc; simp only [hmSixT4, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> decide
      · intro c hc d hd; simp only [hmSixT4, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> decide
  · intro T hT S hS
    simp only [hmSixWitness, Finset.mem_insert, Finset.mem_singleton] at hT hS
    rcases hT with rfl | rfl | rfl | rfl <;> rcases hS with rfl | rfl | rfl | rfl
    · exact ⟨(1, 5), by decide⟩
    · exact ⟨(2, 5), by decide⟩
    · exact ⟨(2, 5), by decide⟩
    · exact ⟨(3, 5), by decide⟩
    · exact ⟨(2, 5), by decide⟩
    · exact ⟨(0, 2), by decide⟩
    · exact ⟨(0, 2), by decide⟩
    · exact ⟨(0, 2), by decide⟩
    · exact ⟨(2, 5), by decide⟩
    · exact ⟨(0, 2), by decide⟩
    · exact ⟨(0, 2), by decide⟩
    · exact ⟨(0, 2), by decide⟩
    · exact ⟨(3, 5), by decide⟩
    · exact ⟨(0, 2), by decide⟩
    · exact ⟨(0, 2), by decide⟩
    · exact ⟨(0, 2), by decide⟩
  · rintro ⟨c, hc⟩
    have hc1 : c ∈ hmSixT1 := hc hmSixT1 (by simp [hmSixWitness])
    have hc2 : c ∈ hmSixT2 := hc hmSixT2 (by simp [hmSixWitness])
    have hc3 : c ∈ hmSixT3 := hc hmSixT3 (by simp [hmSixWitness])
    have hc4 : c ∈ hmSixT4 := hc hmSixT4 (by simp [hmSixWitness])
    simp only [hmSixT1, Finset.mem_insert, Finset.mem_singleton] at hc1
    rcases hc1 with rfl | rfl | rfl
    · exact absurd hc2 (by decide)
    · exact absurd hc4 (by decide)
    · exact absurd hc3 (by decide)
  · have h12 : hmSixT1 ≠ hmSixT2 := by
      intro h; have : (1, 5) ∈ hmSixT2 := h ▸ (by decide : (1, 5) ∈ hmSixT1); exact absurd this (by decide)
    have h13 : hmSixT1 ≠ hmSixT3 := by
      intro h; have : (1, 5) ∈ hmSixT3 := h ▸ (by decide : (1, 5) ∈ hmSixT1); exact absurd this (by decide)
    have h14 : hmSixT1 ≠ hmSixT4 := by
      intro h; have : (1, 5) ∈ hmSixT4 := h ▸ (by decide : (1, 5) ∈ hmSixT1); exact absurd this (by decide)
    have h23 : hmSixT2 ≠ hmSixT3 := by
      intro h; have : (3, 5) ∈ hmSixT3 := h ▸ (by decide : (3, 5) ∈ hmSixT2); exact absurd this (by decide)
    have h24 : hmSixT2 ≠ hmSixT4 := by
      intro h; have : (2, 5) ∈ hmSixT4 := h ▸ (by decide : (2, 5) ∈ hmSixT2); exact absurd this (by decide)
    have h34 : hmSixT3 ≠ hmSixT4 := by
      intro h; have : (2, 4) ∈ hmSixT4 := h ▸ (by decide : (2, 4) ∈ hmSixT3); exact absurd this (by decide)
    simp [hmSixWitness, h12, h13, h14, h23, h24, h34]

/-! ## 4. Fractional-Clique Non-Degeneracy and Rational Gap Companions -/

/-- Every singleton triangulation `{T}` is a valid disjoint triangulation set, locking that
`T ≠ S` was not omitted from `IsDisjointTriangulationSet`. -/
theorem singleton_isDisjointTriangulationSet {n : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation n T) : IsDisjointTriangulationSet n {T} := by
  refine ⟨?_, ?_⟩
  · intro S hS
    rw [Finset.mem_singleton] at hS
    exact hS ▸ hT
  · intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_singleton] at hS₁ hS₂
    exact absurd (hS₁.trans hS₂.symm) hne

/-- At `n = 4`, the fractional clique number equals `1 = catalan (4 - 3)`. -/
theorem hasFractionalCliqueNumber_four : HasFractionalCliqueNumber 4 1 := by
  have hamb : ambientTriangulations 4 = {{(0, 2)}, {(1, 3)}} := ambientTriangulations_four_eq
  have hne : ({(0, 2)} : Finset (ℕ × ℕ)) ≠ {(1, 3)} := by
    intro h
    have : (0, 2) ∈ ({(1, 3)} : Finset (ℕ × ℕ)) := h ▸ Finset.mem_singleton_self (0, 2)
    exact absurd this (by decide)
  have hdisj_all : IsDisjointTriangulationSet 4 (ambientTriangulations 4) := by
    refine ⟨fun T hT => (mem_ambientTriangulations_iff 4 T).mp hT, ?_⟩
    intro T hT S hS hTS
    rw [hamb] at hT hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT hS
    rcases hT with rfl | rfl <;> rcases hS with rfl | rfl
    · exact absurd rfl hTS
    · rw [Finset.disjoint_singleton]; decide
    · rw [Finset.disjoint_singleton]; decide
    · exact absurd rfl hTS
  refine ⟨⟨fun _ => (1 / 2 : ℚ), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro _ _
    show (0 : ℚ) ≤ 1 / 2
    decide +kernel
  · intro I hI
    have hsub : I ⊆ ambientTriangulations 4 :=
      fun T hT => (mem_ambientTriangulations_iff 4 T).mpr (hI.1 T hT)
    have hle_card : I.card ≤ 2 := by
      calc I.card ≤ (ambientTriangulations 4).card := Finset.card_le_card hsub
        _ = 2 := ambientTriangulations_four_card
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
    rcases hcases with hc | hc | hc <;> rw [hc] <;> decide +kernel
  · rw [hamb, Finset.sum_pair hne]
    decide +kernel
  · intro w hw
    exact hw.2 (ambientTriangulations 4) hdisj_all

/-- Rational LP gap at `n = 5`: `C₂ = 2 < 5 / 2`. -/
theorem catalan_lt_fractional_clique_five : (catalan (5 - 3) : ℚ) < 5 / 2 := by
  have hc : catalan (5 - 3) = 2 := by
    simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  rw [hc]
  decide +kernel

/-- Rational LP gap at `n = 6`: `C₃ = 5 < 6`. -/
theorem catalan_lt_fractional_clique_six : (catalan (6 - 3) : ℚ) < 6 := by
  have hc : catalan (6 - 3) = 5 := by
    simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  rw [hc]
  decide +kernel

/-- Rational LP gap at `n = 7`: `C₄ = 14 < 63 / 4`. -/
theorem catalan_lt_fractional_clique_seven : (catalan (7 - 3) : ℚ) < 63 / 4 := by
  have hc : catalan (7 - 3) = 14 := by
    simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  rw [hc]
  decide +kernel

/-- Rational LP gap at `n = 8`: `C₅ = 42 < 133 / 3`. -/
theorem catalan_lt_fractional_clique_eight : (catalan (8 - 3) : ℚ) < 133 / 3 := by
  have hc : catalan (8 - 3) = 42 := by
    simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  rw [hc]
  decide +kernel

end KalaiMeagher.Audit
