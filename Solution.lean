/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Lucas Daniel Flowers.

Modifications (Apache-2.0 Section 4(b)): Adapted theorem signature for
`kalai_triangulations_le_ten` by Lucas Daniel Flowers (December 2026) from
`FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean` (`google-deepmind/formal-conjectures`
PR #9817, commit `e8f2b2efc628568c1650183822a58f0c59f83124`), specializing `n` to `4 ≤ n ≤ 10`
in namespace `KalaiMeagher` and adding proofs of all six target theorems in `Challenge.lean`.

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
public import KalaiMeagher.Enumeration
public import KalaiMeagher.Companions
public import KalaiMeagher.CertTree
public import KalaiMeagher.FractionalClique
public import KalaiMeagher.Bridge
public import KalaiMeagher.Certificates

/-!
# Solution: Intersecting Families of Convex Polygon Triangulations (MathOverflow 114646)

Top-level proof module exporting the six declarations audited by `comparator.json` against
`Challenge.lean`:
1. `KalaiMeagher.ambientTriangulations_spec_and_card` (re-exported from `KalaiMeagher.Enumeration`)
2. `KalaiMeagher.kalai_triangulations_le_ten`
3. `KalaiMeagher.kalai_triangulations_eq_catalan_iff`
4. `KalaiMeagher.hilton_milner_seven`
5. `KalaiMeagher.hilton_milner_eight`
6. `KalaiMeagher.fractional_clique_five_to_eight`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KalaiMeagher

/-- Kalai–Meagher intersecting-triangulations bound for `4 ≤ n ≤ 10`: every pairwise
chord-intersecting family of triangulations of the convex `n`-gon has cardinality at most
`catalan (n - 3)`. -/
theorem kalai_triangulations_le_ten (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    (ℱ : Finset (Finset (ℕ × ℕ)))
    (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card ≤ catalan (n - 3) :=
  kalai_le_ten_proved n hn h10 ℱ hℱ hint

/-- Equality characterization for `4 ≤ n ≤ 10`: a pairwise chord-intersecting family of
triangulations of the convex `n`-gon has cardinality `catalan (n - 3)` if and only if it is
the full ear-star of an ear chord. -/
theorem kalai_triangulations_eq_catalan_iff (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    (ℱ : Finset (Finset (ℕ × ℕ)))
    (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ :=
  kalai_eq_catalan_iff_proved n hn h10 ℱ hℱ hint

/-- Hilton–Milner bound and attainment for `7`-gon triangulations: every non-trivial
intersecting family has cardinality at most `11`, and cardinality `11` is attained. -/
theorem hilton_milner_seven :
    (∀ ℱ, IsNonTrivialIntersecting 7 ℱ → ℱ.card ≤ 11) ∧
      ∃ ℱ, IsNonTrivialIntersecting 7 ℱ ∧ ℱ.card = 11 :=
  hm_seven_proved

/-- Hilton–Milner bound and attainment for `8`-gon triangulations: every non-trivial
intersecting family has cardinality at most `32`, and cardinality `32` is attained. -/
theorem hilton_milner_eight :
    (∀ ℱ, IsNonTrivialIntersecting 8 ℱ → ℱ.card ≤ 32) ∧
      ∃ ℱ, IsNonTrivialIntersecting 8 ℱ ∧ ℱ.card = 32 :=
  hm_eight_proved

/-- Fractional clique numbers of the diagonal-intersection graphs of `n`-gon triangulations
for `5 ≤ n ≤ 8`: `5 / 2`, `6`, `63 / 4`, and `133 / 3`. -/
theorem fractional_clique_five_to_eight :
    HasFractionalCliqueNumber 5 (5 / 2) ∧
      HasFractionalCliqueNumber 6 6 ∧
      HasFractionalCliqueNumber 7 (63 / 4) ∧
      HasFractionalCliqueNumber 8 (133 / 3) :=
  fractional_clique_proved

end KalaiMeagher
