/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Lucas Daniel Flowers.

Modifications (Apache-2.0 Section 4(b)): Adapted by Lucas Daniel Flowers (December 2026) from
`FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean` (`google-deepmind/formal-conjectures`
PR #9817, commit `e8f2b2efc628568c1650183822a58f0c59f83124`): moved into namespace `KalaiMeagher`,
added `IsEar`, `IsEarStar`, `IsIntersectingFamily`, `IsNonTrivialIntersecting`,
`IsDisjointTriangulationSet`, `ambientTriangulations`, `IsFractionalClique`, and
`HasFractionalCliqueNumber`, specialized the Kalai-Meagher bound to `4 ≤ n ≤ 10` with renamed
theorem and family binders, and added five companion theorem targets.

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-!
# Challenge: Intersecting Families of Convex Polygon Triangulations (MathOverflow 114646)

*Primary sources of problem statement and prior bounds:*
* Gil Kalai (crediting Karen Meagher with raising the problem independently around the same time),
  [MathOverflow question 114646](https://mathoverflow.net/questions/114646/intersecting-family-of-triangulations)
  (posed November 27, 2012, `2012-11-27T10:25:29Z`): asks whether every family of triangulations
  of a convex `n`-gon in which every two triangulations share at least one interior diagonal has
  cardinality at most the Catalan number `C_{n-3}`.
* Jorge Olarte, Francisco Santos, Jonathan Spreer, and Christian Stump,
  *The EKR property for flag pure simplicial complexes without boundary*,
  *J. Combin. Theory Ser. A* **172** (2020), **105205**
  (`DOI: 10.1016/j.jcta.2019.105205`; `arXiv:1710.02518v2`): proves the bound `|ℱ| ≤ C_{n-3}`
  mathematically for `n ≤ 7` (Corollary 1.9) and reports an uncertified computer check for
  `n ≤ 9` (pp. 2 and 5).
* Upstream formal statement relationship: the bodies of `IsChord`, `Crosses`, and
  `IsTriangulation` match `google-deepmind/formal-conjectures` open PR `#9817`
  (`FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean` at commit
  `e8f2b2efc628568c1650183822a58f0c59f83124`, unmerged to `main` as of December 13, 2026),
  while `kalai_triangulations_le_ten` renames the namespace, theorem, and family binder and
  restricts `n` via `h10 : n ≤ 10`.

This module states six theorem targets for `4 ≤ n ≤ 10` and companion extremal invariants:
1. `ambientTriangulations_spec_and_card` — membership equivalence with `IsTriangulation n`,
   Catalan count `C_{n-2}`, and ear-star attainment of `C_{n-3}` for `4 ≤ n ≤ 10`.
2. `kalai_triangulations_le_ten` — Catalan bound `ℱ.card ≤ catalan (n - 3)` for `4 ≤ n ≤ 10`.
3. `kalai_triangulations_eq_catalan_iff` — ear-star equality characterization
   `ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ` for `4 ≤ n ≤ 10`.
4. `hilton_milner_seven` — maximum cardinality `11` (upper bound and attaining family) for
   intersecting families of `7`-gon triangulations with empty common intersection.
5. `hilton_milner_eight` — maximum cardinality `32` (upper bound and attaining family) for
   intersecting families of `8`-gon triangulations with empty common intersection.
6. `fractional_clique_five_to_eight` — fractional clique numbers `5 / 2`, `6`, `63 / 4`, and
   `133 / 3` on the diagonal-intersection graphs of `n`-gon triangulations for `5 ≤ n ≤ 8`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KalaiMeagher

/-- A chord of the `n`-gon with vertices `0, …, n - 1` is a pair `(a, b)` with `a + 2 ≤ b < n`
that is not the pair `(0, n - 1)` of adjacent vertices. -/
def IsChord (n : ℕ) (c : ℕ × ℕ) : Prop :=
  c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)

/-- Two chords `(a, b)` and `(c, d)` with `a < b` and `c < d` cross if their endpoints
interleave. -/
def Crosses (c d : ℕ × ℕ) : Prop :=
  (c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)

/-- A triangulation of the `n`-gon is a set of `n - 3` pairwise non-crossing chords. -/
def IsTriangulation (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ T, IsChord n c) ∧ (∀ c ∈ T, ∀ d ∈ T, ¬ Crosses c d) ∧ T.card = n - 3

/-- An ear of the `n`-gon is a chord between two vertices at cyclic distance `2`. -/
def IsEar (n : ℕ) (c : ℕ × ℕ) : Prop :=
  IsChord n c ∧ (c.2 = c.1 + 2 ∨ (c.1 = 0 ∧ c.2 = n - 2) ∨ (c.1 = 1 ∧ c.2 = n - 1))

/-- The ear-star of `e` is the family of all triangulations of the `n`-gon containing `e`. -/
def IsEarStar (n : ℕ) (e : ℕ × ℕ) (ℱ : Finset (Finset (ℕ × ℕ))) : Prop :=
  IsEar n e ∧ ∀ T, T ∈ ℱ ↔ (IsTriangulation n T ∧ e ∈ T)

/-- A family of triangulations of the `n`-gon is intersecting if every two members share at
least one chord. -/
def IsIntersectingFamily (n : ℕ) (ℱ : Finset (Finset (ℕ × ℕ))) : Prop :=
  (∀ T ∈ ℱ, IsTriangulation n T) ∧ ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty

/-- A non-empty intersecting family of `n`-gon triangulations is non-trivial (non-star) if no
single chord belongs to every member of the family. -/
def IsNonTrivialIntersecting (n : ℕ) (ℱ : Finset (Finset (ℕ × ℕ))) : Prop :=
  IsIntersectingFamily n ℱ ∧ ℱ.Nonempty ∧ ¬ ∃ c, ∀ T ∈ ℱ, c ∈ T

/-- A finite set of `n`-gon triangulations is pairwise chord-disjoint if distinct members share
no chord (an independent set in the diagonal-intersection graph). -/
def IsDisjointTriangulationSet (n : ℕ) (I : Finset (Finset (ℕ × ℕ))) : Prop :=
  (∀ T ∈ I, IsTriangulation n T) ∧ ∀ T ∈ I, ∀ S ∈ I, T ≠ S → Disjoint T S

/-- Ambient finite set of all `(n - 3)`-element pairwise non-crossing chord subsets of `{0, …, n - 1}²`. -/
def ambientTriangulations (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (((Finset.range n ×ˢ Finset.range n).filter (fun c =>
      decide (c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)))).powersetCard (n - 3)).filter
    (fun T => decide (∀ c ∈ T, ∀ d ∈ T,
      ¬ ((c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2))))

/-- A rational weight assignment `w` on `n`-gon triangulations is a fractional clique if `w` is
nonnegative on `ambientTriangulations n` and sums to at most `1` on every pairwise chord-disjoint
set of triangulations. -/
def IsFractionalClique (n : ℕ) (w : Finset (ℕ × ℕ) → ℚ) : Prop :=
  (∀ T ∈ ambientTriangulations n, 0 ≤ w T) ∧
    ∀ I, IsDisjointTriangulationSet n I → (∑ T ∈ I, w T) ≤ 1

/-- `q` is the fractional clique number of the `n`-gon triangulation intersection graph if `q` is
attained by a fractional clique and upper-bounds the total weight of every fractional clique. -/
def HasFractionalCliqueNumber (n : ℕ) (q : ℚ) : Prop :=
  (∃ w, IsFractionalClique n w ∧ (∑ T ∈ ambientTriangulations n, w T) = q) ∧
    ∀ w, IsFractionalClique n w → (∑ T ∈ ambientTriangulations n, w T) ≤ q

/-- Specification equivalence, Catalan triangulation count `C_{n-2}`, and ear-star attainment
of `C_{n-3}` for all `4 ≤ n ≤ 10`. -/
theorem ambientTriangulations_spec_and_card (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10) :
    (∀ T, T ∈ ambientTriangulations n ↔ IsTriangulation n T) ∧
      (ambientTriangulations n).card = catalan (n - 2) ∧
      ∃ e, ∃ ℱ, IsEarStar n e ℱ ∧ IsIntersectingFamily n ℱ ∧ ℱ.card = catalan (n - 3) := sorry

/-- Kalai–Meagher intersecting-triangulations bound for `4 ≤ n ≤ 10`: every pairwise
chord-intersecting family of triangulations of the convex `n`-gon has cardinality at most
`catalan (n - 3)`. -/
theorem kalai_triangulations_le_ten (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    (ℱ : Finset (Finset (ℕ × ℕ)))
    (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card ≤ catalan (n - 3) := sorry

/-- Equality characterization for `4 ≤ n ≤ 10`: a pairwise chord-intersecting family of
triangulations of the convex `n`-gon has cardinality `catalan (n - 3)` if and only if it is
the full ear-star of an ear chord. -/
theorem kalai_triangulations_eq_catalan_iff (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    (ℱ : Finset (Finset (ℕ × ℕ)))
    (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ := sorry

/-- Hilton–Milner bound and attainment for `7`-gon triangulations: every non-trivial
intersecting family has cardinality at most `11`, and cardinality `11` is attained. -/
theorem hilton_milner_seven :
    (∀ ℱ, IsNonTrivialIntersecting 7 ℱ → ℱ.card ≤ 11) ∧
      ∃ ℱ, IsNonTrivialIntersecting 7 ℱ ∧ ℱ.card = 11 := sorry

/-- Hilton–Milner bound and attainment for `8`-gon triangulations: every non-trivial
intersecting family has cardinality at most `32`, and cardinality `32` is attained. -/
theorem hilton_milner_eight :
    (∀ ℱ, IsNonTrivialIntersecting 8 ℱ → ℱ.card ≤ 32) ∧
      ∃ ℱ, IsNonTrivialIntersecting 8 ℱ ∧ ℱ.card = 32 := sorry

/-- Fractional clique numbers of the diagonal-intersection graphs of `n`-gon triangulations
for `5 ≤ n ≤ 8`: `5 / 2`, `6`, `63 / 4`, and `133 / 3`. -/
theorem fractional_clique_five_to_eight :
    HasFractionalCliqueNumber 5 (5 / 2) ∧
      HasFractionalCliqueNumber 6 6 ∧
      HasFractionalCliqueNumber 7 (63 / 4) ∧
      HasFractionalCliqueNumber 8 (133 / 3) := sorry

end KalaiMeagher
