/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Lucas Daniel Flowers.

Modifications (Apache-2.0 Section 4(b)): Adapted by Lucas Daniel Flowers (December 2026) from
`FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean` (`google-deepmind/formal-conjectures`
PR #9817, commit `e8f2b2efc628568c1650183822a58f0c59f83124`): moved `IsChord`, `Crosses`, and
`IsTriangulation` into namespace `KalaiMeagher`, and added `IsEar`, `IsEarStar`,
`IsIntersectingFamily`, `IsNonTrivialIntersecting`, `IsDisjointTriangulationSet`,
`ambientTriangulations`, `IsFractionalClique`, `HasFractionalCliqueNumber`, constructive
`Decidable` instances, and basic structural lemmas.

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
# Convex Polygon Chords, Triangulations, and Ear-Stars

Core combinatorial definitions for intersecting families of triangulations of a convex `n`-gon
with vertices `0, …, n - 1`, matching `Challenge.lean` (with `IsChord`, `Crosses`, and
`IsTriangulation` adapted from `FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean`
at commit `e8f2b2efc628568c1650183822a58f0c59f83124`).

Constructive `Decidable` instances for `IsChord`, `Crosses`, `IsTriangulation`, and `IsEar` are
provided here; `Decidable (IsEarStar n e ℱ)` is provided in `KalaiMeagher.Enumeration` via the
proved finite enumeration of `n`-gon triangulations.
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

instance instDecidableIsChord (n : ℕ) (c : ℕ × ℕ) : Decidable (IsChord n c) :=
  inferInstanceAs (Decidable (c.1 + 2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n - 1)))

instance instDecidableCrosses (c d : ℕ × ℕ) : Decidable (Crosses c d) :=
  inferInstanceAs
    (Decidable ((c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)))

instance instDecidableIsTriangulation (n : ℕ) (T : Finset (ℕ × ℕ)) :
    Decidable (IsTriangulation n T) :=
  inferInstanceAs
    (Decidable ((∀ c ∈ T, IsChord n c) ∧ (∀ c ∈ T, ∀ d ∈ T, ¬ Crosses c d) ∧ T.card = n - 3))

instance instDecidableIsEar (n : ℕ) (c : ℕ × ℕ) : Decidable (IsEar n c) :=
  inferInstanceAs
    (Decidable (IsChord n c ∧ (c.2 = c.1 + 2 ∨ (c.1 = 0 ∧ c.2 = n - 2) ∨ (c.1 = 1 ∧ c.2 = n - 1))))

theorem IsChord.fst_lt_snd {n : ℕ} {c : ℕ × ℕ} (h : IsChord n c) : c.1 < c.2 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h.1

theorem IsChord.snd_lt {n : ℕ} {c : ℕ × ℕ} (h : IsChord n c) : c.2 < n :=
  h.2.1

theorem IsChord.fst_lt {n : ℕ} {c : ℕ × ℕ} (h : IsChord n c) : c.1 < n :=
  Nat.lt_trans h.fst_lt_snd h.snd_lt

theorem Crosses.symm {c d : ℕ × ℕ} (h : Crosses c d) : Crosses d c :=
  h.elim Or.inr Or.inl

theorem crosses_comm (c d : ℕ × ℕ) : Crosses c d ↔ Crosses d c :=
  ⟨Crosses.symm, Crosses.symm⟩

theorem Crosses.irrefl (c : ℕ × ℕ) : ¬ Crosses c c := by
  rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact Nat.lt_irrefl _ h

theorem IsEar.isChord {n : ℕ} {e : ℕ × ℕ} (h : IsEar n e) : IsChord n e :=
  h.1

theorem IsEarStar.isEar {n : ℕ} {e : ℕ × ℕ} {ℱ : Finset (Finset (ℕ × ℕ))}
    (h : IsEarStar n e ℱ) : IsEar n e :=
  h.1

theorem IsEarStar.isTriangulation {n : ℕ} {e : ℕ × ℕ} {ℱ : Finset (Finset (ℕ × ℕ))}
    (h : IsEarStar n e ℱ) {T : Finset (ℕ × ℕ)} (hT : T ∈ ℱ) : IsTriangulation n T :=
  ((h.2 T).mp hT).1

theorem IsEarStar.mem_chord {n : ℕ} {e : ℕ × ℕ} {ℱ : Finset (Finset (ℕ × ℕ))}
    (h : IsEarStar n e ℱ) {T : Finset (ℕ × ℕ)} (hT : T ∈ ℱ) : e ∈ T :=
  ((h.2 T).mp hT).2

theorem IsEarStar.inter_nonempty {n : ℕ} {e : ℕ × ℕ} {ℱ : Finset (Finset (ℕ × ℕ))}
    (h : IsEarStar n e ℱ) {T S : Finset (ℕ × ℕ)} (hT : T ∈ ℱ) (hS : S ∈ ℱ) :
    (T ∩ S).Nonempty :=
  ⟨e, Finset.mem_inter.mpr ⟨h.mem_chord hT, h.mem_chord hS⟩⟩

theorem IsEarStar.isIntersectingFamily {n : ℕ} {e : ℕ × ℕ} {ℱ : Finset (Finset (ℕ × ℕ))}
    (h : IsEarStar n e ℱ) : IsIntersectingFamily n ℱ :=
  ⟨fun _ hT => h.isTriangulation hT, fun _ hT _ hS => h.inter_nonempty hT hS⟩

theorem catalan_four : catalan 4 = 14 := by
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

theorem catalan_five : catalan 5 = 42 := by
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

theorem catalan_six : catalan 6 = 132 := by
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

theorem catalan_seven : catalan 7 = 429 := by
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

theorem catalan_eight : catalan 8 = 1430 := by
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

end KalaiMeagher
