# Intersecting Families of Convex Polygon Triangulations Through the Decagon, Hilton–Milner Bounds, and Fractional-Clique Obstructions

- **Author:** Lucas Daniel Flowers (Department of Mathematics, Purdue University, West Lafayette, IN, USA; `flower58@purdue.edu`)
- **Date:** December 13, 2026
- **2020 Mathematics Subject Classification:** Primary 05D05; Secondary 05E45, 05A15, 90C05
- **Keywords:** Erdős–Ko–Rado theorem, polygon triangulations, associahedron, Hilton–Milner stability, fractional clique number, Lean 4, formal verification

## Abstract

On MathOverflow in 2012, Gil Kalai and Karen Meagher asked whether every family ℱ of triangulations of a convex n-gon in which every two triangulations share at least one interior chord has cardinality at most the Catalan number Cₙ₋₃. We establish three families of machine-checked extremal results in Lean 4 (`v4.36.0`) with Mathlib: (1) for 4 ≤ n ≤ 10, |ℱ| ≤ Cₙ₋₃, with equality |ℱ| = Cₙ₋₃ if and only if ℱ is the full star of an ear chord, supplying kernel-verified proofs for n = 8, 9 (previously reported as an uncertified computer check by Olarte, Santos, Spreer, and Stump, 2020) and extending both bounds to the decagon n = 10 (|ℱ| ≤ 429 among 1,430 triangulations); (2) the Hilton–Milner non-star intersecting maxima HM(7) = 11 and HM(8) = 32; and (3) the rational fractional clique numbers ω_f(Gₙ) = 5/2, 6, 63/4, 133/3 on the triangulation intersection graphs Gₙ for 5 ≤ n ≤ 8, each strictly exceeding Cₙ₋₃ and obstructing unweighted linear-programming relaxations. The proofs combine dihedral Dₙ orbit-peeling certificate trees with denominator-cleared primal-dual linear programming.

## 1. Introduction

Let Pₙ be a convex n-gon (n ≥ 4) with cyclically ordered vertices 0, 1, …, n − 1, and let 𝒯ₙ denote the set of all triangulations of Pₙ into n − 2 triangles by n − 3 pairwise non-crossing interior chords, so that |𝒯ₙ| = Cₙ₋₂ = C(2n − 4, n − 2)/(n − 1). A family ℱ ⊆ 𝒯ₙ is pairwise chord-intersecting if T ∩ S ≠ ∅ for all T, S ∈ ℱ. Fixing an ear chord e connecting two vertices at cyclic perimeter distance 2 cuts off one boundary triangle and reduces the remaining region to a convex (n − 1)-gon; the resulting ear-star Starₙ(e) := {T ∈ 𝒯ₙ : e ∈ T} is pairwise chord-intersecting of cardinality Cₙ₋₃. More generally, fixing an interior chord separating Pₙ into a (d + 2)-gon and an (n − d)-gon (1 ≤ d ≤ n − 3) yields a star of size C_d · C_{n − 2 − d}, which is strictly smaller than C_{n − 3} whenever 2 ≤ d ≤ n − 4 by Catalan log-convexity (Frost, 2017).

On November 26, 2012, Gil Kalai (attributing independent discussion with Karen Meagher) asked on MathOverflow (`#114646`) whether every pairwise chord-intersecting family ℱ ⊆ 𝒯ₙ satisfies |ℱ| ≤ Cₙ₋₃. Dualizing the associahedron identifies 𝒯ₙ with the facet set of the (n − 3)-dimensional simplicial associahedron on n(n − 3)/2 vertices. In 2020, Olarte, Santos, Spreer, and Stump (*J. Combin. Theory Ser. A* 172 (2020), 105205, Theorem 1.7 and Corollary 1.9) proved |ℱ| ≤ Cₙ₋₃ mathematically for n ≤ 7 and reported an uncertified computational check for n ≤ 9 (pp. 2 and 5), leaving n ≥ 10 and the general conjecture open. In October 2026, Leader and Tan (`arXiv:2610.39116v1`) established compression bounds when triangulations intersect within restricted chord families D (fixed-vertex chords, non-crossing chord sets, or ear sets), noting that their compressions do not extend to arbitrary interior diagonals. In Lean 4, Toru Tanaka (`PALOMAR-2026-12-06-000008`, December 2026) formalized the all-n ear-intersecting case, and `lefttosolve2/open-math-agents` (`reductions/mo-114646.R3.lean`, December 2026) formalized star equality for n = 4, 5 and HM(6) ≤ 4.

Let Gₙ = (𝒯ₙ, Eₙ) denote the diagonal-intersection graph on 𝒯ₙ. We establish four main theorems verified by the Lean 4 kernel (`v4.36.0`) without `sorry` or `native_decide`:

- **Theorem 1.1 (`ambientTriangulations_spec_and_card`):** For every integer n with 4 ≤ n ≤ 10, `ambientTriangulations n` coincides with 𝒯ₙ, satisfies |𝒯ₙ| = Cₙ₋₂ (2, 5, 14, 42, 132, 429, 1,430), and admits an ear chord e whose ear-star Starₙ(e) is pairwise chord-intersecting of cardinality Cₙ₋₃ (1, 2, 5, 14, 42, 132, 429).
- **Theorem 1.2 (`kalai_triangulations_le_ten` and `kalai_triangulations_eq_catalan_iff`):** For 4 ≤ n ≤ 10, every pairwise chord-intersecting family ℱ ⊆ 𝒯ₙ satisfies |ℱ| ≤ Cₙ₋₃, and |ℱ| = Cₙ₋₃ holds if and only if ℱ = Starₙ(e) for some ear chord e of Pₙ. An unbundled offline computation checks n = 11 (|ℱ| ≤ 1,430 = C₈ via a 3,098-node tree, Section 6), while n ≥ 11 remains open for certified or formal proof.
- **Theorem 1.3 (`hilton_milner_seven` and `hilton_milner_eight`):** Among non-empty pairwise chord-intersecting families ℱ ⊆ 𝒯ₙ with ⋂_{T ∈ ℱ} T = ∅, the maximum cardinality HM(n) satisfies HM(7) = 11 (< 14 = C₄) and HM(8) = 32 (< 42 = C₅); the selected Lean theorems verify these upper bounds together with existential non-star attainment, realized in Section 3 by a single-ear near-star at n = 7 and the 2-of-3 majority family on three pairwise non-crossing ear chords at n = 8.
- **Theorem 1.4 (`fractional_clique_five_to_eight`):** On Gₙ for 5 ≤ n ≤ 8, the rational fractional clique numbers equal ω_f(G₅) = 5/2, ω_f(G₆) = 6, ω_f(G₇) = 63/4, and ω_f(G₈) = 133/3, exceeding Cₙ₋₃ = 2, 5, 14, 42 by 1/2, 1, 7/4, 7/3.

## 2. Definitions, conventions, and small-polygon subtleties

Throughout, ℕ = {0, 1, 2, …} with truncating subtraction (a − b = 0 for a ≤ b), and vertices of Pₙ are labelled 0, …, n − 1:

1. `IsChord n c`: for c = (a, b) ∈ ℕ × ℕ, `a + 2 ≤ b ∧ b < n ∧ ¬(a = 0 ∧ b = n − 1)`.
2. `Crosses c d`: `(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)`.
3. `IsTriangulation n T`: `(∀ c ∈ T, IsChord n c) ∧ (∀ c ∈ T, ∀ d ∈ T, ¬Crosses c d) ∧ T.card = n − 3`.
4. `IsEar n c`: `IsChord n c ∧ (c.2 = c.1 + 2 ∨ (c.1 = 0 ∧ c.2 = n − 2) ∨ (c.1 = 1 ∧ c.2 = n − 1))`.
5. `IsEarStar n e ℱ`: `IsEar n e ∧ ∀ T, T ∈ ℱ ↔ (IsTriangulation n T ∧ e ∈ T)`.
6. `IsIntersectingFamily n ℱ`: `(∀ T ∈ ℱ, IsTriangulation n T) ∧ ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty`.
7. `IsNonTrivialIntersecting n ℱ`: `IsIntersectingFamily n ℱ ∧ ℱ.Nonempty ∧ ¬∃ c, ∀ T ∈ ℱ, c ∈ T`.
8. `IsDisjointTriangulationSet n I`: `(∀ T ∈ I, IsTriangulation n T) ∧ ∀ T ∈ I, ∀ S ∈ I, T ≠ S → Disjoint T S`.
9. `IsFractionalClique n w` and `HasFractionalCliqueNumber n q`: w ≥ 0 on `ambientTriangulations n`, ∑_{T ∈ I} w(T) ≤ 1 on every pairwise chord-disjoint set I, with q attained by a fractional clique and upper-bounding ∑_{T ∈ ambientTriangulations n} w(T) across all fractional cliques.

Boundary conventions:
- **ℕ-subtraction guard (n ≤ 3):** `IsChord n c` is uninhabited for n ≤ 3, ruling out truncation artifacts in `IsEar` such as (0, 0) at n = 2. At n = 3, T = ∅ fails (T ∩ T).Nonempty, forcing ℱ = ∅ of size 0 < 1 = C₀.
- **Two-ear subtlety at n = 4:** For n ≥ 5, Pₙ has n ears, whereas at n = 4 cyclic distance 2 collapses to the 2 diagonals (0, 2) and (1, 3), because each diagonal of a square cuts off two opposite ears simultaneously.
- **Vacuity of HM(n) for n = 4, 5:** At n = 4, {(0, 2)} and {(1, 3)} are disjoint, so every non-empty intersecting family is a singleton. At n = 5, G₅ ≅ C₅ has cliques of size at most 2, so every non-empty intersecting family shares at least one chord. Non-star intersecting families begin at n = 6 (HM(6) = 4 < 5 = C₃).
- **Irreflexive disjointness:** Requiring T ≠ S in `IsDisjointTriangulationSet` ensures every singleton {T} is an independent set, enforcing w(T) ≤ 1.

| n | Chords | Ears | |𝒯ₙ| = Cₙ₋₂ | Star Cₙ₋₃ | Dₙ orbits | EKR nodes | HM(n) | HM nodes | ω_f(Gₙ) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 2 | **2** | **1** | 1 | 1 | vacuous | — | 1† |
| 5 | 5 | 5 | **5** | **2** | 1 | 3 | vacuous | — | **5/2** |
| 6 | 9 | 6 | **14** | **5** | 3 | 11 | 4† | 7* | **6** |
| 7 | 14 | 7 | **42** | **14** | 4 | 30 | **11** | 38 | **63/4** |
| 8 | 20 | 8 | **132** | **42** | 12 | 97 | **32** | 1,418 | **133/3** |
| 9 | 27 | 9 | **429** | **132** | 27 | 297 | [107, 131]* | — | — |
| 10 | 35 | 10 | **1,430** | **429** | 82 | 942 | — | — | — |
| 11 | 44 | 11 | 4,862* | 1,430* | 228* | 3,098* | — | — | — |

*Bold entries are verified in Lean 4; `†` marks unselected Lean companions in `KalaiMeagher/Companions.lean` (`ω_f(G₄) = 1` and witness attainment `HM(6) ≥ 4`, with `HM(6) ≤ 4` proved in Lean in `open-math-agents` and checked via the `7`-node tree in `verify/verify_kalai_meagher.py`); `*` marks non-Lean computations (bundled `verify/verify_kalai_meagher.py` checks the `7`-node `HM(6)` tree and the explicit `107`-element `n = 9` witness `𝒲₉`, whereas the `n = 11` `3,098`-node `D₁₁`-peeled check is an unbundled offline computation omitted from `verify/certificates.json.gz` due to the `< 1 MiB` repository file cap).*

## 3. Dihedral orbit peeling, certificate trees, and Hilton–Milner geometry

1. **Lemma 3.1 (Soundness of sequential Dₙ orbit peeling):** Partition V = 𝒯ₙ into Dₙ-orbits O₀, …, O_{R−1} in any order with representatives r_j ∈ O_j, and set A_j = V \ (O₀ ∪ … ∪ O_{j−1}). Because each g ∈ Dₙ acts injectively on finite V and maps each O_i into O_i, we have g(O_i) = O_i and hence g(A_j) = A_j for all j. For any non-empty intersecting family ℱ ⊆ V, let j₀ be the least orbit index with ℱ ∩ O_{j₀} ≠ ∅. Then ℱ ⊆ A_{j₀} with zero elements removed at earlier stages; choosing u₀ ∈ ℱ ∩ O_{j₀} and g ∈ Dₙ with g(u₀) = r_{j₀} gives ℱ′ = g(ℱ) ⊆ A_{j₀} containing r_{j₀} with |ℱ′| = |ℱ|, preserving pairwise intersection, ear-star membership, and empty common intersection. Peeling orbits in ascending order of intersection degree settles all 1,430 decagon triangulations (82 D₁₀-orbits) in 942 static nodes (1,381 nodes combined for 4 ≤ n ≤ 10).
2. **Lemma 3.2 (Complement-coloring upper-bound and ear-star equality soundness):** At a `branch_prune` node with active clique Q (d = |Q| < K = Cₙ₋₃) and candidate set C, after branching sequentially on v₁, …, v_b ∈ C (routing any S ⊆ Q ∪ C meeting {v₁, …, v_b} to the least k with v_k ∈ S), any intersecting S missing {v₁, …, v_b} lies in Q ∪ P where P = C \ {v₁, …, v_b}. A coloring c : P → {0, …, B − 1} assigning disjoint triangulations to each color class restricts injectively to S \ Q, giving |S| ≤ d + B. Requiring the strict inequality d + B < Cₙ₋₃ forces |S| < Cₙ₋₃ on every pruned remainder, ensuring that every intersecting family of cardinality Cₙ₋₃ reaches a target-depth leaf where Q is verified equal to a full ear-star Starₙ(e).
3. **Hilton–Milner pruning and witness geometry (`HM(7) = 11` vs. `HM(8) = 32`):**
   - Replacing d + B < K by d + B ≤ H and adding explicit `common_chord` pruning (a chord c₀ belonging to all of Q ∪ P rules out ⋂_{T ∈ S} T = ∅) together with bitwise unavoidable-chord pruning (`(candDisjointMask(P) &&& interMask(Q)) != interMask(Q)`, equivalently `foldAndFast(P, interMask(Q)) != 0` in the packed 60-bit scalar verifier, where `interMask(Q) = ⋀_{T ∈ Q} mask(T)` and `candDisjointMask(P) = ⋁_{u ∈ P} ~mask(u)`) and Tomita–Segundo MCS Kempe color swaps compresses HM(8) ≤ 32 from 111,393 pre-compression search nodes recorded by the offline exporter to 1,418 bundled static nodes (879 coloring prunes and 539 chord prunes; 38 nodes for HM(7) ≤ 11).
   - **Heptagon witness 𝒲₇ (HM(7) = 11):** Set T₀ = {(1, 6), (2, 4), (2, 6), (4, 6)} and 𝒲₇ = {T₀} ∪ {T ∈ Star₇((0, 2)) : T ∩ T₀ ≠ ∅}. Inside Star₇((0, 2)) (14 triangulations of hexagon H = {0, 2, 3, 4, 5, 6}), 3 triangulations with (3, 5) ∈ T avoid (2, 6) and 1 triangulation {(0, 2), (0, 3), (0, 4), (0, 5)} with (3, 5) ∉ T avoids {(2, 4), (4, 6)}, leaving 14 − 4 = 10 triangulations meeting T₀ and |𝒲₇| = 11, with (0, 2) in 10/11 members and ⋂_{T ∈ 𝒲₇} T = ∅.
   - **Octagon witness 𝒲₈ (HM(8) = 32):** Set E₃ = {(0, 2), (3, 5), (5, 7)} and 𝒲₈ = {T ∈ 𝒯₈ : |T ∩ E₃| ≥ 2}. By pigeonhole on E₃, every two members share an ear in E₃. Exactly C₃ = 5 triangulations contain all three ears (triangulating pentagon {0, 2, 3, 5, 7}), and for each of the 3 pairs in E₃, C₄ − C₃ = 14 − 5 = 9 triangulations contain that pair alone, giving |𝒲₈| = 3 · 9 + 5 = 32 with each ear in E₃ appearing in 23/32 members, (0, 3) and (0, 5) in 10/32 each, and ⋂_{T ∈ 𝒲₈} T = ∅.

## 4. Fractional-clique obstructions and linear-programming duality

Every pairwise chord-disjoint set I ∈ ℐ(Gₙ) satisfies |I| ≤ ⌊n/2⌋ (yielding 3, 10, 50, 392, 5,044 non-empty disjoint sets for n = 4..8). Weak LP duality gives ∑_{T ∈ 𝒯ₙ} w(T) ≤ ∑_k y_k whenever w ≥ 0 sums to at most 1 on every I ∈ ℐ(Gₙ) and {(I_k, y_k)} covers every T ∈ 𝒯ₙ with weight at least 1.

| n | Cₙ₋₃ | ω_f(Gₙ) | ω_f − Cₙ₋₃ | Dₙ-orbit sizes and primal weights | |ℐ(Gₙ)|_{≠∅} | Dual size (LCM) |
|---:|---:|---:|---:|---|---:|---:|
| 4 | 1 | 1 | 0 | (2) at 1/2 | 3 | 1 (1) |
| 5 | 2 | 5/2 | +1/2 | (5) at 1/2 | 10 | 5 (2) |
| 6 | 5 | 6 | +1 | (6, 6, 2) at (1/2, 1/3, 1/2) → 3 + 2 + 1 = 6 | 50 | 6 (1) |
| 7 | 14 | 63/4 | +7/4 | (7, 14, 7, 14) at (1/2, 1/4, 1/4, 1/2) → 63/4 | 392 | 31 (4) |
| 8 | 42 | 133/3 | +7/3 | 1×(8) at 1/2; 5×(16), 3×(8) at 1/3; 2×(8) at 1/4; 1×(4) at 5/12 → 133/3 | 5,044 | 63 (3) |

Because ω_f(Gₙ) > Cₙ₋₃ for 5 ≤ n ≤ 8, unweighted fractional-clique LP relaxations cannot prove |ℱ| ≤ Cₙ₋₃ for n ≥ 5. At n = 5, G₅ ≅ C₅ is 2-regular with least adjacency eigenvalue −(1 + √5)/2, so both Lovász's theta number ϑ(G̅₅) and Hoffman's unweighted ratio bound equal √5 ≈ 2.2361 > 2 = C₂; for n ≥ 6, Gₙ is non-regular (degrees [8, 9] at n = 6, [27, 30] at n = 7, [89, 105] at n = 8), so unweighted regular-graph Hoffman bounds do not apply directly.

## 5. Formalization in Lean 4

Built on `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `module` headers and `autoImplicit = false`, every target theorem in `Solution.lean` compiles with zero `sorry`, zero `native_decide`, and only `[propext, Classical.choice, Quot.sound]`:

- `Challenge.lean`: frozen statement module containing the eleven definitions and six target theorems audited in `comparator.json` (`ambientTriangulations_spec_and_card`, `kalai_triangulations_le_ten`, `kalai_triangulations_eq_catalan_iff`, `hilton_milner_seven`, `hilton_milner_eight`, `fractional_clique_five_to_eight`).
- `Solution.lean`: top-level proof entry point exporting all six target theorems and importing `KalaiMeagher.Defs`, `KalaiMeagher.Enumeration`, `KalaiMeagher.Companions`, `KalaiMeagher.CertTree`, `KalaiMeagher.FractionalClique`, `KalaiMeagher.Bridge`, and `KalaiMeagher.Certificates`.
- `KalaiMeagher/Defs.lean`: combinatorial definitions matching `Challenge.lean` and constructive `Decidable` instances for chords, crossings, triangulations, and ears.
- `KalaiMeagher/Enumeration.lean`: pruning chord-subset enumeration, `mem_triangulationsFinset_iff`, `UInt64` bitmask bijection `triMasksEquiv` (`n ≤ 12`), and `ambientTriangulations_spec_and_card`.
- `KalaiMeagher/Companions.lean`: unselected companion lemmas (`KalaiMeagher.Audit`) proving definitional equivalence with `open-math-agents`, absence of ℕ-truncation artifacts for `n ≤ 3`, vacuity of `IsNonTrivialIntersecting` at `n = 4, 5`, witness attainment `HM(6) ≥ 4`, singleton disjoint-set non-degeneracy, `ω_f(G₄) = 1`, and strict rational gaps `Cₙ₋₃ < ω_f(Gₙ)` for `5 ≤ n ≤ 8`.
- `KalaiMeagher/CertTree.lean` and `KalaiMeagher/FastSoundness.lean`: `IdxTree` and `FastTree` logarithmic lookups, `2`-generator dihedral Dₙ orbit-peeling invariance, and soundness of both the `StaticNode` / `HmNode` verifiers and the `60`-bit binary-split `FastNode` / `HmFastNode` subgoal and orbit-chunk verifiers.
- `KalaiMeagher/FractionalClique.lean`: `LpIdxTree` lookup, denominator-cleared primal branch-and-bound, and weak LP duality soundness for `IsMaskFractionalClique`.
- `KalaiMeagher/Bridge.lean`: soundness bridges connecting the `UInt64` bitmask verifiers over `triMasks n` to the `Finset` predicates in `Challenge.lean`.
- `KalaiMeagher/CertDataSmall.lean`: Mathlib-free `60`-bit scalar RPN decoders, binary-split tree/stage verifiers, and `decide +kernel` replay for `4 ≤ n ≤ 9` EKR certificates, `HM(7..8)` certificates and witnesses, and integer-scaled primal/dual LP payloads (`5 ≤ n ≤ 8`).
- `KalaiMeagher/CertDataTenA.lean` and `KalaiMeagher/CertDataTenB.lean`: Mathlib-free `60`-bit packed decagon (`n = 10`, `M = 1,430`) D₁₀ generator trees and `decide +kernel` replay across all `157` binary-split subgoals (`0..79` and `80..156`) and `44` orbit-stage chunks (`82` orbits, `942` static nodes).
- `KalaiMeagher/Certificates.lean`: certificate assembly module (`Elab.async = false`) chaining the verified subgoals, orbit-stage chunks, ear-bit checks, Hilton–Milner witnesses, and LP dual covers into 4 ≤ n ≤ 10 EKR bounds and ear-star equality, HM(7) = 11, HM(8) = 32, and ω_f(G₅..G₈).

## 6. Computational methods, companion benchmarks, and reproducibility

Standalone computational results outside Lean:
1. **Unbundled offline hendecagon (n = 11) EKR check:** Across M = C₉ = 4,862 triangulations (44 chords, 228 D₁₁-orbits), an offline 3,098-node D₁₁-peeled tree checks |ℱ| ≤ 1,430 = C₈ with ear-star equality (2 ear-star orbit-representative leaves, 0 non-ear or larger hits); it is omitted from `verify/certificates.json.gz` due to the `< 1 MiB` repository file cap (and kept outside Lean due to the 3.5 GB per-process kernel RAM cap), while n ≥ 11 remains open for certified or formal proof.
2. **Enneagon (n = 9) Hilton–Milner witness (HM(9) ≥ 107):** Setting T₀ = {(0, 3), (0, 5), (0, 7), (1, 3), (3, 5), (5, 7)} ∈ 𝒯₉ defines 𝒲₉ := {T₀} ∪ {T ∈ Star₉((0, 2)) : T ∩ T₀ ≠ ∅} of cardinality |𝒲₉| = 1 + 106 = 107 with empty common intersection across all 27 internal chords (verified directly against `cached_universe[9]` in `verify/verify_kalai_meagher.py`), giving 107 ≤ HM(9) ≤ 131.
3. **Dual support deletion-irreducibility and smallest-support checks:** In pure Python standard library without Z3, `verify/verify_kalai_meagher.py` proves deletion-irreducibility of all five exported dual covers (1, 5, 6, 31, 63) and global support minimality (1, 5, 6) at n = 4, 5, 6 over the 1, 5, 15 unit-primal-sum disjoint sets algebraically over ℚ, and verifies the Gₙ degree spans (G₅ 2-regular, [8, 9], [27, 30], [89, 105]), while offline LP/Z3 runs found the unbundled smaller unreduced dual covers (27, 60) at n = 7, 8.

The pure-Python standard-library verifier `verify/verify_kalai_meagher.py` checks all 7 Catalan/ear-star counts, all 15 certificates in `verify/certificates.json.gz`, the explicit HM(9) ≥ 107 witness 𝒲₉, Gₙ degree spans, n = 4, 5, 6 global support minimality, and 9 negative-control tamper tests against `verify/expected_output.txt`.

## 7. Related work and status of the problem

- **Kalai and Meagher (2012) & Frost (2017):** Posed on MathOverflow `#114646` (Nov. 26, 2012); Frost (`#270134`, May 18, 2017) gave the fixed-chord Catalan comparison.
- **Olarte, Santos, Spreer, and Stump (2020):** *J. Combin. Theory Ser. A* 172 (2020), 105205 (`doi:10.1016/j.jcta.2019.105205`) proved |ℱ| ≤ Cₙ₋₃ for n ≤ 7 (Corollary 1.9) and reported an uncertified computer check for n ≤ 9 (pp. 2 and 5).
- **Leader and Tan (2026):** `arXiv:2610.39116v1` (Oct. 29, 2026) proved D-intersecting compression bounds for fixed-vertex, non-crossing, and ear chord families.
- **Prior and concurrent Lean 4 work:** Tanaka (`PALOMAR-2026-12-06-000008`, `truth-mines/ear-intersecting-triangulations` @ `5bae80a8218b2efc8a67aebf4c325e53d099900e`, Dec. 6, 2026) proved the all-n ear-intersecting case; `lefttosolve2/open-math-agents` (`PR #11636` and `PR #250422`, Dec. 11, 2026) proved n = 4, 5 star equality and HM(6) ≤ 4; `google-deepmind/formal-conjectures` open PR `#9817` (`e8f2b2efc628568c1650183822a58f0c59f83124`, unmerged to `main` as of Dec. 13, 2026) supplies the upstream `IsChord`, `Crosses`, `IsTriangulation`, and `kalai_triangulations` definitions matched in `Challenge.lean`.

## 8. Conclusion and open problems

Open directions include (1) constructing Dₙ-orbit-weighted Delsarte–Hoffman operators achieving Cₙ₋₃/Cₙ₋₂ = (n − 1)/(4n − 10) for all n ≥ 4, (2) proving |ℱ| ≤ Cₙ₋₃ for all n ≥ 11 (open for certified or formal proof, with n = 11 checked by an unbundled offline 3,098-node computation), and (3) determining HM(9) ∈ [107, 131] and asymptotic Hilton–Milner behavior for polygon triangulations.

## 9. Disclosure of AI assistance and code availability

Google Antigravity (`gemini-4-carbon` and `gemini-4-neon`, Google DeepMind) assisted with literature auditing, static certificate generation and verification scripts, Lean 4 formalization, and manuscript drafting, and `gemini-4-neon` (Google Antigravity, Google DeepMind) performed read-only pre-submission AI editorial review under the direction of Lucas Daniel Flowers, who takes full responsibility for the content; no AI system is listed as an author. Co-released in `https://github.com/lflowers01/kalai-meagher-triangulations` alongside `Challenge.lean`, `Solution.lean`, `KalaiMeagher/`, `comparator.json`, `formalization.yaml`, and `verify/`.

## References

1. The Formal Conjectures Authors, `FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean`, `google-deepmind/formal-conjectures` open PR `#9817` (`e8f2b2efc628568c1650183822a58f0c59f83124`, retrieved Dec. 13, 2026).
2. R. Frost, Answer `#270134` to MathOverflow `#114646` (May 18, 2017), `https://mathoverflow.net/a/270134`.
3. G. Kalai (with K. Meagher), *Intersecting family of triangulations*, MathOverflow `#114646` (Nov. 26, 2012), `https://mathoverflow.net/questions/114646/intersecting-family-of-triangulations`.
4. I. Leader and T. S. Tan, *Some results on intersecting families of triangulations*, `arXiv:2610.39116v1` (Oct. 29, 2026).
5. The mathlib Community, *The Lean mathematical library*, CPP 2020, 367–381, `doi:10.1145/3372885.3373824`.
6. J. A. Olarte, F. Santos, J. Spreer, and C. Stump, *The EKR property for flag pure simplicial complexes without boundary*, *J. Combin. Theory Ser. A* 172 (2020), 105205, `doi:10.1016/j.jcta.2019.105205`.
7. Open Math Agents contributors, `statements/mo-114646.lean` (PR `#11636`) and `reductions/mo-114646.R3.lean` (PR `#250422`, commit `3d71e3dfbc8466a7c437a53803ad3430c2887a48`), `https://github.com/lefttosolve2/open-math-agents/tree/f93a93fd7e87e785be489fe81825c22eaf51fca9` (retrieved Dec. 13, 2026).
8. T. Tanaka, *Exact Ear-Intersecting Kalai–Meagher Conjecture for Polygon Triangulations*, `PALOMAR-2026-12-06-000008` (`truth-mines/ear-intersecting-triangulations` @ `5bae80a8218b2efc8a67aebf4c325e53d099900e`, Dec. 6, 2026).
