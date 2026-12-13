# Lean 4 Proof of Finite Kalai–Meagher Bounds, Hilton–Milner Maxima, and Fractional-Clique Numbers for Polygon Triangulations

[![Palomar Mechanical Preflight](https://github.com/lflowers01/kalai-meagher-triangulations/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/kalai-meagher-triangulations/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Department of Mathematics, Purdue University, West Lafayette, IN, USA, `lflowers01`)<br>
**AI Co-Investigator & Formalization System:** Google Antigravity (`gemini-4-carbon` and `gemini-4-neon`, Google DeepMind, via T3 Code)<br>
**Paper (PDF):** [`paper/kalai-meagher-triangulations.pdf`](paper/kalai-meagher-triangulations.pdf) ([LaTeX source](paper/kalai-meagher-triangulations.tex))<br>
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry` and zero `native_decide` in `Solution.lean`

---

## At a Glance (Plain-English Summary)

- **Background & status:** On November 26, 2012, Gil Kalai (attributing independent discussion with Karen Meagher) asked on [MathOverflow `#114646`](https://mathoverflow.net/questions/114646/intersecting-family-of-triangulations) whether every family `ℱ` of triangulations of a convex `n`-gon in which every two triangulations share at least one interior diagonal has cardinality at most the Catalan number `Cₙ₋₃` (attained by the ear-star of all triangulations containing a fixed ear chord at perimeter distance `2`). Olarte, Santos, Spreer, and Stump ([`doi:10.1016/j.jcta.2019.105205`](https://doi.org/10.1016/j.jcta.2019.105205), Corollary 1.9) proved `|ℱ| ≤ Cₙ₋₃` mathematically for `n ≤ 7` and reported an uncertified computer check for `n ≤ 9` (pp. 2 and 5); Leader and Tan ([`arXiv:2610.39116v1`](https://arxiv.org/abs/2610.39116v1), October 2026) proved restricted `D`-intersecting compression bounds; Toru Tanaka (`PALOMAR-2026-12-06-000008`, December 2026) formalized the all-`n` ear-intersecting variant in Lean 4; and [`lefttosolve2/open-math-agents` @ `f93a93fd7e87e785be489fe81825c22eaf51fca9`](https://github.com/lefttosolve2/open-math-agents/tree/f93a93fd7e87e785be489fe81825c22eaf51fca9) (`reductions/mo-114646.R3.lean`, PR `#250422`, December 2026) proved `n = 4, 5` star equality and `HM(6) ≤ 4`. The general diagonal-intersecting conjecture remains open in Lean for `n ≥ 11`.
- **Contribution of this repository:** **Lucas Daniel Flowers** and **Google Antigravity** (`gemini-4-carbon` and `gemini-4-neon`, Google DeepMind) prove and formalize six theorems in **Lean 4** (`v4.36.0`, Mathlib `v4.36.0`): (1) **Catalan & ear-star specification** (`ambientTriangulations_spec_and_card`) — for `4 ≤ n ≤ 10`, `ambientTriangulations n` matches `IsTriangulation n` of size `Cₙ₋₂` (`2, 5, 14, 42, 132, 429, 1,430`) and admits intersecting ear-stars of size `Cₙ₋₃` (`1, 2, 5, 14, 42, 132, 429`); (2–3) **Kalai–Meagher upper bound & ear-star equality through the decagon** (`kalai_triangulations_le_ten`, `kalai_triangulations_eq_catalan_iff`) — for `4 ≤ n ≤ 10`, `|ℱ| ≤ Cₙ₋₃`, and `|ℱ| = Cₙ₋₃ ↔ ∃ e, IsEarStar n e ℱ`, providing kernel-checked proofs for `n = 8, 9` and extending both results to `n = 10`; (4–5) **Hilton–Milner non-star maxima** (`hilton_milner_seven`, `hilton_milner_eight`) — `HM(7) = 11` and `HM(8) = 32` (upper bounds and attaining witnesses); and (6) **Fractional-clique LP obstructions** (`fractional_clique_five_to_eight`) — `ω_f(G₅) = 5/2`, `ω_f(G₆) = 6`, `ω_f(G₇) = 63/4`, and `ω_f(G₈) = 133/3`, each strictly exceeding `Cₙ₋₃`.
- **What is formally verified vs. companion results:** [`comparator.json`](comparator.json) selects all six target theorems in [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) for [`leanprover/comparator`](https://github.com/leanprover/comparator) using only `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`). Supporting modules in `KalaiMeagher/` provide `UInt64` chord-bitmask bijections, dihedral `Dₙ` orbit-peeling soundness (`1,381` static EKR nodes across `4 ≤ n ≤ 10` and `1,456` HM nodes across `n = 7, 8`), `60`-bit unboxed-scalar binary-split subgoal/stage-chunk certificate verification, and denominator-cleared primal/dual LP checkers. Standalone computational companions outside Lean include the bundled pure-Python standard-library verifier [`verify/verify_kalai_meagher.py`](verify/verify_kalai_meagher.py) on [`verify/certificates.json.gz`](verify/certificates.json.gz) — which checks all `15` static certificates, verifies the explicit `9`-gon non-star witness `W₉ := {T₀} ∪ {T ∈ Star₉((0, 2)) : T ∩ T₀ ≠ ∅}` (`|W₉| = 1 + 106 = 107`, `107 ≤ HM(9) ≤ 131`) for `T₀ = {(0, 3), (0, 5), (0, 7), (1, 3), (3, 5), (5, 7)}`, verifies `Gₙ` degree spans (`G₅` `2`-regular, `[8, 9]`, `[27, 30]`, `[89, 105]`), and proves deletion-irreducibility of all five exported dual covers (`1, 5, 6, 31, 63`) and global support minimality (`1, 5, 6`) at `n = 4, 5, 6` algebraically over `ℚ` without Z3 — alongside unbundled offline computations checking `n = 11` (`|ℱ| ≤ 1,430 = C₈` via a `3,098`-node `D₁₁`-peeled tree, omitted from `verify/certificates.json.gz` due to the `< 1 MiB` repository file cap, while `n ≥ 11` remains open for certified or formal proof) and finding smaller unreduced dual covers (`27, 60`) at `n = 7, 8`.

---

## Mathematical Statement and Scope of Evidence

Label the vertices of a convex `n`-gon (`n ≥ 4`) cyclically by `0, 1, …, n − 1`. An interior chord is a pair `c = (a, b) ∈ ℕ × ℕ` with `a + 2 ≤ b < n` and `(a, b) ≠ (0, n − 1)`, and a triangulation `T` is a set of `n − 3` pairwise non-crossing chords (`IsTriangulation n T`, matching [`FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean` @ `e8f2b2efc628568c1650183822a58f0c59f83124`](https://github.com/google-deepmind/formal-conjectures/blob/e8f2b2efc628568c1650183822a58f0c59f83124/FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean) from `google-deepmind/formal-conjectures` open PR `#9817`). The **Kalai–Meagher problem** ([MathOverflow `#114646`](https://mathoverflow.net/questions/114646/intersecting-family-of-triangulations), November 26, 2012) asks whether every pairwise chord-intersecting family `ℱ` of `n`-gon triangulations satisfies:

> `(∀ T ∈ ℱ, IsTriangulation n T) ∧ (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty)  ⟹  |ℱ| ≤ Cₙ₋₃`

where:
- `Cₖ = catalan k = C(2k, k)/(k + 1)` is the `k`-th Catalan number (`|𝒯ₙ| = Cₙ₋₂` and `|Starₙ(e)| = Cₙ₋₃` for every ear chord `e` at cyclic distance `2`).
- `IsEarStar n e ℱ` means `e` is an ear chord (`IsEar n e`: `2` ears at `n = 4` and `n` ears for `n ≥ 5`) and `ℱ = {T ∈ 𝒯ₙ : e ∈ T}`.
- `IsNonTrivialIntersecting n ℱ` means `ℱ` is a non-empty intersecting family with empty common intersection (`¬∃ c, ∀ T ∈ ℱ, c ∈ T`; uninhabited for `n = 4, 5`).
- `HasFractionalCliqueNumber n q` means rational value `q` is both attained by and upper-bounds `∑_{T ∈ ambientTriangulations n} w(T)` over all nonnegative `w` summing to at most `1` on every pairwise chord-disjoint triangulation set `I` (`IsDisjointTriangulationSet n I`).

### 1. Theorems Audited by `leanprover/comparator` (`Challenge.lean` / `Solution.lean`)

1. `KalaiMeagher.ambientTriangulations_spec_and_card` — For `4 ≤ n ≤ 10`, `∀ T, T ∈ ambientTriangulations n ↔ IsTriangulation n T`, `(ambientTriangulations n).card = catalan (n − 2)`, and there exists an ear-star `ℱ` with `IsIntersectingFamily n ℱ` and `ℱ.card = catalan (n − 3)`.
2. `KalaiMeagher.kalai_triangulations_le_ten` — For `4 ≤ n ≤ 10`, every pairwise chord-intersecting family `ℱ` of `n`-gon triangulations satisfies `ℱ.card ≤ catalan (n − 3)`.
3. `KalaiMeagher.kalai_triangulations_eq_catalan_iff` — For `4 ≤ n ≤ 10`, a pairwise chord-intersecting family `ℱ` of `n`-gon triangulations satisfies `ℱ.card = catalan (n − 3) ↔ ∃ e, IsEarStar n e ℱ`.
4. `KalaiMeagher.hilton_milner_seven` — `(∀ ℱ, IsNonTrivialIntersecting 7 ℱ → ℱ.card ≤ 11) ∧ ∃ ℱ, IsNonTrivialIntersecting 7 ℱ ∧ ℱ.card = 11`.
5. `KalaiMeagher.hilton_milner_eight` — `(∀ ℱ, IsNonTrivialIntersecting 8 ℱ → ℱ.card ≤ 32) ∧ ∃ ℱ, IsNonTrivialIntersecting 8 ℱ ∧ ℱ.card = 32`.
6. `KalaiMeagher.fractional_clique_five_to_eight` — `HasFractionalCliqueNumber 5 (5 / 2) ∧ HasFractionalCliqueNumber 6 6 ∧ HasFractionalCliqueNumber 7 (63 / 4) ∧ HasFractionalCliqueNumber 8 (133 / 3)`.

### 2. Companion Results Outside `comparator.json`

- **Lean, not selected (definitions, enumeration & audit locks):** [`KalaiMeagher/Defs.lean`](KalaiMeagher/Defs.lean), [`KalaiMeagher/Enumeration.lean`](KalaiMeagher/Enumeration.lean), and [`KalaiMeagher/Companions.lean`](KalaiMeagher/Companions.lean) — Constructive `Decidable` instances, pruning non-crossing chord-subset enumeration (`mem_triangulationsFinset_iff`), `UInt64` bitmask bijections (`triMasksEquiv`, `n ≤ 12`), and unselected regression lemmas (`KalaiMeagher.Audit`) covering `open-math-agents` diagonal equivalence, `n ≤ 3` truncation guards, `n = 4, 5` Hilton–Milner vacuity, an attaining `4`-triangulation witness for `HM(6) ≥ 4`, singleton disjoint-set non-degeneracy, `ω_f(G₄) = 1`, and strict rational gaps `Cₙ₋₃ < ω_f(Gₙ)` for `5 ≤ n ≤ 8`.
- **Lean, not selected (verifiers & soundness bridges):** [`KalaiMeagher/CertTree.lean`](KalaiMeagher/CertTree.lean), [`KalaiMeagher/FractionalClique.lean`](KalaiMeagher/FractionalClique.lean), [`KalaiMeagher/Bridge.lean`](KalaiMeagher/Bridge.lean), and [`KalaiMeagher/FastSoundness.lean`](KalaiMeagher/FastSoundness.lean) — Balanced `IdxTree`, `FastTree`, and `LpIdxTree` `O(log M)` lookups, `2`-generator dihedral `Dₙ` orbit-peeling invariance, `60`-bit unboxed-scalar binary-split `FastNode` and `HmFastNode` soundness (`FastSoundness.lean`) alongside `StaticNode` and `HmNode` soundness (`CertTree.lean`), denominator-cleared primal branch-and-bound and weak LP duality soundness, and bitmask-to-`Finset` bridges.
- **Lean, not selected (certificate payloads & kernel replay):** [`KalaiMeagher/CertDataSmall.lean`](KalaiMeagher/CertDataSmall.lean), [`KalaiMeagher/CertDataTenA.lean`](KalaiMeagher/CertDataTenA.lean), [`KalaiMeagher/CertDataTenB.lean`](KalaiMeagher/CertDataTenB.lean), and [`KalaiMeagher/Certificates.lean`](KalaiMeagher/Certificates.lean) — Mathlib-free `60`-bit packed-scalar RPN decoders, re-indexed static `Dₙ`-peeled EKR subgoals and orbit chunks (`4 ≤ n ≤ 9` plus the `942`-node `n = 10` decagon split across `157` subgoals and `44` orbit chunks), Hilton–Milner trees and witnesses (`38` nodes for `HM(7)`, `1,418` nodes for `HM(8)`), integer-scaled primal/dual LP payloads, and `decide +kernel` replay (`Elab.async = false`).
- **Computational (not verified in Lean):** Bundled pure-Python stdlib verifier [`verify/verify_kalai_meagher.py`](verify/verify_kalai_meagher.py) ([`verify/expected_output.txt`](verify/expected_output.txt)) checking all `15` static certificates in [`verify/certificates.json.gz`](verify/certificates.json.gz), the explicit `9`-gon non-star witness `W₉ := {T₀} ∪ {T ∈ Star₉((0, 2)) : T ∩ T₀ ≠ ∅}` (`T₀ = {(0, 3), (0, 5), (0, 7), (1, 3), (3, 5), (5, 7)} ∈ 𝒯₉`, `|W₉| = 1 + 106 = 107`, giving `107 ≤ HM(9) ≤ 131`), `Gₙ` degree spans (`G₅` `2`-regular, `[8, 9]`, `[27, 30]`, `[89, 105]`), algebraic `ℚ`-column-rank deletion-irreducibility of all five exported dual covers (`1, 5, 6, 31, 63`) and global support minimality (`1, 5, 6`) at `n = 4, 5, 6` over the `1, 5, 15` unit-primal-sum disjoint sets without Z3, and `9` negative-control tamper tests; plus unbundled offline runs checking `n = 11` (`M = 4,862`, `228` `D₁₁`-orbits, `|ℱ| ≤ 1,430 = C₈` via a `3,098`-node tree omitted from `verify/certificates.json.gz` due to the `< 1 MiB` file cap, while `n ≥ 11` remains open for certified or formal proof), recording the `111,393` pre-compression `HM(8)` search-node count, and finding unreduced dual covers of sizes `27, 60` at `n = 7, 8`.

---

## Prior Work and Provenance

- **Gil Kalai & Karen Meagher (2012) and Robert Frost (2017):** Kalai posed the problem on [MathOverflow `#114646`](https://mathoverflow.net/questions/114646/intersecting-family-of-triangulations) on November 26, 2012; Frost ([answer `#270134`](https://mathoverflow.net/a/270134), May 18, 2017) recorded the fixed-chord Catalan product comparison `C_d · C_{n − 2 − d} ≤ C_{n − 3}`.
- **Jorge Alberto Olarte, Francisco Santos, Jonathan Spreer, and Christian Stump (2020):** In *J. Combin. Theory Ser. A* **172** (2020), **105205** ([`doi:10.1016/j.jcta.2019.105205`](https://doi.org/10.1016/j.jcta.2019.105205); [`arXiv:1710.02518v2`](https://arxiv.org/abs/1710.02518v2)), Olarte et al. proved `|ℱ| ≤ Cₙ₋₃` mathematically for `n ≤ 7` (Theorem 1.7 / Corollary 1.9) and reported an uncertified computer check for `n ≤ 9` (pp. 2 and 5).
- **Imre Leader and Ta Sheng Tan (October 2026):** [`arXiv:2610.39116v1`](https://arxiv.org/abs/2610.39116v1) (October 29, 2026) proved `D`-intersecting compression bounds for fixed-vertex chords, non-crossing chord families, and ear chord families.
- **Toru Tanaka (December 2026):** Palomar entry `PALOMAR-2026-12-06-000008` ([`truth-mines/ear-intersecting-triangulations` @ `5bae80a8218b2efc8a67aebf4c325e53d099900e`](https://github.com/truth-mines/ear-intersecting-triangulations/tree/5bae80a8218b2efc8a67aebf4c325e53d099900e), December 6, 2026) formalized `|ℱ| ≤ Cₙ₋₃` and ear-star equality in Lean 4 for ear-intersecting families (`IsEarIntersecting`) across all `n ≥ 4`, leaving general diagonal intersection open.
- **`open-math-agents` and `formal-conjectures`:** In [`lefttosolve2/open-math-agents` @ `f93a93fd7e87e785be489fe81825c22eaf51fca9`](https://github.com/lefttosolve2/open-math-agents/tree/f93a93fd7e87e785be489fe81825c22eaf51fca9), `statements/mo-114646.lean` (PR `#11636`, November 27, 2026) states the general conjecture with `sorry`, and `reductions/mo-114646.R3.lean` (PR `#250422`, commit `3d71e3dfbc8466a7c437a53803ad3430c2887a48`) proves `n = 4, 5` star equality and `HM(6) ≤ 4`. In `google-deepmind/formal-conjectures` open PR `#9817` ([`FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean` @ `e8f2b2efc628568c1650183822a58f0c59f83124`](https://github.com/google-deepmind/formal-conjectures/blob/e8f2b2efc628568c1650183822a58f0c59f83124/FormalConjectures/Arxiv/2610.39116/IntersectingTriangulations.lean), unmerged to `main` as of December 13, 2026), `IsChord`, `Crosses`, `IsTriangulation`, and `kalai_triangulations` match [`Challenge.lean`](Challenge.lean) token-for-token under Apache-2.0 attribution.
- **Scope boundary:** Beyond the searched public registries, repositories, and scholarly indexes as of December 13, 2026 UTC, coverage across unindexed, private, or concurrent work is undetermined, and no priority claim is made.

---

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Frozen definitions and six target theorem statements (`KalaiMeagher`, `6` intentional `sorry` placeholders) |
| [`Solution.lean`](Solution.lean) | Top-level `sorry`-free, `native_decide`-free Lean 4 entry point exporting all six Challenge theorems |
| [`KalaiMeagher/Defs.lean`](KalaiMeagher/Defs.lean) | Combinatorial definitions matching `Challenge.lean` and constructive `Decidable` instances |
| [`KalaiMeagher/Enumeration.lean`](KalaiMeagher/Enumeration.lean) | Pruning chord-subset enumeration, `UInt64` bitmask bijections, and `ambientTriangulations_spec_and_card` |
| [`KalaiMeagher/Companions.lean`](KalaiMeagher/Companions.lean) | Unselected audit locks (`n ≤ 3` guards, `n = 4, 5` HM vacuity, `HM(6) ≥ 4`, `ω_f(G₄) = 1`, LP gaps) |
| [`KalaiMeagher/CertTree.lean`](KalaiMeagher/CertTree.lean) | `IdxTree` logarithmic lookup, dihedral `Dₙ` orbit-peeling invariance, and `StaticNode` / `HmNode` soundness |
| [`KalaiMeagher/FractionalClique.lean`](KalaiMeagher/FractionalClique.lean) | `LpIdxTree` lookup, denominator-cleared primal branch-and-bound, and weak LP duality soundness |
| [`KalaiMeagher/Bridge.lean`](KalaiMeagher/Bridge.lean) | Soundness bridges connecting `UInt64` bitmask verifiers over `triMasks n` to `Challenge.lean` predicates |
| [`KalaiMeagher/CertDataSmall.lean`](KalaiMeagher/CertDataSmall.lean) | Mathlib-free `60`-bit scalar RPN verifiers and kernel replay for EKR (`4 ≤ n ≤ 9`), `HM(7..8)`, and `LP(5..8)` |
| [`KalaiMeagher/CertDataTenA.lean`](KalaiMeagher/CertDataTenA.lean) | Mathlib-free `60`-bit decagon (`n = 10`) `D₁₀` generator trees and kernel replay for subgoals `0 .. 79` |
| [`KalaiMeagher/CertDataTenB.lean`](KalaiMeagher/CertDataTenB.lean) | Mathlib-free `60`-bit decagon (`n = 10`) kernel replay for subgoals `80 .. 156` and orbit chunks `0 .. 43` |
| [`KalaiMeagher/FastSoundness.lean`](KalaiMeagher/FastSoundness.lean) | Soundness of the `60`-bit binary-split `FastNode` / `HmFastNode` and `2`-generator orbit verifiers |
| [`KalaiMeagher/Certificates.lean`](KalaiMeagher/Certificates.lean) | Chained certificate assembly for EKR (`4 ≤ n ≤ 10`), `HM(7) = 11` & `HM(8) = 32`, and `LP(5..8)` |
| [`comparator.json`](comparator.json) | [`leanprover/comparator`](https://github.com/leanprover/comparator) configuration auditing `Challenge` against `Solution` |
| [`formalization.yaml`](formalization.yaml) | Schema `v0.4` metadata for the Palomar Formalization Registry |
| [`verify/verify_kalai_meagher.py`](verify/verify_kalai_meagher.py) | Standalone Python 3 stdlib certificate verifier, [`verify/certificates.json.gz`](verify/certificates.json.gz), and [`verify/expected_output.txt`](verify/expected_output.txt) |
| [`paper/kalai-meagher-triangulations.pdf`](paper/kalai-meagher-triangulations.pdf) | Compiled `amsart` mathematical paper |
| [`paper/kalai-meagher-triangulations.tex`](paper/kalai-meagher-triangulations.tex) | LaTeX source for `kalai-meagher-triangulations.pdf` |
| [`paper/kalai-meagher-triangulations.md`](paper/kalai-meagher-triangulations.md) | Unicode-math Markdown companion of the mathematical paper |
| [`CITATION.cff`](CITATION.cff) | Academic citation metadata |
| [`LICENSE`](LICENSE) | Apache License, Version 2.0 |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | Pinned Palomar mechanical preflight workflow |

---

## Building and Verifying Locally

```bash
lake exe cache get                 # Mathlib v4.36.0 cache
lake build Challenge Solution      # 0 warnings, 0 sorry, 0 native_decide in Solution
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
python verify/verify_kalai_meagher.py
```

All six proved theorems in [`Solution.lean`](Solution.lean) depend solely on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Attribution & AI Disclosure

This formalization and companion paper were produced jointly by **Lucas Daniel Flowers** (Department of Mathematics, Purdue University, West Lafayette, IN, USA, `lflowers01`; human author, research lead, and responsible maintainer) and **Google Antigravity** (`gemini-4-carbon` and `gemini-4-neon`, Google DeepMind, running in T3 Code), which assisted with prior-art auditing, static certificate construction, Lean 4 formalization, and manuscript drafting (`gemini-4-carbon` and `gemini-4-neon`) as well as read-only pre-submission AI editorial review (`gemini-4-neon`) under the author's direction. Per Palomar Registry's human-authorship policy, `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml) list the responsible human author while `automation` and `review` document the automated systems' roles.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
