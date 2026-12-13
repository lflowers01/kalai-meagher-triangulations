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
public import KalaiMeagher.Enumeration
public import KalaiMeagher.CertTree
public import KalaiMeagher.FractionalClique

/-!
# Soundness Bridge Between Bitmask Certificate Verifiers and Polygon Triangulation Predicates

Connects the computable `UInt64` bitmask verifiers over `triMasks n` (`checkEkrCert`,
`checkHmCert`, `checkPrimalClique`, and `checkDualCover`) to the combinatorial predicates on
`Finset (Finset (ℕ × ℕ))` in `Challenge.lean` (`IsTriangulation`, `IsEarStar`,
`IsNonTrivialIntersecting`, and `HasFractionalCliqueNumber`):

1. `bridge_ekr_le`: Catalan upper bound `ℱ.card ≤ catalan (n - 3)` from `checkEkrCert`.
2. `bridge_ekr_eq_iff`: Ear-star equality characterization `ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ`
   from `checkEarBits` and `checkEkrCert` for `4 ≤ n ≤ 10`.
3. `bridge_hm_exact`: Hilton-Milner upper bound and witness attainment from `checkHmCert` and
   `checkHmWitness`.
4. `bridge_fractional_clique`: Primal-dual fractional clique value `HasFractionalCliqueNumber n (numer / denom)`
   from `checkPrimalClique` and `checkDualCover`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KalaiMeagher

/-! ## 1. Bitmask Index Pullback and Chord-Bit Membership Helpers -/

private theorem triMasks_getElem!_eq (n : ℕ) (i : Fin (triMasks n).size) :
    (triMasks n)[i.1]! = (triMasks n)[i.1] :=
  getElem!_pos (triMasks n) i.1 i.2

private def familyIdxFinset {n : ℕ} (ℱ : Finset (Finset (ℕ × ℕ))) :
    Finset (Fin (triMasks n).size) :=
  Finset.univ.filter (fun i => decodeMask n (triMasks n)[i.1] ∈ ℱ)

private theorem decodeMask_triMasks_injective {n : ℕ} (hlen : (chordsList n).length ≤ 64) :
    Function.Injective (fun i : Fin (triMasks n).size => decodeMask n (triMasks n)[i.1]) := by
  intro i j hij
  have heq : (triMasksEquiv n hlen) i = (triMasksEquiv n hlen) j := Subtype.ext hij
  exact (triMasksEquiv n hlen).injective heq

private theorem familyIdxFinset_image_eq {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    {ℱ : Finset (Finset (ℕ × ℕ))} (hℱ : ∀ T ∈ ℱ, IsTriangulation n T) :
    (familyIdxFinset (n := n) ℱ).image (fun i => decodeMask n (triMasks n)[i.1]) = ℱ := by
  ext T
  simp only [familyIdxFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hT
    let i := (triMasksTriangulationEquiv n hlen).symm ⟨T, hℱ T hT⟩
    have hi_eq : decodeMask n (triMasks n)[i.1] = T :=
      congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hℱ T hT⟩)
    exact ⟨i, hi_eq.symm ▸ hT, hi_eq⟩

private theorem familyIdxFinset_card_eq {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    {ℱ : Finset (Finset (ℕ × ℕ))} (hℱ : ∀ T ∈ ℱ, IsTriangulation n T) :
    (familyIdxFinset (n := n) ℱ).card = ℱ.card := by
  calc (familyIdxFinset (n := n) ℱ).card
      = ((familyIdxFinset (n := n) ℱ).image (fun i => decodeMask n (triMasks n)[i.1])).card :=
        (Finset.card_image_of_injective _ (decodeMask_triMasks_injective hlen)).symm
    _ = ℱ.card := congrArg Finset.card (familyIdxFinset_image_eq hlen hℱ)

private theorem familyIdxFinset_inter {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    {ℱ : Finset (Finset (ℕ × ℕ))}
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ∀ u ∈ familyIdxFinset (n := n) ℱ, ∀ v ∈ familyIdxFinset (n := n) ℱ,
      (((triMasks n)[u.1]! &&& (triMasks n)[v.1]!) != 0) = true := by
  intro u hu v hv
  have huℱ : decodeMask n (triMasks n)[u.1] ∈ ℱ := (Finset.mem_filter.mp hu).2
  have hvℱ : decodeMask n (triMasks n)[v.1] ∈ ℱ := (Finset.mem_filter.mp hv).2
  rw [triMasks_getElem!_eq, triMasks_getElem!_eq, ← triMasks_inter_nonempty_iff hlen u v]
  exact hint _ huℱ _ hvℱ

private theorem bridge_testBit64_encodeFrom_out {i : ℕ} {cs : List (ℕ × ℕ)}
    (T : Finset (ℕ × ℕ)) (hlen : i + cs.length ≤ 64) {j : ℕ} (hj64 : j < 64)
    (hj : j < i ∨ i + cs.length ≤ j) :
    testBit64 (encodeFrom i cs T) j = false := by
  induction cs generalizing i with
  | nil => simp [encodeFrom]
  | cons c cs ih =>
    simp only [List.length_cons] at hlen hj
    have hi64 : i < 64 := by omega
    have hji : j ≠ i := by omega
    have hj' : j < i + 1 ∨ (i + 1) + cs.length ≤ j := by omega
    have hrest := ih (by omega) hj'
    simp only [encodeFrom]
    split_ifs
    · simp [testBit64_chordBit hi64 hj64, hji, hrest]
    · exact hrest

private theorem bridge_bit_eq_testBit64 (x : UInt64) (b : ℕ) (hb : b < 64) :
    (((x >>> b) &&& 1) == 1) = testBit64 x b := by
  change (((x >>> b.toUInt64) &&& 1) == 1) = x.toBitVec.getLsbD b
  have hbv_shift : (x >>> b.toUInt64).toBitVec.getLsbD 0 = x.toBitVec.getLsbD b := by
    rw [UInt64.toBitVec_shiftRight]
    simp [Nat.mod_eq_of_lt hb, hb]
  by_cases hbit : x.toBitVec.getLsbD b = true
  · rw [hbit, beq_iff_eq]
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [UInt64.toBitVec_and]
    simp only [BitVec.getLsbD_and]
    by_cases hi0 : i = 0
    · subst hi0
      rw [hbv_shift, hbit]
      decide
    · have h1 : ((1 : UInt64).toBitVec.getLsbD i) = false := by
        have : (1 : UInt64).toBitVec = 1#64 := rfl
        rw [this, BitVec.getLsbD_one]
        simp [hi0]
      rw [h1, Bool.and_false]
  · have hbf : x.toBitVec.getLsbD b = false := Bool.eq_false_iff.mpr hbit
    rw [hbf]
    apply Bool.eq_false_iff.mpr
    intro heq
    rw [beq_iff_eq] at heq
    have h0 := congrArg (fun z : UInt64 => z.toBitVec.getLsbD 0) heq
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hbv_shift, hbf, Bool.false_and] at h0
    exact absurd h0 (by decide)

private theorem not_mem_decodeFrom_of_not_mem (i : ℕ) {cs : List (ℕ × ℕ)} {c : ℕ × ℕ}
    (hc : c ∉ cs) (m : UInt64) : c ∉ decodeFrom i cs m :=
  fun hmem => hc ((decodeFrom_sublist i cs m).subset hmem)

private theorem getElem_mem_decodeFrom_iff :
    ∀ (cs : List (ℕ × ℕ)), cs.Nodup → ∀ (i k : ℕ) (hk : k < cs.length) (m : UInt64),
      cs[k] ∈ decodeFrom i cs m ↔ testBit64 m (i + k) = true
  | [], _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | c :: cs, hnd, i, 0, _, m => by
    rcases List.nodup_cons.mp hnd with ⟨hc_not, _⟩
    have hnot : c ∉ decodeFrom (i + 1) cs m := not_mem_decodeFrom_of_not_mem (i + 1) hc_not m
    simp only [List.getElem_cons_zero, Nat.add_zero, decodeFrom]
    cases testBit64 m i <;> simp [hnot]
  | c :: cs, hnd, i, k + 1, hk, m => by
    rcases List.nodup_cons.mp hnd with ⟨hc_not, hcs_nd⟩
    have hk' : k < cs.length := Nat.lt_of_succ_lt_succ hk
    have hne : cs[k] ≠ c := fun heq => hc_not (heq ▸ List.getElem_mem hk')
    have hadd : i + (k + 1) = (i + 1) + k := by omega
    simp only [List.getElem_cons_succ, decodeFrom, hadd]
    cases testBit64 m i
    · simp [getElem_mem_decodeFrom_iff cs hcs_nd (i + 1) k hk' m]
    · simp [List.mem_cons, hne, getElem_mem_decodeFrom_iff cs hcs_nd (i + 1) k hk' m]

theorem chord_mem_decodeMask_iff_testBit64 (n : ℕ) {b : ℕ} (hb : b < (chordsList n).length)
    (m : UInt64) :
    (chordsList n)[b]! ∈ decodeMask n m ↔ testBit64 m b = true := by
  rw [getElem!_pos (chordsList n) b hb]
  simpa [decodeMask, decodeMaskList] using
    getElem_mem_decodeFrom_iff (chordsList n) (chordsList_nodup n) 0 b hb m

/-! ## 2. Bridge Theorems (1) and (2): EKR Bound and Ear-Star Characterization -/

/-- Bridge theorem (1): a verified `checkEkrCert` on `triMasks n` (`n ≤ 12`) establishes the
Catalan upper bound `ℱ.card ≤ catalan (n - 3)` for every intersecting triangulation family `ℱ`. -/
theorem bridge_ekr_le (n : ℕ) (hn : n ≤ 12)
    {earBits : List ℕ} {perms : List (Array ℕ)} {stages : List OrbitStage}
    (hCert : checkEkrCert (triMasks n) earBits perms (catalan (n - 3)) stages = true)
    (ℱ : Finset (Finset (ℕ × ℕ)))
    (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card ≤ catalan (n - 3) := by
  have hlen : (chordsList n).length ≤ 64 := chordsList_len_le_64_of_le_12 hn
  rw [← familyIdxFinset_card_eq hlen hℱ]
  exact ekrCert_card_le (triMasks n) earBits perms (catalan (n - 3)) stages hCert
    (familyIdxFinset ℱ) (familyIdxFinset_inter hlen hint)

/-- Computable verifier checking that each `b ∈ earBits` indexes an in-range chord
`(chordsList n)[b]!` satisfying `isEarBool n`, whose bit `b` in `(triMasks n)[v.1]` matches
chord membership `(chordsList n)[b]! ∈ decodeMask n (triMasks n)[v.1]`. -/
def checkEarBits (n : ℕ) (earBits : List ℕ) : Bool :=
  let cs := chordsList n
  earBits.all fun b => Nat.blt b cs.length && isEarBool n cs[b]!

theorem checkEarBits_spec {n : ℕ} (hn : n ≤ 12) {earBits : List ℕ}
    (hEars : checkEarBits n earBits = true) {b : ℕ} (hb_mem : b ∈ earBits) :
    IsEar n (chordsList n)[b]! ∧
      ∀ v : Fin (triMasks n).size,
        ((((triMasks n)[v.1]! >>> b) &&& 1) == 1) = true ↔
          (chordsList n)[b]! ∈ decodeMask n (triMasks n)[v.1] := by
  unfold checkEarBits at hEars
  rw [List.all_eq_true] at hEars
  have hb := hEars b hb_mem
  simp only [Bool.and_eq_true, Nat.blt_eq, isEarBool_eq_true_iff] at hb
  rcases hb with ⟨hb_lt, hb_ear⟩
  have hlen : (chordsList n).length ≤ 64 := chordsList_len_le_64_of_le_12 hn
  have hb64 : b < 64 := Nat.lt_of_lt_of_le hb_lt hlen
  refine ⟨hb_ear, fun v => ?_⟩
  rw [triMasks_getElem!_eq, bridge_bit_eq_testBit64 _ b hb64,
    chord_mem_decodeMask_iff_testBit64 n hb_lt]

private theorem one_le_catalan_sub_three {n : ℕ} (hn : 4 ≤ n) (h10 : n ≤ 10) :
    1 ≤ catalan (n - 3) := by
  have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4 - 3 = 1 from rfl, catalan_one]
  · rw [show 5 - 3 = 2 from rfl, catalan_two]; decide
  · rw [show 6 - 3 = 3 from rfl, catalan_three]; decide
  · rw [show 7 - 3 = 4 from rfl, catalan_four]; decide
  · rw [show 8 - 3 = 5 from rfl, catalan_five]; decide
  · rw [show 9 - 3 = 6 from rfl, catalan_six]; decide
  · rw [show 10 - 3 = 7 from rfl, catalan_seven]; decide

/-- Bridge theorem (2): for `4 ≤ n ≤ 10`, verified `checkEarBits` and `checkEkrCert` establish
`ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ` for every intersecting triangulation family `ℱ`. -/
theorem bridge_ekr_eq_iff (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    {earBits : List ℕ} {perms : List (Array ℕ)} {stages : List OrbitStage}
    (hEars : checkEarBits n earBits = true)
    (hCert : checkEkrCert (triMasks n) earBits perms (catalan (n - 3)) stages = true)
    (ℱ : Finset (Finset (ℕ × ℕ)))
    (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ := by
  constructor
  · intro hCard
    have hn12 : n ≤ 12 := by omega
    have hlen : (chordsList n).length ≤ 64 := chordsList_len_le_64_of_le_12 hn12
    have hTarget : 1 ≤ catalan (n - 3) := one_le_catalan_sub_three hn h10
    have hS_card : (familyIdxFinset (n := n) ℱ).card = catalan (n - 3) := by
      rw [familyIdxFinset_card_eq hlen hℱ, hCard]
    rcases ekrCert_eq_target_imp_earStar (triMasks n) earBits perms (catalan (n - 3)) stages
        hCert hTarget (familyIdxFinset ℱ) (familyIdxFinset_inter hlen hint) hS_card with
      ⟨b, hb_mem, hS_iff⟩
    rcases checkEarBits_spec hn12 hEars hb_mem with ⟨he_ear, hbit_iff⟩
    refine ⟨(chordsList n)[b]!, he_ear, fun T => ?_⟩
    constructor
    · intro hTℱ
      have hT_tri : IsTriangulation n T := hℱ T hTℱ
      let v := (triMasksTriangulationEquiv n hlen).symm ⟨T, hT_tri⟩
      have hv_dec : decodeMask n (triMasks n)[v.1] = T :=
        congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hT_tri⟩)
      have hvS : v ∈ familyIdxFinset (n := n) ℱ := by
        simp [familyIdxFinset, hv_dec, hTℱ]
      have heT : (chordsList n)[b]! ∈ T := by
        rw [← hv_dec, ← hbit_iff v]
        exact (hS_iff v).mp hvS
      exact ⟨hT_tri, heT⟩
    · rintro ⟨hT_tri, heT⟩
      let v := (triMasksTriangulationEquiv n hlen).symm ⟨T, hT_tri⟩
      have hv_dec : decodeMask n (triMasks n)[v.1] = T :=
        congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hT_tri⟩)
      have hv_bit : ((((triMasks n)[v.1]! >>> b) &&& 1) == 1) = true := by
        rw [hbit_iff v, hv_dec]
        exact heT
      have hvS : v ∈ familyIdxFinset (n := n) ℱ := (hS_iff v).mpr hv_bit
      have hmem : decodeMask n (triMasks n)[v.1] ∈ ℱ := (Finset.mem_filter.mp hvS).2
      rwa [hv_dec] at hmem
  · rintro ⟨e, heStar⟩
    exact isEarStar_card_eq_catalan_le_ten hn h10 heStar

/-! ## 3. Bridge Theorem (3): Hilton-Milner Upper Bound and Attainment -/

/-- Computable verifier checking that `witnessIndices` encodes `hmBound ≥ 1` distinct in-bounds
triangulation masks that pairwise share a chord bit and have empty common chord intersection. -/
def checkHmWitness (n hmBound : ℕ) (witnessIndices : List ℕ) : Bool :=
  let masks := triMasks n
  let M := masks.size
  checkNodupNat witnessIndices &&
    witnessIndices.length == hmBound &&
    decide (1 ≤ hmBound) &&
    witnessIndices.all (· < M) &&
    witnessIndices.all (fun u => witnessIndices.all (fun v => (masks[u]! &&& masks[v]!) != 0)) &&
    (witnessIndices.foldl (fun acc u => acc &&& masks[u]!) 0xFFFFFFFFFFFFFFFF) == 0

private theorem checkNodupNat_eq_true_iff (xs : List ℕ) :
    checkNodupNat xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [checkNodupNat]
  | cons x rest ih =>
    simp [checkNodupNat, List.nodup_cons, List.contains_eq_mem, ih]

private theorem bridge_nodup_map_on {α β : Type*} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih has (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rw [List.mem_map]
    rintro ⟨y, hy, hfy⟩
    exact ha (hinj y (List.mem_cons_of_mem a hy) a List.mem_cons_self hfy ▸ hy)

private theorem bridge_allOnes64_getLsbD (b : ℕ) (hb : b < 64) :
    (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD b = true := by
  have : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
  rw [this, BitVec.getLsbD_allOnes]
  exact decide_eq_true hb

private theorem finset_fold_and_getLsbD_iff {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → UInt64) (b : ℕ) (hb : b < 64) :
    (S.fold (fun a c : UInt64 => a &&& c) 0xFFFFFFFFFFFFFFFF f).toBitVec.getLsbD b = true ↔
      ∀ u ∈ S, (f u).toBitVec.getLsbD b = true := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.fold_empty, bridge_allOnes64_getLsbD b hb]
    simp
  | @insert a R ha ih =>
    rw [Finset.fold_insert ha, UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

private theorem list_foldl_and_getLsbD_true (xs : List ℕ) (f : ℕ → UInt64) (init : UInt64)
    (b : ℕ) (hinit : init.toBitVec.getLsbD b = true)
    (hall : ∀ u ∈ xs, (f u).toBitVec.getLsbD b = true) :
    (xs.foldl (fun acc u => acc &&& f u) init).toBitVec.getLsbD b = true := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    apply ih (init &&& f a)
    · rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hinit, hall a List.mem_cons_self]
      rfl
    · exact fun u hu => hall u (List.mem_cons_of_mem a hu)

/-- Bridge theorem (3): for `n ≤ 12`, verified `checkHmCert` and `checkHmWitness` establish both
the Hilton-Milner upper bound `ℱ.card ≤ hmBound` and witness attainment `ℱ.card = hmBound`. -/
theorem bridge_hm_exact (n hmBound : ℕ) (hn : n ≤ 12)
    {perms : List (Array ℕ)} {stages : List HmOrbitStage} {witnessIndices : List ℕ}
    (hCert : checkHmCert (triMasks n) perms hmBound stages = true)
    (hWit : checkHmWitness n hmBound witnessIndices = true) :
    (∀ ℱ, IsNonTrivialIntersecting n ℱ → ℱ.card ≤ hmBound) ∧
      (∃ ℱ, IsNonTrivialIntersecting n ℱ ∧ ℱ.card = hmBound) := by
  have hlen : (chordsList n).length ≤ 64 := chordsList_len_le_64_of_le_12 hn
  constructor
  · intro ℱ ⟨⟨hℱ, hint⟩, hneℱ, hno⟩
    let S := familyIdxFinset (n := n) ℱ
    have hS_ne : S.Nonempty := by
      rw [← Finset.card_pos, familyIdxFinset_card_eq hlen hℱ]
      exact Finset.card_pos.mpr hneℱ
    have hNonStar :
        (S.fold (fun a c : UInt64 => a &&& c) 0xFFFFFFFFFFFFFFFF
          (fun u => (triMasks n)[u.1]!) == 0) = true := by
      rw [beq_iff_eq]
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro b hb64
      have hz : (0 : UInt64).toBitVec.getLsbD b = false := BitVec.getLsbD_zero
      rw [hz]
      apply Bool.eq_false_iff.mpr
      intro hb_true
      rw [finset_fold_and_getLsbD_iff S _ b hb64] at hb_true
      by_cases hb_lt : b < (chordsList n).length
      · apply hno
        refine ⟨(chordsList n)[b]!, fun T hTℱ => ?_⟩
        let v := (triMasksTriangulationEquiv n hlen).symm ⟨T, hℱ T hTℱ⟩
        have hv_dec : decodeMask n (triMasks n)[v.1] = T :=
          congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hℱ T hTℱ⟩)
        have hvS : v ∈ S := by simp [S, familyIdxFinset, hv_dec, hTℱ]
        have hv_bit := hb_true v hvS
        rw [triMasks_getElem!_eq] at hv_bit
        rw [← hv_dec, chord_mem_decodeMask_iff_testBit64 n hb_lt]
        exact hv_bit
      · rcases hS_ne with ⟨u₀, hu₀⟩
        have hu₀_bit : testBit64 (triMasks n)[u₀.1] b = true := by
          have h0 := hb_true u₀ hu₀
          rwa [triMasks_getElem!_eq] at h0
        rw [← encodeFinset_decodeMask_triMasks hlen u₀] at hu₀_bit
        have hout :
            testBit64 (encodeFrom 0 (chordsList n) (decodeMask n (triMasks n)[u₀.1])) b = false :=
          bridge_testBit64_encodeFrom_out _ (by simpa using hlen) hb64 (Or.inr (by omega))
        change testBit64 (encodeFrom 0 (chordsList n) (decodeMask n (triMasks n)[u₀.1])) b = true at hu₀_bit
        rw [hout] at hu₀_bit
        exact absurd hu₀_bit Bool.false_ne_true
    rw [← familyIdxFinset_card_eq hlen hℱ]
    exact hmCert_card_le (triMasks n) perms hmBound stages hCert S hS_ne
      (familyIdxFinset_inter hlen hint) hNonStar
  · unfold checkHmWitness at hWit
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hWit
    rcases hWit with ⟨⟨⟨⟨⟨hnd_raw, hlen_w⟩, hpos⟩, hbounds⟩, hpair⟩, hfold0⟩
    have hnd_idx : witnessIndices.Nodup := (checkNodupNat_eq_true_iff witnessIndices).mp hnd_raw
    let wList : List (Finset (ℕ × ℕ)) :=
      witnessIndices.map (fun u => decodeMask n (triMasks n)[u]!)
    let ℱ : Finset (Finset (ℕ × ℕ)) := wList.toFinset
    have hw_nodup : wList.Nodup := by
      refine bridge_nodup_map_on hnd_idx (fun u hu v hv heq => ?_)
      have hu_lt : u < (triMasks n).size := hbounds u hu
      have hv_lt : v < (triMasks n).size := hbounds v hv
      rw [getElem!_pos (triMasks n) u hu_lt, getElem!_pos (triMasks n) v hv_lt] at heq
      have hfin : (⟨u, hu_lt⟩ : Fin (triMasks n).size) = ⟨v, hv_lt⟩ :=
        decodeMask_triMasks_injective hlen heq
      exact congrArg Fin.val hfin
    have hcard : ℱ.card = hmBound := by
      calc ℱ.card = wList.length := List.toFinset_card_of_nodup hw_nodup
        _ = witnessIndices.length := List.length_map _
        _ = hmBound := hlen_w
    have hℱ_tri : ∀ T ∈ ℱ, IsTriangulation n T := by
      intro T hT
      rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨u, hu, rfl⟩
      have hu_lt : u < (triMasks n).size := hbounds u hu
      rw [getElem!_pos (triMasks n) u hu_lt, ← mem_triangulationsFinset_iff]
      exact decodeMask_triMasks_mem hlen ⟨u, hu_lt⟩
    have hℱ_inter : ∀ T ∈ ℱ, ∀ R ∈ ℱ, (T ∩ R).Nonempty := by
      intro T hT R hR
      rcases List.mem_map.mp (List.mem_toFinset.mp hT) with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hR) with ⟨v, hv, rfl⟩
      have hu_lt : u < (triMasks n).size := hbounds u hu
      have hv_lt : v < (triMasks n).size := hbounds v hv
      have hnz := hpair u hu v hv
      rw [getElem!_pos (triMasks n) u hu_lt, getElem!_pos (triMasks n) v hv_lt]
      rw [getElem!_pos (triMasks n) u hu_lt, getElem!_pos (triMasks n) v hv_lt] at hnz
      exact (triMasks_inter_nonempty_iff hlen ⟨u, hu_lt⟩ ⟨v, hv_lt⟩).mpr hnz
    have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
    have hℱ_no : ¬ ∃ c, ∀ T ∈ ℱ, c ∈ T := by
      rintro ⟨c, hc_all⟩
      rcases hℱ_ne with ⟨T₀, hT₀⟩
      have hc_ch : IsChord n c := (hℱ_tri T₀ hT₀).1 c (hc_all T₀ hT₀)
      rcases List.mem_iff_getElem.mp ((mem_chordsList_iff n c).mpr hc_ch) with ⟨b, hb_lt, hcb⟩
      have hb64 : b < 64 := Nat.lt_of_lt_of_le hb_lt hlen
      have hall_b : ∀ u ∈ witnessIndices, ((triMasks n)[u]!).toBitVec.getLsbD b = true := by
        intro u hu
        have hTu : decodeMask n (triMasks n)[u]! ∈ ℱ :=
          List.mem_toFinset.mpr (List.mem_map_of_mem hu)
        have hc_mem : (chordsList n)[b]! ∈ decodeMask n (triMasks n)[u]! := by
          rw [getElem!_pos (chordsList n) b hb_lt, hcb]
          exact hc_all _ hTu
        exact (chord_mem_decodeMask_iff_testBit64 n hb_lt _).mp hc_mem
      have htrue := list_foldl_and_getLsbD_true witnessIndices (fun u => (triMasks n)[u]!)
        0xFFFFFFFFFFFFFFFF b (bridge_allOnes64_getLsbD b hb64) hall_b
      rw [hfold0, show (0 : UInt64).toBitVec.getLsbD b = false from BitVec.getLsbD_zero] at htrue
      exact absurd htrue Bool.false_ne_true
    exact ⟨ℱ, ⟨⟨hℱ_tri, hℱ_inter⟩, hℱ_ne, hℱ_no⟩, hcard⟩

/-! ## 4. Bridge Theorem (4): Fractional Clique Number via Primal-Dual LP Certificates -/

private theorem sum_triangulationsFinset_eq_fin_sum {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    (g : Finset (ℕ × ℕ) → ℚ) :
    (∑ T ∈ triangulationsFinset n, g T) =
      ∑ i : Fin (triMasks n).size, g (decodeMask n (triMasks n)[i.1]) := by
  let e := triMasksEquiv n hlen
  have himg : (Finset.univ : Finset (Fin (triMasks n).size)).image
      (fun i => decodeMask n (triMasks n)[i.1]) = triangulationsFinset n := by
    ext T
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact decodeMask_triMasks_mem hlen i
    · intro hT
      refine ⟨e.symm ⟨T, hT⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨T, hT⟩)
  rw [← himg, Finset.sum_image (fun i _ j _ hij => decodeMask_triMasks_injective hlen hij)]

/-- Bridge theorem (4): for `n ≤ 12`, verified `checkPrimalClique` and `checkDualCover` establish
`HasFractionalCliqueNumber n ((numer : ℚ) / (denom : ℚ))`. -/
theorem bridge_fractional_clique (n numer denom : ℕ) (hn : n ≤ 12)
    {primalW : Array ℕ} {dualSets : List (ℕ × List ℕ)}
    (hPrimal : checkPrimalClique (triMasks n) primalW numer denom = true)
    (hDual : checkDualCover (triMasks n) dualSets numer denom = true) :
    HasFractionalCliqueNumber n ((numer : ℚ) / (denom : ℚ)) := by
  have hlen : (chordsList n).length ≤ 64 := chordsList_len_le_64_of_le_12 hn
  let e := triMasksEquiv n hlen
  refine ⟨?_, ?_⟩
  · rcases exists_fractionalClique_sum_eq (triMasks n) primalW numer denom hPrimal with
      ⟨w₀, hw₀, hsum₀⟩
    let w : Finset (ℕ × ℕ) → ℚ := fun T =>
      if hT : T ∈ triangulationsFinset n then w₀ (e.symm ⟨T, hT⟩) else 0
    have hw_eval : ∀ i : Fin (triMasks n).size,
        w (decodeMask n (triMasks n)[i.1]) = w₀ i := by
      intro i
      have hmem : decodeMask n (triMasks n)[i.1] ∈ triangulationsFinset n :=
        decodeMask_triMasks_mem hlen i
      simp only [w, hmem, ↓reduceDIte]
      congr 1
      exact e.symm_apply_apply i
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · intro T hT
      rw [ambientTriangulations_eq_triangulationsFinset] at hT
      simp only [w, hT, ↓reduceDIte]
      exact hw₀.1 _
    · intro I hI
      let J : Finset (Fin (triMasks n).size) := familyIdxFinset (n := n) I
      have himg_J : J.image (fun i => decodeMask n (triMasks n)[i.1]) = I :=
        familyIdxFinset_image_eq hlen hI.1
      have hJ_disj : IsMaskPairwiseDisjoint (triMasks n) J := by
        intro u hu v hv hne
        have huI : decodeMask n (triMasks n)[u.1] ∈ I := (Finset.mem_filter.mp hu).2
        have hvI : decodeMask n (triMasks n)[v.1] ∈ I := (Finset.mem_filter.mp hv).2
        have h_ne_T : decodeMask n (triMasks n)[u.1] ≠ decodeMask n (triMasks n)[v.1] :=
          fun heq => hne (decodeMask_triMasks_injective hlen heq)
        have hdisj := hI.2 _ huI _ hvI h_ne_T
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
          triMasks_inter_nonempty_iff hlen u v] at hdisj
        rw [triMasks_getElem!_eq, triMasks_getElem!_eq, beq_iff_eq]
        by_contra hnz
        exact hdisj (bne_iff_ne.mpr hnz)
      rw [← himg_J, Finset.sum_image (fun i _ j _ hij => decodeMask_triMasks_injective hlen hij)]
      simp_rw [hw_eval]
      exact hw₀.2 J hJ_disj
    · rw [ambientTriangulations_eq_triangulationsFinset, sum_triangulationsFinset_eq_fin_sum hlen]
      simp_rw [hw_eval]
      exact hsum₀
  · intro w hw
    let w' : Fin (triMasks n).size → ℚ := fun i => w (decodeMask n (triMasks n)[i.1])
    have hw' : IsMaskFractionalClique (triMasks n) w' := by
      refine ⟨?_, ?_⟩
      · intro i
        apply hw.1
        rw [ambientTriangulations_eq_triangulationsFinset]
        exact decodeMask_triMasks_mem hlen i
      · intro J hJ
        let I : Finset (Finset (ℕ × ℕ)) :=
          J.image (fun i => decodeMask n (triMasks n)[i.1])
        have hI : IsDisjointTriangulationSet n I := by
          refine ⟨?_, ?_⟩
          · intro T hT
            rcases Finset.mem_image.mp hT with ⟨i, _, rfl⟩
            exact (mem_triangulationsFinset_iff n _).mp (decodeMask_triMasks_mem hlen i)
          · intro T hT S hS hTS
            rcases Finset.mem_image.mp hT with ⟨u, hu, rfl⟩
            rcases Finset.mem_image.mp hS with ⟨v, hv, rfl⟩
            have huv : u ≠ v :=
              fun heq => hTS (congrArg (fun i : Fin (triMasks n).size => decodeMask n (triMasks n)[i.1]) heq)
            have hz := hJ u hu v hv huv
            rw [triMasks_getElem!_eq, triMasks_getElem!_eq, beq_iff_eq] at hz
            rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
              triMasks_inter_nonempty_iff hlen u v]
            simp [hz]
        have hsum_eq : (∑ T ∈ I, w T) = ∑ i ∈ J, w' i :=
          Finset.sum_image (fun i _ j _ hij => decodeMask_triMasks_injective hlen hij)
        rw [← hsum_eq]
        exact hw.2 I hI
    rw [ambientTriangulations_eq_triangulationsFinset, sum_triangulationsFinset_eq_fin_sum hlen]
    exact fractionalClique_sum_le_of_dual (triMasks n) dualSets numer denom hDual w' hw'

end KalaiMeagher
