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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer-Scaled Primal and Dual Fractional Clique LP Verifiers

Computable `Bool` verifiers (`decide +kernel`-ready, avoiding `Rat` normalization inside
enumeration loops) and complete soundness theorems over `M = masks.size` vertices represented
by `masks : Array UInt64`:
- `checkDualCover` + `fractionalClique_sum_le_of_dual`: dual cover upper bound
  `(∑ i, w i) ≤ numer / denom` for every `w` satisfying `IsMaskFractionalClique masks w`.
- `checkPrimalClique` + `primalClique_sound` + `exists_fractionalClique_sum_eq`: primal
  fractional clique attainment via fuel-structural branch-and-bound over pairwise-disjoint
  subsets.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KalaiMeagher

/-- A subset `I` of vertices is pairwise mask-disjoint when distinct elements share no set bit. -/
def IsMaskPairwiseDisjoint (masks : Array UInt64) (I : Finset (Fin masks.size)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → (masks[u.1]! &&& masks[v.1]!) == 0

/-- A rational weight vector `w` is a valid fractional clique when nonnegative and at most `1`
on every pairwise mask-disjoint subset `I`. -/
def IsMaskFractionalClique (masks : Array UInt64) (w : Fin masks.size → ℚ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ I : Finset (Fin masks.size), IsMaskPairwiseDisjoint masks I → (∑ i ∈ I, w i) ≤ 1

/-! ### Structural `O(log M)` Array Lookup Tree for LP Verifiers -/

/-- Balanced lookup tree keyed by `0 .. M - 1` for `O(log M)` pure-kernel access. -/
inductive LpIdxTree (α : Type) where
  | empty : LpIdxTree α
  | node : Nat → α → LpIdxTree α → LpIdxTree α → LpIdxTree α

/-- Look up index `i` in `t`, returning `d` if out of range. -/
def LpIdxTree.getD {α : Type} (t : LpIdxTree α) (i : Nat) (d : α) : α :=
  match t with
  | .empty => d
  | .node k v l r =>
    if i < k then l.getD i d
    else if k < i then r.getD i d
    else v

/-- Structurally recursive balanced BST builder over a list slice of length `cnt` from `lo`. -/
def LpIdxTree.buildList {α : Type} : Nat → List α → Nat → Nat → LpIdxTree α × List α
  | 0, xs, _, _ => (.empty, xs)
  | fuel + 1, xs, lo, cnt =>
    if cnt == 0 then
      (.empty, xs)
    else
      let half := cnt / 2
      let (l, xs1) := LpIdxTree.buildList fuel xs lo half
      match xs1 with
      | [] => (.empty, [])
      | v :: xs2 =>
        let (r, xs3) := LpIdxTree.buildList fuel xs2 (lo + half + 1) (cnt - half - 1)
        (.node (lo + half) v l r, xs3)

/-- Build an `LpIdxTree` matching `a` on `0 .. a.size - 1` in `O(M)` steps. -/
def LpIdxTree.ofArray {α : Type} (a : Array α) : LpIdxTree α :=
  (LpIdxTree.buildList a.size a.toList 0 a.size).1

private theorem lp_list_getD_drop {α : Type} (xs : List α) (k j : Nat) (d : α) :
    (xs.drop k).getD j d = xs.getD (k + j) d := by
  induction k generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons _ tl =>
      simp only [List.drop_succ_cons, ih, Nat.succ_add, List.getD_cons_succ]

private theorem LpIdxTree.buildList_spec {α : Type} (fuel : Nat) (xs : List α) (lo cnt : Nat)
    (hfuel : cnt ≤ fuel) (hcnt : cnt ≤ xs.length) :
    (LpIdxTree.buildList fuel xs lo cnt).2 = xs.drop cnt ∧
      ∀ (i : Nat) (d : α),
        (LpIdxTree.buildList fuel xs lo cnt).1.getD i d =
          if lo ≤ i ∧ i < lo + cnt then xs.getD (i - lo) d else d := by
  induction fuel generalizing xs lo cnt with
  | zero =>
    have hc0 : cnt = 0 := by omega
    subst hc0
    simp [LpIdxTree.buildList, LpIdxTree.getD]
  | succ f ih =>
    by_cases hc : cnt = 0
    · subst hc
      simp [LpIdxTree.buildList, LpIdxTree.getD]
    · simp only [LpIdxTree.buildList, beq_iff_eq, hc, ↓reduceIte]
      have h_half_lt : cnt / 2 < cnt := Nat.div_lt_self (Nat.pos_of_ne_zero hc) (by decide)
      have h_half_f : cnt / 2 ≤ f := by omega
      have h_half_le : cnt / 2 ≤ xs.length := by omega
      have ⟨h_drop1, h_get1⟩ := ih xs lo (cnt / 2) h_half_f h_half_le
      rw [h_drop1]
      have h_lt_len : cnt / 2 < xs.length := by omega
      have h_cons : xs.drop (cnt / 2) = xs[cnt / 2]'h_lt_len :: xs.drop (cnt / 2 + 1) :=
        List.drop_eq_getElem_cons h_lt_len
      rw [h_cons]
      dsimp only
      have h_rem_f : cnt - cnt / 2 - 1 ≤ f := by omega
      have h_rem_le : cnt - cnt / 2 - 1 ≤ (xs.drop (cnt / 2 + 1)).length := by
        simp only [List.length_drop]; omega
      have ⟨h_drop2, h_get2⟩ :=
        ih (xs.drop (cnt / 2 + 1)) (lo + cnt / 2 + 1) (cnt - cnt / 2 - 1) h_rem_f h_rem_le
      refine ⟨?_, ?_⟩
      · rw [h_drop2, List.drop_drop]
        congr 1; omega
      · intro i d
        simp only [LpIdxTree.getD]
        by_cases hlt : i < lo + cnt / 2
        · simp only [hlt, ↓reduceIte, h_get1]
          by_cases hlo : lo ≤ i
          · have hc2 : i < lo + cnt := by omega
            simp [hlo, hc2]
          · simp [hlo]
        · simp only [hlt, ↓reduceIte]
          by_cases hgt : lo + cnt / 2 < i
          · simp only [hgt, ↓reduceIte, h_get2]
            by_cases hhi : i < lo + cnt
            · have h1 : lo + cnt / 2 + 1 ≤ i := by omega
              have h2 : i < lo + cnt / 2 + 1 + (cnt - cnt / 2 - 1) := by omega
              have hlo : lo ≤ i := by omega
              simp only [h1, h2, hlo, hhi, and_self, ↓reduceIte, lp_list_getD_drop]
              congr 1; omega
            · have hnot1 : ¬(i < lo + cnt / 2 + 1 + (cnt - cnt / 2 - 1)) := by omega
              simp [hhi, hnot1]
          · simp only [hgt, ↓reduceIte]
            have heq : i = lo + cnt / 2 := by omega
            subst heq
            have hlo : lo ≤ lo + cnt / 2 := by omega
            have hhi : lo + cnt / 2 < lo + cnt := by omega
            have hsub : lo + cnt / 2 - lo = cnt / 2 := by omega
            simp [hlo, hhi, hsub, List.getD_eq_getElem?_getD, h_lt_len]

theorem LpIdxTree.getD_ofArray {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    (LpIdxTree.ofArray a).getD i default = a[i]! := by
  unfold LpIdxTree.ofArray
  have ⟨_, h_get⟩ := LpIdxTree.buildList_spec a.size a.toList 0 a.size (Nat.le_refl _) (by simp)
  rw [h_get]
  by_cases hi : i < a.size
  · simp [hi, List.getD_eq_getElem?_getD]
  · simp [hi]

private theorem list_range_map_sum_eq_fin_sum (M : Nat) {β : Type*} [AddCommMonoid β]
    (f : Nat → β) :
    ((List.range M).map f).sum = ∑ i : Fin M, f i.1 := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Fin.sum_univ_castSucc]
    simp

/-! ### Dual Cover Verifier and Soundness -/

/-- Check that a list of `Nat`s has no duplicates via structural recursion. -/
def checkNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && checkNodupNat xs

/-- Check pairwise mask-disjointness of indices in `C` in `O(|C|)` via running OR accumulator. -/
def checkLpDisjointSet (masksTree : LpIdxTree UInt64) : List Nat → UInt64 → Bool
  | [], _ => true
  | u :: rest, acc =>
    let mu := masksTree.getD u 0
    (acc &&& mu) == 0 && checkLpDisjointSet masksTree rest (acc ||| mu)

/-- Total integer dual weight covering vertex `i`. -/
def dualVertexCover (dualSets : List (Nat × List Nat)) (i : Nat) : Nat :=
  (dualSets.map (fun p => if p.2.contains i then p.1 else 0)).sum

/-- Computable integer-scaled dual cover verifier (`decide +kernel`-ready). -/
def checkDualCover (masks : Array UInt64) (dualSets : List (Nat × List Nat))
    (numer denom : Nat) : Bool :=
  let M := masks.size
  let masksTree := LpIdxTree.ofArray masks
  decide (0 < denom) &&
    dualSets.all (fun p =>
      checkNodupNat p.2 && p.2.all (· < M) && checkLpDisjointSet masksTree p.2 0) &&
    (List.range M).all (fun i => decide (denom ≤ dualVertexCover dualSets i)) &&
    (dualSets.map Prod.fst).sum == numer

private theorem lp_zero64_getLsbD (b : Nat) : (0 : UInt64).toBitVec.getLsbD b = false := by
  have : (0 : UInt64).toBitVec = 0#64 := rfl
  rw [this, BitVec.getLsbD_zero]

private theorem lp_uint64_or_and_eq_zero {a b c : UInt64} (h : ((a ||| b) &&& c) = 0) :
    a &&& c = 0 ∧ b &&& c = 0 := by
  have hbit : ∀ i < 64, ((a ||| b) &&& c).toBitVec.getLsbD i = false := by
    intro i _; rw [h, lp_zero64_getLsbD]
  constructor <;> apply UInt64.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have hi0 := hbit i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_or, BitVec.getLsbD_or] at hi0
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, lp_zero64_getLsbD]
    rcases Bool.eq_false_or_eq_true (a.toBitVec.getLsbD i) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (c.toBitVec.getLsbD i) with hc | hc <;>
      simp_all
  · have hi0 := hbit i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_or, BitVec.getLsbD_or] at hi0
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, lp_zero64_getLsbD]
    rcases Bool.eq_false_or_eq_true (b.toBitVec.getLsbD i) with hb | hb <;>
      rcases Bool.eq_false_or_eq_true (c.toBitVec.getLsbD i) with hc | hc <;>
      simp_all

private theorem checkLpDisjointSet_acc {masksTree : LpIdxTree UInt64} (C : List Nat) :
    ∀ (acc : UInt64),
      checkLpDisjointSet masksTree C acc = true →
      (∀ w ∈ C, acc &&& masksTree.getD w 0 = 0) ∧
      (∀ u ∈ C, ∀ w ∈ C, u ≠ w → masksTree.getD u 0 &&& masksTree.getD w 0 = 0) := by
  induction C with
  | nil =>
    intro _ _
    constructor <;> intro _ h <;> cases h
  | cons a rest ih =>
    intro acc h
    unfold checkLpDisjointSet at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hhead, htail⟩
    have ⟨hacc_rest, hpair_rest⟩ := ih (acc ||| masksTree.getD a 0) htail
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact hhead
      · exact (lp_uint64_or_and_eq_zero (hacc_rest w hwr)).1
    · intro u hu w hw hne
      rcases List.mem_cons.mp hu with rfl | hur
      · rcases List.mem_cons.mp hw with rfl | hwr
        · exact absurd rfl hne
        · exact (lp_uint64_or_and_eq_zero (hacc_rest w hwr)).2
      · rcases List.mem_cons.mp hw with rfl | hwr
        · rw [UInt64.and_comm]
          exact (lp_uint64_or_and_eq_zero (hacc_rest u hur)).2
        · exact hpair_rest u hur w hwr hne

private theorem dual_cover_sum_le {masks : Array UInt64} (L : List (Nat × List Nat))
    (w : Fin masks.size → ℚ) (hw : IsMaskFractionalClique masks w)
    (hL : ∀ p ∈ L, checkLpDisjointSet (LpIdxTree.ofArray masks) p.2 0 = true) :
    (∑ i : Fin masks.size, (dualVertexCover L i.1 : ℚ) * w i) ≤
      ((L.map Prod.fst).sum : ℚ) := by
  induction L with
  | nil =>
    simp [dualVertexCover]
  | cons hd rest ih =>
    rcases hd with ⟨y, C⟩
    have hyC_disj : checkLpDisjointSet (LpIdxTree.ofArray masks) C 0 = true :=
      hL (y, C) List.mem_cons_self
    have hrest_disj : ∀ p ∈ rest, checkLpDisjointSet (LpIdxTree.ofArray masks) p.2 0 = true :=
      fun p hp => hL p (List.mem_cons_of_mem _ hp)
    have hsplit : ∀ i : Fin masks.size,
        (dualVertexCover ((y, C) :: rest) i.1 : ℚ) * w i =
          (y : ℚ) * (if C.contains i.1 = true then w i else 0) +
          (dualVertexCover rest i.1 : ℚ) * w i := by
      intro i
      unfold dualVertexCover
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      by_cases hc : i.1 ∈ C <;> simp [hc, add_mul]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    let IC : Finset (Fin masks.size) := Finset.univ.filter (fun i : Fin masks.size => C.contains i.1 = true)
    have hIC_disj : IsMaskPairwiseDisjoint masks IC := by
      intro u hu v hv hne
      have huC : u.1 ∈ C := List.contains_iff_mem.mp (Finset.mem_filter.mp hu).2
      have hvC : v.1 ∈ C := List.contains_iff_mem.mp (Finset.mem_filter.mp hv).2
      have hval_ne : u.1 ≠ v.1 := fun heq => hne (Fin.ext heq)
      have hzero := (checkLpDisjointSet_acc C 0 hyC_disj).2 u.1 huC v.1 hvC hval_ne
      rw [show (0 : UInt64) = default from rfl, LpIdxTree.getD_ofArray, LpIdxTree.getD_ofArray] at hzero
      exact beq_iff_eq.mpr hzero
    have hIC_le : (∑ i ∈ IC, w i) ≤ 1 := hw.2 IC hIC_disj
    have hy_nonneg : (0 : ℚ) ≤ (y : ℚ) := Nat.cast_nonneg y
    have hterm1 : (y : ℚ) * (∑ i ∈ IC, w i) ≤ (y : ℚ) := by
      calc (y : ℚ) * (∑ i ∈ IC, w i) ≤ (y : ℚ) * 1 := mul_le_mul_of_nonneg_left hIC_le hy_nonneg
        _ = (y : ℚ) := mul_one _
    have hterm2 := ih hrest_disj
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith

/-- Weak LP duality soundness: a verified integer-scaled dual cover bounds every fractional clique. -/
theorem fractionalClique_sum_le_of_dual (masks : Array UInt64)
    (dualSets : List (Nat × List Nat)) (numer denom : Nat)
    (hDual : checkDualCover masks dualSets numer denom = true)
    (w : Fin masks.size → ℚ) (hw : IsMaskFractionalClique masks w) :
    (∑ i : Fin masks.size, w i) ≤ (numer : ℚ) / (denom : ℚ) := by
  unfold checkDualCover at hDual
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hDual
  rcases hDual with ⟨⟨⟨hdenom_pos, hsets⟩, hcov⟩, hsum_y⟩
  have hdenom_q_pos : (0 : ℚ) < (denom : ℚ) := Nat.cast_pos.mpr hdenom_pos
  have hpointwise : ∀ i ∈ (Finset.univ : Finset (Fin masks.size)),
      (denom : ℚ) * w i ≤ (dualVertexCover dualSets i.1 : ℚ) * w i := by
    intro i _
    have hcov_i : (denom : ℚ) ≤ (dualVertexCover dualSets i.1 : ℚ) :=
      Nat.cast_le.mpr (hcov i.1 (List.mem_range.mpr i.2))
    exact mul_le_mul_of_nonneg_right hcov_i (hw.1 i)
  have hmul_le : (denom : ℚ) * (∑ i : Fin masks.size, w i) ≤ (numer : ℚ) := by
    calc (denom : ℚ) * (∑ i : Fin masks.size, w i)
        = ∑ i : Fin masks.size, (denom : ℚ) * w i := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin masks.size, (dualVertexCover dualSets i.1 : ℚ) * w i :=
          Finset.sum_le_sum hpointwise
      _ ≤ ((dualSets.map Prod.fst).sum : ℚ) :=
          dual_cover_sum_le dualSets w hw (fun p hp => (hsets p hp).2)
      _ = (numer : ℚ) := by rw [hsum_y]
  rw [le_div_iff₀ hdenom_q_pos]
  linarith

/-! ### Primal Branch-and-Bound Verifier and Soundness -/

/-- Remaining weight sum of candidate triples `(u, mask_u, w_u)`. -/
def lpRemWeightSum (cands : List (Nat × UInt64 × Nat)) : Nat :=
  (cands.map (fun x => x.2.2)).sum

/-- Fuel-structural branch-and-bound maximum weight over pairwise mask-disjoint subsets. -/
def bnbDisjointFuel : Nat → List (Nat × UInt64 × Nat) → Nat → Nat → Nat
  | 0, _, cur, best => Nat.max cur best
  | _ + 1, [], cur, best => Nat.max cur best
  | fuel + 1, (_, mu, wu) :: rest, cur, best =>
    if cur + wu + lpRemWeightSum rest ≤ best then
      best
    else
      let filt := rest.filter (fun x => (mu &&& x.2.1) == 0)
      let best1 := bnbDisjointFuel fuel filt (cur + wu) best
      bnbDisjointFuel fuel rest cur best1

/-- Maximum total `primalW`-weight of any pairwise mask-disjoint subset of `0 .. masks.size - 1`. -/
def maxDisjointWeight (masks : Array UInt64) (primalW : Array Nat) : Nat :=
  let M := masks.size
  let masksTree := LpIdxTree.ofArray masks
  let wTree := LpIdxTree.ofArray primalW
  let cands := (List.range M).filterMap fun u =>
    let wu := wTree.getD u 0
    if wu == 0 then none else some (u, masksTree.getD u 0, wu)
  bnbDisjointFuel cands.length cands 0 0

/-- Computable integer-scaled primal fractional-clique verifier (`decide +kernel`-ready). -/
def checkPrimalClique (masks : Array UInt64) (primalW : Array Nat)
    (numer denom : Nat) : Bool :=
  primalW.size == masks.size &&
    decide (0 < denom) &&
    primalW.toList.sum == numer &&
    decide (maxDisjointWeight masks primalW ≤ denom)

private theorem bnbDisjointFuel_ge_best (fuel : Nat) (cands : List (Nat × UInt64 × Nat))
    (cur best : Nat) :
    best ≤ bnbDisjointFuel fuel cands cur best := by
  induction fuel generalizing cands cur best with
  | zero =>
    unfold bnbDisjointFuel; exact Nat.le_max_right cur best
  | succ f ih =>
    cases cands with
    | nil =>
      unfold bnbDisjointFuel; exact Nat.le_max_right cur best
    | cons hd rest =>
      rcases hd with ⟨_, mu, wu⟩
      unfold bnbDisjointFuel
      split
      · exact Nat.le_refl best
      · exact Nat.le_trans (ih _ _ _) (ih _ _ _)

private theorem lpRemWeightSum_sublist {s l : List (Nat × UInt64 × Nat)} (h : s.Sublist l) :
    lpRemWeightSum s ≤ lpRemWeightSum l := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons a _ ih =>
    unfold lpRemWeightSum at ih ⊢
    simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih =>
    unfold lpRemWeightSum at ih ⊢
    simp only [List.map_cons, List.sum_cons]; omega

private theorem sublist_filter_of_all {α : Type} (p : α → Bool) {s l : List α}
    (h : s.Sublist l) (hall : ∀ y ∈ s, p y = true) :
    s.Sublist (l.filter p) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih =>
    rw [List.filter_cons]
    have hsub := ih hall
    split
    · exact List.Sublist.cons a hsub
    · exact hsub
  | cons_cons a _ ih =>
    rw [List.filter_cons]
    have ha : p a = true := hall a List.mem_cons_self
    simp only [ha, ↓reduceIte]
    exact List.Sublist.cons_cons a (ih (fun y hy => hall y (List.mem_cons_of_mem a hy)))

private theorem bnbDisjointFuel_sound (fuel : Nat) (sub cands : List (Nat × UInt64 × Nat))
    (cur best : Nat) (hfuel : cands.length ≤ fuel) (hsub : sub.Sublist cands)
    (hpair : List.Pairwise (fun a b => ((a.2.1 &&& b.2.1) == 0) = true) sub) :
    cur + lpRemWeightSum sub ≤ bnbDisjointFuel fuel cands cur best := by
  induction fuel generalizing sub cands cur best with
  | zero =>
    have hc_nil : cands = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc_nil
    have hs_nil : sub = [] := List.sublist_nil.mp hsub
    subst hs_nil
    simp [bnbDisjointFuel, lpRemWeightSum]
  | succ f ih =>
    cases cands with
    | nil =>
      have hs_nil : sub = [] := List.sublist_nil.mp hsub
      subst hs_nil
      simp [bnbDisjointFuel, lpRemWeightSum]
    | cons hd rest =>
      rcases hd with ⟨_, mu, wu⟩
      have hrest_f : rest.length ≤ f := by simp at hfuel; omega
      unfold bnbDisjointFuel
      by_cases hprune : cur + wu + lpRemWeightSum rest ≤ best
      · simp only [hprune, ↓reduceIte]
        have hle_sum := lpRemWeightSum_sublist hsub
        unfold lpRemWeightSum at hprune hle_sum ⊢
        simp only [List.map_cons, List.sum_cons] at hle_sum
        omega
      · simp only [hprune, ↓reduceIte]
        cases hsub with
        | cons _ hsub_rest =>
          exact ih sub rest cur _ hrest_f hsub_rest hpair
        | cons_cons _ hsub_rest =>
          rw [List.pairwise_cons] at hpair
          rcases hpair with ⟨hall_mu, hpair'⟩
          let filt := rest.filter (fun x => (mu &&& x.2.1) == 0)
          have hfilt_f : filt.length ≤ f := Nat.le_trans (List.length_filter_le _ _) hrest_f
          have hsub_filt := sublist_filter_of_all (fun x => (mu &&& x.2.1) == 0) hsub_rest hall_mu
          have h1 := ih _ filt (cur + wu) best hfilt_f hsub_filt hpair'
          have h2 := bnbDisjointFuel_ge_best f rest cur (bnbDisjointFuel f filt (cur + wu) best)
          dsimp only [filt] at h1 h2
          unfold lpRemWeightSum at h1 ⊢
          simp only [List.map_cons, List.sum_cons]
          omega

private theorem filterMap_cand_nodup_spec (masks : Array UInt64) (primalW : Array Nat)
    (xs : List Nat) (hnodup : xs.Nodup) :
    let masksTree := LpIdxTree.ofArray masks
    let wTree := LpIdxTree.ofArray primalW
    let cands := xs.filterMap fun u =>
      let wu := wTree.getD u 0
      if wu == 0 then none else some (u, masksTree.getD u 0, wu)
    List.Pairwise (fun a b => a.1 ≠ b.1) cands ∧
      ∀ x ∈ cands, x.1 ∈ xs ∧ x.2.1 = masks[x.1]! ∧ x.2.2 = primalW[x.1]! := by
  induction xs with
  | nil => simp
  | cons u rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hu_not_mem, hnodup_rest⟩
    have ⟨hpair_rest, hmem_rest⟩ := ih hnodup_rest
    simp only [List.filterMap_cons]
    by_cases hwu : (LpIdxTree.ofArray primalW).getD u 0 == 0
    · simp only [hwu, ↓reduceIte]
      exact ⟨hpair_rest, fun x hx =>
        let ⟨h1, h2, h3⟩ := hmem_rest x hx
        ⟨List.mem_cons_of_mem u h1, h2, h3⟩⟩
    · simp only [hwu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨List.Pairwise.cons ?_ hpair_rest, ?_⟩
      · intro y hy heq
        have hy_in := (hmem_rest y hy).1
        rw [← heq] at hy_in
        exact hu_not_mem hy_in
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · refine ⟨List.mem_cons_self, ?_, ?_⟩
          · exact LpIdxTree.getD_ofArray masks u
          · exact LpIdxTree.getD_ofArray primalW u
        · rcases hmem_rest x hxr with ⟨h1, h2, h3⟩
          exact ⟨List.mem_cons_of_mem u h1, h2, h3⟩

private theorem filter_cand_weight_eq_sum (masks : Array UInt64) (primalW : Array Nat)
    (S : Finset Nat) (xs : List Nat) :
    let masksTree := LpIdxTree.ofArray masks
    let wTree := LpIdxTree.ofArray primalW
    let cands := xs.filterMap fun u =>
      let wu := wTree.getD u 0
      if wu == 0 then none else some (u, masksTree.getD u 0, wu)
    lpRemWeightSum (cands.filter (fun x => decide (x.1 ∈ S))) =
      (xs.map (fun u => if u ∈ S then primalW[u]! else 0)).sum := by
  induction xs with
  | nil => simp [lpRemWeightSum]
  | cons u rest ih =>
    have hwu_eq : (LpIdxTree.ofArray primalW).getD u 0 = primalW[u]! :=
      LpIdxTree.getD_ofArray primalW u
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases hzero : (LpIdxTree.ofArray primalW).getD u 0 == 0
    · simp only [hzero, ↓reduceIte]
      have hpu0 : primalW[u]! = 0 := by rw [← hwu_eq]; exact beq_iff_eq.mp hzero
      rw [hpu0, ite_self, Nat.zero_add]
      exact ih
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      by_cases huS : u ∈ S
      · simp only [huS, decide_true, ↓reduceIte, lpRemWeightSum, List.map_cons,
          List.sum_cons, hwu_eq]
        unfold lpRemWeightSum at ih
        dsimp only at ih
        rw [ih]
      · simp only [huS, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih

private theorem maxDisjointWeight_ge_finset_sum (masks : Array UInt64) (primalW : Array Nat)
    (I : Finset (Fin masks.size)) (hDisj : IsMaskPairwiseDisjoint masks I) :
    (∑ i ∈ I, primalW[i.1]!) ≤ maxDisjointWeight masks primalW := by
  unfold maxDisjointWeight
  let M := masks.size
  let masksTree := LpIdxTree.ofArray masks
  let wTree := LpIdxTree.ofArray primalW
  let cands := (List.range M).filterMap fun u =>
    let wu := wTree.getD u 0
    if wu == 0 then none else some (u, masksTree.getD u 0, wu)
  let S : Finset Nat := I.image Fin.val
  let sub := cands.filter (fun x => decide (x.1 ∈ S))
  have hsub : sub.Sublist cands := List.filter_sublist
  have ⟨hpair_ne, hcands_spec⟩ :=
    filterMap_cand_nodup_spec masks primalW (List.range M) List.nodup_range
  have hpair_sub_ne : List.Pairwise (fun a b => a.1 ≠ b.1) sub := hpair_ne.sublist hsub
  have hpair_disj : List.Pairwise (fun a b => ((a.2.1 &&& b.2.1) == 0) = true) sub := by
    rw [List.pairwise_iff_forall_sublist] at hpair_sub_ne ⊢
    intro a b hab
    have hne : a.1 ≠ b.1 := hpair_sub_ne hab
    have ha_mem : a ∈ sub := hab.subset (by simp)
    have hb_mem : b ∈ sub := hab.subset (by simp)
    have ha_S : a.1 ∈ S := of_decide_eq_true (List.mem_filter.mp ha_mem).2
    have hb_S : b.1 ∈ S := of_decide_eq_true (List.mem_filter.mp hb_mem).2
    rcases Finset.mem_image.mp ha_S with ⟨ua, hua_I, hua_eq⟩
    rcases Finset.mem_image.mp hb_S with ⟨ub, hub_I, hub_eq⟩
    have hu_ne : ua ≠ ub := fun heq => hne (by rw [← hua_eq, ← hub_eq, heq])
    have ⟨_, ha_m, _⟩ := hcands_spec a (List.mem_filter.mp ha_mem).1
    have ⟨_, hb_m, _⟩ := hcands_spec b (List.mem_filter.mp hb_mem).1
    rw [ha_m, hb_m, ← hua_eq, ← hub_eq]
    exact hDisj ua hua_I ub hub_I hu_ne
  have hbnb := bnbDisjointFuel_sound cands.length sub cands 0 0 (Nat.le_refl _) hsub hpair_disj
  rw [Nat.zero_add] at hbnb
  have hsum_eq : lpRemWeightSum sub = ∑ i ∈ I, primalW[i.1]! := by
    rw [filter_cand_weight_eq_sum masks primalW S (List.range M),
      list_range_map_sum_eq_fin_sum M]
    have h_iff : ∀ i : Fin M, (i.1 ∈ S) ↔ (i ∈ I) := by
      intro i
      simp only [S, Finset.mem_image]
      exact ⟨fun ⟨j, hj, hjeq⟩ => Fin.ext hjeq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    simp_rw [h_iff]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [← hsum_eq]
  exact hbnb

/-- Explicit primal fractional-clique soundness: `fun i => (primalW[i.1]! : ℚ) / (denom : ℚ)`
is a valid fractional clique attaining total weight `(numer : ℚ) / (denom : ℚ)`. -/
theorem primalClique_sound (masks : Array UInt64) (primalW : Array Nat)
    (numer denom : Nat) (hPrimal : checkPrimalClique masks primalW numer denom = true) :
    IsMaskFractionalClique masks (fun i => (primalW[i.1]! : ℚ) / (denom : ℚ)) ∧
      (∑ i : Fin masks.size, ((primalW[i.1]! : ℚ) / (denom : ℚ))) = (numer : ℚ) / (denom : ℚ) := by
  unfold checkPrimalClique at hPrimal
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPrimal
  rcases hPrimal with ⟨⟨⟨hsize, hdenom_pos⟩, hsum_w⟩, hmax_le⟩
  have hdenom_q_pos : (0 : ℚ) < (denom : ℚ) := Nat.cast_pos.mpr hdenom_pos
  have hdenom_q_nonneg : (0 : ℚ) ≤ (denom : ℚ) := le_of_lt hdenom_q_pos
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) hdenom_q_nonneg
  · intro I hDisj
    have hnat_le : (∑ i ∈ I, primalW[i.1]!) ≤ denom :=
      Nat.le_trans (maxDisjointWeight_ge_finset_sum masks primalW I hDisj) hmax_le
    have hq_le : (∑ i ∈ I, (primalW[i.1]! : ℚ)) ≤ (denom : ℚ) := by
      exact_mod_cast hnat_le
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [div_le_iff₀ hdenom_q_pos]
    linarith
  · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    have hmap_eq : (List.range masks.size).map (fun u => primalW[u]!) = primalW.toList := by
      apply List.ext_getElem
      · simp [hsize]
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range]
        have hj_sz : j < primalW.size := by simpa using hj2
        rw [getElem!_pos primalW j hj_sz]
        rfl
    have hfin_nat : (∑ i : Fin masks.size, primalW[i.1]!) = numer := by
      rw [← list_range_map_sum_eq_fin_sum masks.size (fun u => primalW[u]!), hmap_eq, hsum_w]
    have hfin_q : (∑ i : Fin masks.size, (primalW[i.1]! : ℚ)) = (numer : ℚ) := by
      exact_mod_cast hfin_nat
    rw [hfin_q]

/-- Existential primal fractional-clique attainment soundness for `checkPrimalClique`. -/
theorem exists_fractionalClique_sum_eq (masks : Array UInt64) (primalW : Array Nat)
    (numer denom : Nat) (hPrimal : checkPrimalClique masks primalW numer denom = true) :
    ∃ w : Fin masks.size → ℚ,
      IsMaskFractionalClique masks w ∧ (∑ i : Fin masks.size, w i) = (numer : ℚ) / (denom : ℚ) :=
  ⟨fun i => (primalW[i.1]! : ℚ) / (denom : ℚ), primalClique_sound masks primalW numer denom hPrimal⟩

/-! ### Pentagon (`n = 5`, `M = 5`, `ω_f = 5 / 2`) Kernel Smoke Tests -/

private def lpSmokeMasks5 : Array UInt64 := #[5, 10, 20, 9, 18]

private def lpSmokePrimal5 : Array Nat := #[1, 1, 1, 1, 1]

private def lpSmokeDual5 : List (Nat × List Nat) :=
  [(1, [0, 1]), (1, [1, 2]), (1, [2, 3]), (1, [3, 4]), (1, [4, 0])]

private theorem smoke_primal5_cert :
    checkPrimalClique lpSmokeMasks5 lpSmokePrimal5 5 2 = true := by
  decide +kernel

private theorem smoke_dual5_cert :
    checkDualCover lpSmokeMasks5 lpSmokeDual5 5 2 = true := by
  decide +kernel

private theorem smoke_omega_f5_attained :
    ∃ w : Fin lpSmokeMasks5.size → ℚ,
      IsMaskFractionalClique lpSmokeMasks5 w ∧ (∑ i : Fin lpSmokeMasks5.size, w i) = (5 : ℚ) / (2 : ℚ) :=
  exists_fractionalClique_sum_eq lpSmokeMasks5 lpSmokePrimal5 5 2 smoke_primal5_cert

private theorem smoke_omega_f5_le (w : Fin lpSmokeMasks5.size → ℚ)
    (hw : IsMaskFractionalClique lpSmokeMasks5 w) :
    (∑ i : Fin lpSmokeMasks5.size, w i) ≤ (5 : ℚ) / (2 : ℚ) :=
  fractionalClique_sum_le_of_dual lpSmokeMasks5 lpSmokeDual5 5 2 smoke_dual5_cert w hw


end KalaiMeagher
