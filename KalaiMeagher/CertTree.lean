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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Static Dihedral-Peeled Certificate Trees for EKR and Hilton-Milner Bounds

Computable `Bool` verifiers (`decide +kernel`-ready) and complete soundness theorems over
`M = masks.size` vertices represented by `masks : Array UInt64`, supporting:
- Erdős-Ko-Rado cardinality bounds (`ekrCert_card_le`) and ear-star equality characterization
  (`ekrCert_eq_target_imp_earStar`) via orbit-peeled coloring/branching trees.
- Hilton-Milner non-star family upper bounds (`hmCert_card_le`) supporting leaf rejection,
  explicit `commonChord` elimination splits, `candDisjointMask` unavoidable-chord pruning,
  and greedy color-class bounds.

All recursive tree builders, lookups, merges, and color-class checks use pure structural
recursion (`O(log M)` balanced tree lookups, `O(|cls|)` running-OR disjointness checks,
and linear sorted merge coverage) for fast Lean kernel reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KalaiMeagher

/-- Static certificate tree node for EKR cardinality and ear-star equality characterization. -/
inductive StaticNode where
  | leaf (earBit? : Option Nat)
  | branchPrune (colorBound : Nat) (colorClasses : List (List Nat))
      (branches : List (Nat × StaticNode))
  deriving Repr

/-- One symmetry-orbit stage in an EKR static peeling certificate. -/
structure OrbitStage where
  rep : Nat
  orbitMembers : List Nat
  rootTree : StaticNode
  deriving Repr

/-- Static certificate tree node for Hilton-Milner non-star upper bounds. -/
inductive HmNode where
  | leaf
  | commonChord (cBit : Nat) (branches : List (Nat × HmNode))
  | chordPrune (branches : List (Nat × HmNode))
  | branchPrune (colorBound : Nat) (colorClasses : List (List Nat))
      (branches : List (Nat × HmNode))
  deriving Repr

/-- One symmetry-orbit stage in a Hilton-Milner static peeling certificate. -/
structure HmOrbitStage where
  rep : Nat
  orbitMembers : List Nat
  rootTree : HmNode
  deriving Repr

instance instCommutativeUInt64And : Std.Commutative (fun a b : UInt64 => a &&& b) :=
  ⟨UInt64.and_comm⟩

instance instAssociativeUInt64And : Std.Associative (fun a b : UInt64 => a &&& b) :=
  ⟨UInt64.and_assoc⟩

instance instHShiftRightUInt64Nat : HShiftRight UInt64 Nat UInt64 where
  hShiftRight x n := x >>> n.toUInt64

/-! ### Structural `O(log M)` Balanced Lookup Tree -/

/-- Balanced binary search tree keyed by `0 .. M - 1` for `O(log M)` pure-kernel lookups. -/
inductive IdxTree (α : Type) where
  | empty : IdxTree α
  | node : Nat → α → IdxTree α → IdxTree α → IdxTree α

/-- Look up index `i` in `t`, returning `d` if out of range. -/
def IdxTree.getD {α : Type} (t : IdxTree α) (i : Nat) (d : α) : α :=
  match t with
  | .empty => d
  | .node k v l r =>
    if i < k then l.getD i d
    else if k < i then r.getD i d
    else v

/-- Update key `i` in `t` if present. -/
def IdxTree.set {α : Type} (t : IdxTree α) (i : Nat) (val : α) : IdxTree α :=
  match t with
  | .empty => .empty
  | .node k v l r =>
    if i < k then .node k v (l.set i val) r
    else if k < i then .node k v l (r.set i val)
    else .node k val l r

/-- Structurally recursive balanced BST builder over a list slice of length `cnt` from `lo`. -/
def IdxTree.buildList {α : Type} : Nat → List α → Nat → Nat → IdxTree α × List α
  | 0, xs, _, _ => (.empty, xs)
  | fuel + 1, xs, lo, cnt =>
    if cnt == 0 then
      (.empty, xs)
    else
      let half := cnt / 2
      let (l, xs1) := IdxTree.buildList fuel xs lo half
      match xs1 with
      | [] => (.empty, [])
      | v :: xs2 =>
        let (r, xs3) := IdxTree.buildList fuel xs2 (lo + half + 1) (cnt - half - 1)
        (.node (lo + half) v l r, xs3)

/-- Build an `IdxTree` matching `a` on `0 .. a.size - 1` in `O(M)` steps. -/
def IdxTree.ofArray {α : Type} (a : Array α) : IdxTree α :=
  (IdxTree.buildList a.size a.toList 0 a.size).1

/-- Structurally recursive constant `false` tree on keys `lo .. lo + cnt - 1`. -/
def IdxTree.falseTree : Nat → Nat → Nat → IdxTree Bool
  | 0, _, _ => .empty
  | fuel + 1, lo, cnt =>
    if cnt == 0 then
      .empty
    else
      let half := cnt / 2
      .node (lo + half) false
        (IdxTree.falseTree fuel lo half)
        (IdxTree.falseTree fuel (lo + half + 1) (cnt - half - 1))

private theorem list_getD_drop {α : Type} (xs : List α) (k j : Nat) (d : α) :
    (xs.drop k).getD j d = xs.getD (k + j) d := by
  induction k generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons _ tl =>
      simp only [List.drop_succ_cons, ih, Nat.succ_add, List.getD_cons_succ]

private theorem IdxTree.buildList_spec {α : Type} (fuel : Nat) (xs : List α) (lo cnt : Nat)
    (hfuel : cnt ≤ fuel) (hcnt : cnt ≤ xs.length) :
    (IdxTree.buildList fuel xs lo cnt).2 = xs.drop cnt ∧
      ∀ (i : Nat) (d : α),
        (IdxTree.buildList fuel xs lo cnt).1.getD i d =
          if lo ≤ i ∧ i < lo + cnt then xs.getD (i - lo) d else d := by
  induction fuel generalizing xs lo cnt with
  | zero =>
    have hc0 : cnt = 0 := by omega
    subst hc0
    simp [IdxTree.buildList, IdxTree.getD]
  | succ f ih =>
    by_cases hc : cnt = 0
    · subst hc
      simp [IdxTree.buildList, IdxTree.getD]
    · simp only [IdxTree.buildList, beq_iff_eq, hc, ↓reduceIte]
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
        simp only [IdxTree.getD]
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
              simp only [h1, h2, hlo, hhi, and_self, ↓reduceIte, list_getD_drop]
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

theorem IdxTree.getD_ofArray {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    (IdxTree.ofArray a).getD i default = a[i]! := by
  unfold IdxTree.ofArray
  have ⟨_, h_get⟩ := IdxTree.buildList_spec a.size a.toList 0 a.size (Nat.le_refl _) (by simp)
  rw [h_get]
  by_cases hi : i < a.size
  · simp [hi, List.getD_eq_getElem?_getD]
  · simp [hi]

private theorem IdxTree.getD_falseTree (fuel lo cnt i : Nat) :
    (IdxTree.falseTree fuel lo cnt).getD i false = false := by
  induction fuel generalizing lo cnt with
  | zero => simp [IdxTree.falseTree, IdxTree.getD]
  | succ f ih =>
    simp only [IdxTree.falseTree]
    split
    · simp [IdxTree.getD]
    · simp only [IdxTree.getD]
      split
      · exact ih lo (cnt / 2)
      · split
        · exact ih (lo + cnt / 2 + 1) (cnt - cnt / 2 - 1)
        · rfl

private theorem IdxTree.getD_set_true_imp (t : IdxTree Bool) (x y : Nat)
    (h : (t.set x true).getD y false = true) :
    y = x ∨ t.getD y false = true := by
  induction t with
  | empty => simp [IdxTree.set, IdxTree.getD] at h
  | node k v l r ihl ihr =>
    simp only [IdxTree.set] at h
    by_cases hxk : x < k
    · simp only [hxk, ↓reduceIte, IdxTree.getD] at h ⊢
      by_cases hyk : y < k
      · simp only [hyk, ↓reduceIte] at h ⊢; exact ihl h
      · simp only [hyk, ↓reduceIte] at h ⊢; exact Or.inr h
    · simp only [hxk, ↓reduceIte] at h
      by_cases hkx : k < x
      · simp only [hkx, ↓reduceIte, IdxTree.getD] at h ⊢
        by_cases hyk : y < k
        · simp only [hyk, ↓reduceIte] at h ⊢; exact Or.inr h
        · simp only [hyk, ↓reduceIte] at h ⊢
          by_cases hky : k < y
          · simp only [hky, ↓reduceIte] at h ⊢; exact ihr h
          · simp only [hky, ↓reduceIte] at h ⊢; exact Or.inr h
      · simp only [hkx, ↓reduceIte, IdxTree.getD] at h ⊢
        by_cases hyk : y < k
        · simp only [hyk, ↓reduceIte] at h ⊢; exact Or.inr h
        · simp only [hyk, ↓reduceIte] at h ⊢
          by_cases hky : k < y
          · simp only [hky, ↓reduceIte] at h ⊢; exact Or.inr h
          · exact Or.inl (by omega)

private theorem IdxTree.foldl_set_true_imp (xs : List Nat) (t : IdxTree Bool) (y : Nat)
    (h : (xs.foldl (fun acc x => acc.set x true) t).getD y false = true) :
    y ∈ xs ∨ t.getD y false = true := by
  induction xs generalizing t with
  | nil => exact Or.inr h
  | cons a rest ih =>
    rcases ih (t.set a true) h with hy | hset
    · exact Or.inl (List.mem_cons_of_mem a hy)
    · rcases IdxTree.getD_set_true_imp t a y hset with rfl | ht
      · exact Or.inl List.mem_cons_self
      · exact Or.inr ht

/-! ### Fuel-Structural Merge-Sort & Linear Sorted-Subset Helpers -/

/-- Fuel-structural merge of two sorted `Nat` lists (zero `WellFounded.fix`). -/
def mergeSortedFuel : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeSortedFuel fuel xs (y :: ys)
    else y :: mergeSortedFuel fuel (x :: xs) ys

/-- Merge two sorted `Nat` lists. -/
def mergeSorted (xs ys : List Nat) : List Nat :=
  mergeSortedFuel (xs.length + ys.length) xs ys

/-- Pairwise adjacent merge pass. -/
def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeSorted a b :: mergePairs rest

/-- Multi-way merge of sorted lists using structural fuel. -/
def mergeAll : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [a] => a
  | 0, a :: rest => rest.foldl mergeSorted a
  | fuel + 1, xss => mergeAll fuel (mergePairs xss)

/-- Merge-sort a `List Nat` in `O(k log k)` steps via structural recursion. -/
def mergeSortNat (xs : List Nat) : List Nat :=
  mergeAll xs.length (xs.map (· :: []))

/-- Fuel-structural linear subset check `A ⊆ B` for sorted lists `A, B`. -/
def isSubsetSortedFuel : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | _ + 1, _ :: _, [] => false
  | fuel + 1, a :: as, b :: bs =>
    if a == b then isSubsetSortedFuel fuel as (b :: bs)
    else if b < a then isSubsetSortedFuel fuel (a :: as) bs
    else false

/-- Linear-time subset check `A ⊆ B` for sorted lists `A, B`. -/
def isSubsetSorted (xs ys : List Nat) : Bool :=
  isSubsetSortedFuel (xs.length + ys.length) xs ys

private theorem mem_mergeSortedFuel_iff (fuel : Nat) (l1 l2 : List Nat) (z : Nat) :
    z ∈ mergeSortedFuel fuel l1 l2 ↔ z ∈ l1 ∨ z ∈ l2 := by
  induction fuel generalizing l1 l2 with
  | zero => simp [mergeSortedFuel]
  | succ f ih =>
    cases l1 with
    | nil => simp [mergeSortedFuel]
    | cons x xs =>
      cases l2 with
      | nil => simp [mergeSortedFuel]
      | cons y ys =>
        simp only [mergeSortedFuel]
        by_cases hxy : x ≤ y
        · simp only [hxy, ↓reduceIte, List.mem_cons, ih xs (y :: ys)]
          tauto
        · simp only [hxy, ↓reduceIte, List.mem_cons, ih (x :: xs) ys]
          tauto

private theorem mem_mergeSorted_iff (l1 l2 : List Nat) (z : Nat) :
    z ∈ mergeSorted l1 l2 ↔ z ∈ l1 ∨ z ∈ l2 :=
  mem_mergeSortedFuel_iff (l1.length + l2.length) l1 l2 z

private theorem mem_foldl_mergeSorted_iff (xss : List (List Nat)) (acc : List Nat) (z : Nat) :
    z ∈ xss.foldl mergeSorted acc ↔ z ∈ acc ∨ ∃ cls ∈ xss, z ∈ cls := by
  induction xss generalizing acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, ih (mergeSorted acc c), mem_mergeSorted_iff, List.mem_cons,
      exists_eq_or_imp]
    tauto

private theorem mem_mergePairs_iff (xss : List (List Nat)) (z : Nat) :
    (∃ cls ∈ mergePairs xss, z ∈ cls) ↔ (∃ orig ∈ xss, z ∈ orig) := by
  match xss with
  | [] => simp [mergePairs]
  | [a] => simp [mergePairs]
  | a :: b :: rest =>
    simp only [mergePairs, List.mem_cons, exists_eq_or_imp, mem_mergeSorted_iff,
      mem_mergePairs_iff rest z]
    tauto

private theorem mem_mergeAll_iff (fuel : Nat) (xss : List (List Nat)) (z : Nat) :
    z ∈ mergeAll fuel xss ↔ ∃ cls ∈ xss, z ∈ cls := by
  induction fuel generalizing xss with
  | zero =>
    match xss with
    | [] => simp [mergeAll]
    | [a] => simp [mergeAll]
    | a :: b :: rest =>
      simp only [mergeAll, mem_foldl_mergeSorted_iff, List.mem_cons, exists_eq_or_imp]
  | succ f ih =>
    match xss with
    | [] => simp [mergeAll]
    | [a] => simp [mergeAll]
    | a :: b :: rest =>
      simp only [mergeAll, ih (mergePairs (a :: b :: rest)), mem_mergePairs_iff]

private theorem mem_mergeSortNat_iff (xs : List Nat) (z : Nat) :
    z ∈ mergeSortNat xs ↔ z ∈ xs := by
  simp [mergeSortNat, mem_mergeAll_iff]

private theorem mem_of_isSubsetSortedFuel : ∀ (fuel : Nat) (A B : List Nat),
    isSubsetSortedFuel fuel A B = true → ∀ {x : Nat}, x ∈ A → x ∈ B
  | _, [], _, _, _, hx => by cases hx
  | 0, _ :: _, _, h, _, _ => by simp [isSubsetSortedFuel] at h
  | _ + 1, _ :: _, [], h, _, _ => by simp [isSubsetSortedFuel] at h
  | fuel + 1, a :: as, b :: bs, h, x, hx => by
    simp only [isSubsetSortedFuel] at h
    by_cases hab : a == b
    · simp only [hab, ↓reduceIte] at h
      have ha_eq : a = b := beq_iff_eq.mp hab
      rcases List.mem_cons.mp hx with rfl | hx_as
      · rw [ha_eq]; exact List.mem_cons_self
      · exact mem_of_isSubsetSortedFuel fuel as (b :: bs) h hx_as
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : b < a
      · simp only [hlt, ↓reduceIte] at h
        exact List.mem_cons_of_mem b (mem_of_isSubsetSortedFuel fuel (a :: as) bs h hx)
      · simp only [hlt, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true

/-! ### Bitwise UInt64 Helpers -/

/-- All-ones 64-bit mask. -/
abbrev allOnes64 : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- Disjoint-chord accumulator OR-ing `~~~masks[u]!` over `u ∈ cand`. -/
def candDisjointMask (masks : Array UInt64) (cand : List Nat) : UInt64 :=
  cand.foldl (fun acc u => acc ||| ~~~masks[u]!) 0

/-- Fast lookup version of `candDisjointMask` over a prebuilt `IdxTree UInt64`. -/
def candDisjointMaskFast (masksTree : IdxTree UInt64) (cand : List Nat) : UInt64 :=
  cand.foldl (fun acc u => acc ||| ~~~(masksTree.getD u 0)) 0

private theorem candDisjointMaskFast_eq (masks : Array UInt64) (cand : List Nat) :
    candDisjointMaskFast (IdxTree.ofArray masks) cand = candDisjointMask masks cand := by
  unfold candDisjointMaskFast candDisjointMask
  congr 1
  funext acc u
  rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray]

private theorem zero64_getLsbD (b : Nat) : (0 : UInt64).toBitVec.getLsbD b = false := by
  have : (0 : UInt64).toBitVec = 0#64 := rfl
  rw [this, BitVec.getLsbD_zero]

private theorem uint64_bit_eq_getLsbD (x : UInt64) (b : Nat) (hb : b < 64) :
    (((x >>> b) &&& 1) == 1) = x.toBitVec.getLsbD b := by
  have hshift : (x >>> b) = x >>> b.toUInt64 := rfl
  rw [hshift]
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

private theorem uint64_ne_zero_iff_exists_bit (x : UInt64) :
    (x != 0) = true ↔ ∃ (b : Nat), b < 64 ∧ (((x >>> b) &&& 1) == 1) = true := by
  constructor
  · intro hx
    have hne : x ≠ 0 := by simpa using hx
    by_contra h_none
    simp only [not_exists, not_and] at h_none
    apply hne
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hbf : (((x >>> b) &&& 1) == 1) = false := Bool.eq_false_iff.mpr (h_none b hb)
    rw [uint64_bit_eq_getLsbD x b hb] at hbf
    simpa using hbf
  · rintro ⟨b, hb, hbit⟩
    rw [uint64_bit_eq_getLsbD x b hb] at hbit
    suffices hne : x ≠ 0 by simpa using hne
    intro hzero
    subst hzero
    rw [zero64_getLsbD] at hbit
    exact absurd hbit Bool.false_ne_true

private theorem allOnes64_getLsbD (b : Nat) (hb : b < 64) :
    allOnes64.toBitVec.getLsbD b = true := by
  have : allOnes64.toBitVec = BitVec.allOnes 64 := by decide
  rw [this, BitVec.getLsbD_allOnes]
  exact decide_eq_true hb

private theorem foldl_and_getLsbD (xs : List Nat) (f : Nat → UInt64) (init : UInt64)
    (b : Nat) :
    (xs.foldl (fun acc u => acc &&& f u) init).toBitVec.getLsbD b =
      (init.toBitVec.getLsbD b && xs.all (fun u => (f u).toBitVec.getLsbD b)) := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.all_cons]
    rw [ih (init &&& f a), UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]

private theorem foldl_or_not_getLsbD (xs : List Nat) (f : Nat → UInt64) (init : UInt64)
    (b : Nat) (hb : b < 64) :
    (xs.foldl (fun acc u => acc ||| ~~~(f u)) init).toBitVec.getLsbD b =
      (init.toBitVec.getLsbD b || xs.any (fun u => !(f u).toBitVec.getLsbD b)) := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih (init ||| ~~~(f a)), UInt64.toBitVec_or, BitVec.getLsbD_or,
      UInt64.toBitVec_not, BitVec.getLsbD_not]
    simp [hb, Bool.or_assoc]

private theorem finset_fold_and_getLsbD {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → UInt64) (b : Nat) (hb : b < 64)
    (hall : ∀ u ∈ S, (f u).toBitVec.getLsbD b = true) :
    (S.fold (fun a c : UInt64 => a &&& c) allOnes64 f).toBitVec.getLsbD b = true := by
  induction S using Finset.induction_on with
  | empty =>
    exact allOnes64_getLsbD b hb
  | @insert a T ha ih =>
    rw [Finset.fold_insert ha, UInt64.toBitVec_and, BitVec.getLsbD_and]
    rw [hall a (Finset.mem_insert_self a T),
      ih (fun u hu => hall u (Finset.mem_insert_of_mem hu))]
    rfl

/-! ### Computable Verifiers -/

/-- Check that `p` is a bijection on `0 .. M - 1` in `O(M log M)` kernel steps. -/
def checkPermBijection (M : Nat) (p : Array Nat) : Bool :=
  p.size == M && p.toList.all (· < M) &&
    let hit := p.toList.foldl (fun t x => t.set x true) (IdxTree.falseTree M 0 M)
    (List.range M).all (fun y => hit.getD y false)

/-- Star-cover check verifying both intersection preservation and common-bit preservation in `O(64 M)`. -/
def checkPermStarCover (pairs : List (UInt64 × UInt64)) : Bool :=
  (List.range 64).all fun b =>
    let cImg := pairs.foldl
      (fun acc (mu, mpu) => if ((mu >>> b) &&& 1) == 1 then acc &&& mpu else acc) allOnes64
    let cOrig := pairs.foldl
      (fun acc (mu, mpu) => if ((mpu >>> b) &&& 1) == 1 then acc &&& mu else acc) allOnes64
    cImg != 0 && cOrig != 0

/-- Pairwise fallback check for arbitrary intersection-preserving bijections. -/
def checkPermAdjPairwise (pairs : List (UInt64 × UInt64)) : Bool :=
  pairs.all fun (mi, pmi) =>
    pairs.all fun (mj, pmj) =>
      ((pmi &&& pmj) != 0) == ((mi &&& mj) != 0)

/-- Check that a permutation maps ear-stars onto ear-stars (in both directions). -/
def checkPermEarStars (pairs : List (UInt64 × UInt64)) (earBits : List Nat) : Bool :=
  earBits.all (fun e => earBits.any (fun e' =>
    pairs.all (fun (mu, mpu) => (((mu >>> e) &&& 1) == 1) == (((mpu >>> e') &&& 1) == 1)))) &&
  earBits.all (fun e' => earBits.any (fun e =>
    pairs.all (fun (mu, mpu) => (((mu >>> e) &&& 1) == 1) == (((mpu >>> e') &&& 1) == 1))))

/-- Check pairwise mask-disjointness within one color class in `O(|cls|)` via running OR. -/
def checkDisjointClass (masksTree : IdxTree UInt64) : List Nat → UInt64 → Bool
  | [], _ => true
  | u :: rest, acc =>
    let mu := masksTree.getD u 0
    (acc &&& mu) == 0 && checkDisjointClass masksTree rest (acc ||| mu)

/-- Verify that `colorClasses` covers `remCand` using `≤ colorBound` pairwise-disjoint classes. -/
def checkColorClasses (M : Nat) (masksTree : IdxTree UInt64) (colorBound : Nat)
    (remCand : List Nat) (colorClasses : List (List Nat)) : Bool :=
  decide (colorClasses.length ≤ colorBound) &&
  colorClasses.all (fun cls => cls.all (· < M) && checkDisjointClass masksTree cls 0) &&
  let merged := mergeAll colorClasses.length (colorClasses.map mergeSortNat)
  isSubsetSorted (mergeSortNat remCand) merged

/-- Recursive static EKR tree verifier. -/
def checkEkrNode (M : Nat) (masksTree : IdxTree UInt64) (earBits : List Nat) (target : Nat)
    (node : StaticNode) (clique : List Nat) (cand : List Nat) : Bool :=
  match node with
  | .leaf none =>
    cand.isEmpty && decide (clique.length < target)
  | .leaf (some e) =>
    cand.isEmpty && clique.length == target && earBits.contains e &&
      (List.range M).all (fun v => clique.contains v == (((masksTree.getD v 0 >>> e) &&& 1) == 1))
  | .branchPrune colorBound colorClasses branches =>
    decide (clique.length + colorBound < target) &&
      checkEkrBranches M masksTree earBits target colorBound colorClasses clique cand branches
where
  checkEkrBranches (M : Nat) (masksTree : IdxTree UInt64) (earBits : List Nat) (target : Nat)
      (colorBound : Nat) (colorClasses : List (List Nat)) (clique : List Nat)
      (curCand : List Nat) : List (Nat × StaticNode) → Bool
    | [] => checkColorClasses M masksTree colorBound curCand colorClasses
    | (v, child) :: rest =>
      v < M && curCand.contains v &&
        let remAfterV := curCand.filter (· != v)
        let mv := masksTree.getD v 0
        let nxtCand := remAfterV.filter (fun u => (mv &&& masksTree.getD u 0) != 0)
        checkEkrNode M masksTree earBits target child (clique ++ [v]) nxtCand &&
          checkEkrBranches M masksTree earBits target colorBound colorClasses clique remAfterV rest

/-- Sequential stage verifier for EKR orbit peeling. -/
def checkEkrStages (M : Nat) (masksTree : IdxTree UInt64) (earBits : List Nat)
    (pTrees : List (IdxTree Nat)) (target : Nat) (avail : List Nat) :
    List OrbitStage → Bool
  | [] => true
  | st :: rest =>
    st.rep < M && st.orbitMembers.contains st.rep && st.orbitMembers.all (· < M) &&
      pTrees.all (fun pt => st.orbitMembers.all (fun u => st.orbitMembers.contains (pt.getD u 0))) &&
      st.orbitMembers.all (fun u => pTrees.any (fun pt => pt.getD u 0 == st.rep)) &&
      let repMask := masksTree.getD st.rep 0
      let initCand := avail.filter (fun u => u != st.rep && (repMask &&& masksTree.getD u 0) != 0)
      checkEkrNode M masksTree earBits target st.rootTree [st.rep] initCand &&
        checkEkrStages M masksTree earBits pTrees target
          (avail.filter (fun u => !st.orbitMembers.contains u)) rest

/-- Top-level computable EKR certificate verifier (`decide +kernel`-ready). -/
def checkEkrCert (masks : Array UInt64) (earBits : List Nat) (perms : List (Array Nat))
    (target : Nat) (stages : List OrbitStage) : Bool :=
  let M := masks.size
  let masksTree := IdxTree.ofArray masks
  earBits.all (· < 64) &&
    perms.all (fun p =>
      checkPermBijection M p &&
        let pairs := List.zip masks.toList (p.toList.map (masksTree.getD · 0))
        (checkPermStarCover pairs || checkPermAdjPairwise pairs) &&
          checkPermEarStars pairs earBits) &&
    (List.range M).all (fun u => stages.any (fun st => st.orbitMembers.contains u)) &&
    let pTrees := perms.map IdxTree.ofArray
    checkEkrStages M masksTree earBits pTrees target (List.range M) stages

/-- Recursive static Hilton-Milner tree verifier. -/
def checkHmNode (M : Nat) (masksTree : IdxTree UInt64) (hmBound : Nat)
    (node : HmNode) (clique : List Nat) (interMask : UInt64) (cand : List Nat) : Bool :=
  match node with
  | .leaf =>
    cand.isEmpty && (decide (clique.length ≤ hmBound) || interMask != 0)
  | .commonChord cBit branches =>
    cBit < 64 && checkHmCommonChordBranches M masksTree hmBound cBit clique interMask cand branches
  | .chordPrune branches =>
    checkHmChordBranches M masksTree hmBound clique interMask cand branches
  | .branchPrune colorBound colorClasses branches =>
    decide (clique.length + colorBound ≤ hmBound) &&
      checkHmColorBranches M masksTree hmBound colorBound colorClasses clique interMask cand branches
where
  checkHmCommonChordBranches (M : Nat) (masksTree : IdxTree UInt64) (hmBound : Nat)
      (cBit : Nat) (clique : List Nat) (interMask : UInt64) (curCand : List Nat) :
      List (Nat × HmNode) → Bool
    | [] =>
      clique.all (fun u => ((masksTree.getD u 0 >>> cBit) &&& 1) == 1) &&
        curCand.all (fun u => ((masksTree.getD u 0 >>> cBit) &&& 1) == 1)
    | (v, child) :: rest =>
      v < M && curCand.contains v &&
        let remAfterV := curCand.filter (· != v)
        let mv := masksTree.getD v 0
        let nxtCand := remAfterV.filter (fun u => (mv &&& masksTree.getD u 0) != 0)
        checkHmNode M masksTree hmBound child (clique ++ [v]) (interMask &&& mv) nxtCand &&
          checkHmCommonChordBranches M masksTree hmBound cBit clique interMask remAfterV rest
  checkHmChordBranches (M : Nat) (masksTree : IdxTree UInt64) (hmBound : Nat)
      (clique : List Nat) (interMask : UInt64) (curCand : List Nat) :
      List (Nat × HmNode) → Bool
    | [] => (candDisjointMaskFast masksTree curCand &&& interMask) != interMask
    | (v, child) :: rest =>
      v < M && curCand.contains v &&
        let remAfterV := curCand.filter (· != v)
        let mv := masksTree.getD v 0
        let nxtCand := remAfterV.filter (fun u => (mv &&& masksTree.getD u 0) != 0)
        checkHmNode M masksTree hmBound child (clique ++ [v]) (interMask &&& mv) nxtCand &&
          checkHmChordBranches M masksTree hmBound clique interMask remAfterV rest
  checkHmColorBranches (M : Nat) (masksTree : IdxTree UInt64) (hmBound : Nat)
      (colorBound : Nat) (colorClasses : List (List Nat)) (clique : List Nat)
      (interMask : UInt64) (curCand : List Nat) : List (Nat × HmNode) → Bool
    | [] => checkColorClasses M masksTree colorBound curCand colorClasses
    | (v, child) :: rest =>
      v < M && curCand.contains v &&
        let remAfterV := curCand.filter (· != v)
        let mv := masksTree.getD v 0
        let nxtCand := remAfterV.filter (fun u => (mv &&& masksTree.getD u 0) != 0)
        checkHmNode M masksTree hmBound child (clique ++ [v]) (interMask &&& mv) nxtCand &&
          checkHmColorBranches M masksTree hmBound colorBound colorClasses clique interMask
            remAfterV rest

/-- Sequential stage verifier for Hilton-Milner orbit peeling. -/
def checkHmStages (M : Nat) (masksTree : IdxTree UInt64)
    (pTrees : List (IdxTree Nat)) (hmBound : Nat) (avail : List Nat) :
    List HmOrbitStage → Bool
  | [] => true
  | st :: rest =>
    st.rep < M && st.orbitMembers.contains st.rep && st.orbitMembers.all (· < M) &&
      pTrees.all (fun pt => st.orbitMembers.all (fun u => st.orbitMembers.contains (pt.getD u 0))) &&
      st.orbitMembers.all (fun u => pTrees.any (fun pt => pt.getD u 0 == st.rep)) &&
      let repMask := masksTree.getD st.rep 0
      let initCand := avail.filter (fun u => u != st.rep && (repMask &&& masksTree.getD u 0) != 0)
      checkHmNode M masksTree hmBound st.rootTree [st.rep] repMask initCand &&
        checkHmStages M masksTree pTrees hmBound
          (avail.filter (fun u => !st.orbitMembers.contains u)) rest

/-- Top-level computable Hilton-Milner certificate verifier (`decide +kernel`-ready). -/
def checkHmCert (masks : Array UInt64) (perms : List (Array Nat))
    (hmBound : Nat) (stages : List HmOrbitStage) : Bool :=
  let M := masks.size
  let masksTree := IdxTree.ofArray masks
  perms.all (fun p =>
    checkPermBijection M p &&
      let pairs := List.zip masks.toList (p.toList.map (masksTree.getD · 0))
      checkPermStarCover pairs) &&
    (List.range M).all (fun u => stages.any (fun st => st.orbitMembers.contains u)) &&
    let pTrees := perms.map IdxTree.ofArray
    checkHmStages M masksTree pTrees hmBound (List.range M) stages

/-! ### Permutation & Color-Class Soundness Lemmas -/

private theorem checkPermBijection_spec {M : Nat} {p : Array Nat}
    (h : checkPermBijection M p = true) :
    p.size = M ∧ (∀ i < M, p[i]! < M) ∧
      ∃ f : Fin M → Fin M, Function.Bijective f ∧ ∀ i : Fin M, (f i).1 = p[i.1]! := by
  unfold checkPermBijection at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hsize, hbound⟩, hsurj_raw⟩
  have hlt : ∀ i < M, p[i]! < M := by
    intro i hi
    have hi_sz : i < p.size := by omega
    rw [getElem!_pos p i hi_sz]
    apply hbound
    exact Array.getElem_mem_toList hi_sz
  let f : Fin M → Fin M := fun i => ⟨p[i.1]!, hlt i.1 i.2⟩
  have hsurj : Function.Surjective f := by
    intro y
    have hy_mem : y.1 ∈ List.range M := List.mem_range.mpr y.2
    have hhit := hsurj_raw y.1 hy_mem
    rcases IdxTree.foldl_set_true_imp p.toList (IdxTree.falseTree M 0 M) y.1 hhit with hmem | hfalse
    · rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨k, hk, hget⟩
      have hkM : k < M := by simpa [hsize] using hk
      refine ⟨⟨k, hkM⟩, ?_⟩
      apply Fin.ext
      dsimp [f]
      have hk_sz : k < p.size := by omega
      rw [getElem!_pos p k hk_sz]
      simpa using hget
    · rw [IdxTree.getD_falseTree] at hfalse
      exact absurd hfalse Bool.false_ne_true
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  exact ⟨hsize, hlt, f, ⟨hinj, hsurj⟩, fun _ => rfl⟩

private theorem pairs_mem_of_lt (masks : Array UInt64) (p : Array Nat)
    (hsize : p.size = masks.size) (u : Nat) (hu : u < masks.size) :
    (masks[u]!, masks[p[u]!]!) ∈
      List.zip masks.toList (p.toList.map ((IdxTree.ofArray masks).getD · 0)) := by
  let L1 := masks.toList
  let L2 := p.toList.map ((IdxTree.ofArray masks).getD · 0)
  have hlen_zip : u < (List.zip L1 L2).length := by simp [L1, L2, hsize, hu]
  have h_elem : (List.zip L1 L2)[u]'hlen_zip = (masks[u]!, masks[p[u]!]!) := by
    rw [List.getElem_zip]
    ext
    · rw [getElem!_pos masks u hu]; rfl
    · simp only [L2, List.getElem_map]
      have hpu : p.toList[u]'(by simpa [hsize] using hu) = p[u]! := by
        rw [getElem!_pos p u (by omega)]; rfl
      rw [hpu, show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray]
  rw [← h_elem]
  exact List.getElem_mem hlen_zip

private theorem foldl_cond_and_bit (pairs : List (UInt64 × UInt64))
    (pred : UInt64 × UInt64 → Bool) (proj : UInt64 × UInt64 → UInt64)
    (init : UInt64) (b : Nat)
    (hbit : (pairs.foldl (fun acc q => if pred q then acc &&& proj q else acc) init).toBitVec.getLsbD b = true)
    {q : UInt64 × UInt64} (hq : q ∈ pairs) (hp : pred q = true) :
    (proj q).toBitVec.getLsbD b = true := by
  induction pairs generalizing init with
  | nil => cases hq
  | cons hd tl ih =>
    simp only [List.foldl_cons] at hbit
    have h_init_of_fold : ∀ (xs : List (UInt64 × UInt64)) (st : UInt64),
        (xs.foldl (fun acc r => if pred r then acc &&& proj r else acc) st).toBitVec.getLsbD b = true →
          st.toBitVec.getLsbD b = true := by
      intro xs
      induction xs with
      | nil => intro st h; exact h
      | cons x rest ihx =>
        intro st h
        simp only [List.foldl_cons] at h
        have hst := ihx _ h
        by_cases hpx : pred x = true
        · simp only [hpx, ↓reduceIte, UInt64.toBitVec_and, BitVec.getLsbD_and,
            Bool.and_eq_true] at hst
          exact hst.1
        · simp only [hpx] at hst
          exact hst
    rcases List.mem_cons.mp hq with rfl | hmem
    · have hst := h_init_of_fold tl _ hbit
      simp only [hp, ↓reduceIte, UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hst
      exact hst.2
    · exact ih _ hbit hmem

private theorem checkPermStarCover_spec {masks : Array UInt64} {p : Array Nat}
    (hsize : p.size = masks.size)
    (h : checkPermStarCover
      (List.zip masks.toList (p.toList.map ((IdxTree.ofArray masks).getD · 0))) = true) :
    (∀ i j : Fin masks.size,
      ((masks[p[i.1]!]! &&& masks[p[j.1]!]!) != 0) = ((masks[i.1]! &&& masks[j.1]!) != 0)) ∧
    (∀ (f : Fin masks.size → Fin masks.size),
      (∀ i : Fin masks.size, (f i).1 = p[i.1]!) →
      ∀ (S : Finset (Fin masks.size)),
        S.fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) = 0 →
        (S.image f).fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) = 0) := by
  let pairs := List.zip masks.toList (p.toList.map ((IdxTree.ofArray masks).getD · 0))
  unfold checkPermStarCover at h
  rw [List.all_eq_true] at h
  have hcov : ∀ b < 64,
      (∃ b' < 64, ∀ u : Fin masks.size,
        (masks[u.1]!).toBitVec.getLsbD b = true → (masks[p[u.1]!]!).toBitVec.getLsbD b' = true) ∧
      (∃ b0 < 64, ∀ u : Fin masks.size,
        (masks[p[u.1]!]!).toBitVec.getLsbD b = true → (masks[u.1]!).toBitVec.getLsbD b0 = true) := by
    intro b hb
    have hb_mem := h b (List.mem_range.mpr hb)
    simp only [Bool.and_eq_true] at hb_mem
    rcases hb_mem with ⟨hcImg, hcOrig⟩
    rw [uint64_ne_zero_iff_exists_bit] at hcImg hcOrig
    rcases hcImg with ⟨b', hb', hbit_img⟩
    rcases hcOrig with ⟨b0, hb0, hbit_orig⟩
    rw [uint64_bit_eq_getLsbD _ b' hb'] at hbit_img
    rw [uint64_bit_eq_getLsbD _ b0 hb0] at hbit_orig
    refine ⟨⟨b', hb', ?_⟩, ⟨b0, hb0, ?_⟩⟩
    · intro u hu_bit
      have hq := pairs_mem_of_lt masks p hsize u.1 u.2
      have hp_cond : (((masks[u.1]! >>> b) &&& 1) == 1) = true := by
        rw [uint64_bit_eq_getLsbD _ b hb]; exact hu_bit
      exact foldl_cond_and_bit pairs
        (fun q => ((q.1 >>> b) &&& 1) == 1) Prod.snd allOnes64 b' hbit_img hq hp_cond
    · intro u hpu_bit
      have hq := pairs_mem_of_lt masks p hsize u.1 u.2
      have hp_cond : (((masks[p[u.1]!]! >>> b) &&& 1) == 1) = true := by
        rw [uint64_bit_eq_getLsbD _ b hb]; exact hpu_bit
      exact foldl_cond_and_bit pairs
        (fun q => ((q.2 >>> b) &&& 1) == 1) Prod.fst allOnes64 b0 hbit_orig hq hp_cond
  refine ⟨?_, ?_⟩
  · intro i j
    apply Bool.eq_iff_iff.mpr
    rw [uint64_ne_zero_iff_exists_bit, uint64_ne_zero_iff_exists_bit]
    constructor
    · rintro ⟨b', hb', hbit⟩
      rw [uint64_bit_eq_getLsbD _ b' hb', UInt64.toBitVec_and, BitVec.getLsbD_and,
        Bool.and_eq_true] at hbit
      rcases (hcov b' hb').2 with ⟨b0, hb0, himp⟩
      refine ⟨b0, hb0, ?_⟩
      rw [uint64_bit_eq_getLsbD _ b0 hb0, UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true]
      exact ⟨himp i hbit.1, himp j hbit.2⟩
    · rintro ⟨b, hb, hbit⟩
      rw [uint64_bit_eq_getLsbD _ b hb, UInt64.toBitVec_and, BitVec.getLsbD_and,
        Bool.and_eq_true] at hbit
      rcases (hcov b hb).1 with ⟨b', hb', himp⟩
      refine ⟨b', hb', ?_⟩
      rw [uint64_bit_eq_getLsbD _ b' hb', UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true]
      exact ⟨himp i hbit.1, himp j hbit.2⟩
  · intro f hf S hS_zero
    by_contra h_img_ne
    have hne_bool : ((S.image f).fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) != 0) = true :=
      by simpa using h_img_ne
    rw [uint64_ne_zero_iff_exists_bit] at hne_bool
    rcases hne_bool with ⟨b', hb', hbit_fold⟩
    rw [uint64_bit_eq_getLsbD _ b' hb'] at hbit_fold
    have h_mem_fold : ∀ (T : Finset (Fin masks.size)),
        (T.fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!)).toBitVec.getLsbD b' = true →
        ∀ w ∈ T, (masks[w.1]!).toBitVec.getLsbD b' = true := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ w hw; exact absurd hw (Finset.notMem_empty w)
      | @insert a R ha ih =>
        intro hfold w hw
        rw [Finset.fold_insert ha, UInt64.toBitVec_and, BitVec.getLsbD_and, Bool.and_eq_true] at hfold
        rcases Finset.mem_insert.mp hw with rfl | hwR
        · exact hfold.1
        · exact ih hfold.2 w hwR
    have hall_img := h_mem_fold (S.image f) hbit_fold
    rcases (hcov b' hb').2 with ⟨b0, hb0, himp⟩
    have hall_S : ∀ u ∈ S, (masks[u.1]!).toBitVec.getLsbD b0 = true := by
      intro u hu
      apply himp u
      have hfu := hall_img (f u) (Finset.mem_image_of_mem f hu)
      rwa [hf u] at hfu
    have hS_true := finset_fold_and_getLsbD S (fun u => masks[u.1]!) b0 hb0 hall_S
    rw [hS_zero, zero64_getLsbD] at hS_true
    exact absurd hS_true Bool.false_ne_true

private theorem checkPermAdjPairwise_spec {masks : Array UInt64} {p : Array Nat}
    (hsize : p.size = masks.size)
    (h : checkPermAdjPairwise
      (List.zip masks.toList (p.toList.map ((IdxTree.ofArray masks).getD · 0))) = true) :
    ∀ i j : Fin masks.size,
      ((masks[p[i.1]!]! &&& masks[p[j.1]!]!) != 0) = ((masks[i.1]! &&& masks[j.1]!) != 0) := by
  unfold checkPermAdjPairwise at h
  rw [List.all_eq_true] at h
  intro i j
  have hi := pairs_mem_of_lt masks p hsize i.1 i.2
  have hj := pairs_mem_of_lt masks p hsize j.1 j.2
  have hij := h _ hi
  rw [List.all_eq_true] at hij
  have h_eq := hij _ hj
  simpa [beq_iff_eq] using h_eq

private theorem checkPermEarStars_pullback {masks : Array UInt64} {earBits : List Nat} {p : Array Nat}
    (hsize : p.size = masks.size)
    (h : checkPermEarStars
      (List.zip masks.toList (p.toList.map ((IdxTree.ofArray masks).getD · 0))) earBits = true)
    {e' : Nat} (he' : e' ∈ earBits) :
    ∃ e ∈ earBits, ∀ v : Fin masks.size,
      (((masks[v.1]! >>> e) &&& 1) == 1) = (((masks[p[v.1]!]! >>> e') &&& 1) == 1) := by
  unfold checkPermEarStars at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  rcases h.2 e' he' with ⟨e, he, hall⟩
  refine ⟨e, he, fun v => ?_⟩
  have hv := pairs_mem_of_lt masks p hsize v.1 v.2
  have h_eq := hall _ hv
  simpa [beq_iff_eq] using h_eq

private theorem uint64_or_and_eq_zero {a b c : UInt64} (h : ((a ||| b) &&& c) = 0) :
    a &&& c = 0 ∧ b &&& c = 0 := by
  have hbit : ∀ i < 64, ((a ||| b) &&& c).toBitVec.getLsbD i = false := by
    intro i _; rw [h, zero64_getLsbD]
  constructor <;> apply UInt64.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have hi0 := hbit i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_or, BitVec.getLsbD_or] at hi0
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, zero64_getLsbD]
    rcases Bool.eq_false_or_eq_true (a.toBitVec.getLsbD i) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (c.toBitVec.getLsbD i) with hc | hc <;>
      simp_all
  · have hi0 := hbit i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_or, BitVec.getLsbD_or] at hi0
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, zero64_getLsbD]
    rcases Bool.eq_false_or_eq_true (b.toBitVec.getLsbD i) with hb | hb <;>
      rcases Bool.eq_false_or_eq_true (c.toBitVec.getLsbD i) with hc | hc <;>
      simp_all

private theorem checkDisjointClass_acc {masksTree : IdxTree UInt64} (cls : List Nat) :
    ∀ (acc : UInt64),
      checkDisjointClass masksTree cls acc = true →
      (∀ w ∈ cls, acc &&& masksTree.getD w 0 = 0) ∧
      (∀ u ∈ cls, ∀ w ∈ cls, u ≠ w → masksTree.getD u 0 &&& masksTree.getD w 0 = 0) := by
  induction cls with
  | nil =>
    intro _ _
    constructor <;> intro _ h <;> cases h
  | cons a rest ih =>
    intro acc h
    unfold checkDisjointClass at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hhead, htail⟩
    have ⟨hacc_rest, hpair_rest⟩ := ih (acc ||| masksTree.getD a 0) htail
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact hhead
      · exact (uint64_or_and_eq_zero (hacc_rest w hwr)).1
    · intro u hu w hw hne
      rcases List.mem_cons.mp hu with rfl | hur
      · rcases List.mem_cons.mp hw with rfl | hwr
        · exact absurd rfl hne
        · exact (uint64_or_and_eq_zero (hacc_rest w hwr)).2
      · rcases List.mem_cons.mp hw with rfl | hwr
        · rw [UInt64.and_comm]
          exact (uint64_or_and_eq_zero (hacc_rest u hur)).2
        · exact hpair_rest u hur w hwr hne

private theorem checkColorClasses_card_le {masks : Array UInt64} {colorBound : Nat}
    {clique remCand : List Nat} {colorClasses : List (List Nat)}
    {S : Finset (Fin masks.size)}
    (hColor : checkColorClasses masks.size (IdxTree.ofArray masks) colorBound remCand colorClasses = true)
    (hInter : ∀ u ∈ S, ∀ v ∈ S, ((masks[u.1]! &&& masks[v.1]!) != 0) = true)
    (hCover : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ remCand) :
    S.card ≤ clique.length + colorBound := by
  unfold checkColorClasses at hColor
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hColor
  rcases hColor with ⟨⟨hlen_le, hclasses⟩, hsub⟩
  let S1 := S.filter (fun w => w.1 ∈ clique)
  let S2 := S.filter (fun w => w.1 ∉ clique)
  have h_union : S1 ∪ S2 = S := by
    ext w
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    by_cases hwc : w.1 ∈ clique <;> simp [hwc]
  have h_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
  have hcard_split : S.card = S1.card + S2.card := by
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  have hS1_le : S1.card ≤ clique.length := by
    have hsub1 : S1.image Fin.val ⊆ clique.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hw).2
    calc S1.card = (S1.image Fin.val).card := (Finset.card_image_of_injective S1 Fin.val_injective).symm
      _ ≤ clique.toFinset.card := Finset.card_le_card hsub1
      _ ≤ clique.length := List.toFinset_card_le clique
  have hS2_le : S2.card ≤ colorClasses.length := by
    have hex : ∀ w : S2, ∃ idx : Fin colorClasses.length, w.1.1 ∈ colorClasses[idx.1] := by
      intro ⟨w, hw⟩
      have hw_filt := Finset.mem_filter.mp hw
      have hw_rem : w.1 ∈ remCand := (hCover w hw_filt.1).resolve_left hw_filt.2
      have hw_sorted : w.1 ∈ mergeSortNat remCand := (mem_mergeSortNat_iff remCand w.1).mpr hw_rem
      have hw_merged := mem_of_isSubsetSortedFuel _ _ _ hsub hw_sorted
      rcases (mem_mergeAll_iff colorClasses.length (colorClasses.map mergeSortNat) w.1).mp hw_merged with
        ⟨scls, hscls_mem, hw_scls⟩
      rcases List.mem_map.mp hscls_mem with ⟨cls, hcls_mem, rfl⟩
      have hw_cls : w.1 ∈ cls := (mem_mergeSortNat_iff cls w.1).mp hw_scls
      rcases List.mem_iff_getElem.mp hcls_mem with ⟨k, hk, hget⟩
      exact ⟨⟨k, hk⟩, hget.symm ▸ hw_cls⟩
    choose col hcol using hex
    have hinj_col : Function.Injective col := by
      intro a b hab
      by_contra hne
      have hval_ne : a.1.1 ≠ b.1.1 := fun heq => hne (Subtype.ext (Fin.ext heq))
      let cls := colorClasses[(col a).1]
      have hcls_mem : cls ∈ colorClasses := List.getElem_mem (col a).2
      have hdisj := (hclasses cls hcls_mem).2
      have ha_in : a.1.1 ∈ cls := hcol a
      have hb_in : b.1.1 ∈ cls := by
        have hb0 := hcol b
        rwa [← hab] at hb0
      have hzero := (checkDisjointClass_acc cls 0 hdisj).2 a.1.1 ha_in b.1.1 hb_in hval_ne
      rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray, IdxTree.getD_ofArray] at hzero
      have haS : a.1 ∈ S := (Finset.mem_filter.mp a.2).1
      have hbS : b.1 ∈ S := (Finset.mem_filter.mp b.2).1
      have hnz := hInter a.1 haS b.1 hbS
      rw [hzero] at hnz
      exact absurd hnz (by decide)
    have hcard_fintype := Fintype.card_le_of_injective col hinj_col
    simpa [Fintype.card_coe, Fintype.card_fin] using hcard_fintype
  omega

/-! ### EKR Tree & Orbit Peeling Soundness -/

private theorem clique_eq_S_of_cand_empty {M : Nat} {clique : List Nat} {S : Finset (Fin M)}
    (hNodup : clique.Nodup)
    (hCliqueIn : ∀ u ∈ clique, ∃ hu : u < M, (⟨u, hu⟩ : Fin M) ∈ S)
    (hCover : ∀ w ∈ S, w.1 ∈ clique) :
    S.card = clique.length ∧ (∀ v : Fin M, v ∈ S ↔ v.1 ∈ clique) := by
  have hiff : ∀ v : Fin M, v ∈ S ↔ v.1 ∈ clique := by
    intro v
    constructor
    · exact hCover v
    · intro hv
      rcases hCliqueIn v.1 hv with ⟨_, hvS⟩
      exact hvS
  have himg : S.image Fin.val = clique.toFinset := by
    ext x
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (hiff v).mp hv
    · intro hx
      rcases hCliqueIn x hx with ⟨hxM, hxS⟩
      exact ⟨⟨x, hxM⟩, hxS, rfl⟩
  have hcard : S.card = clique.length := by
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ = clique.toFinset.card := congrArg Finset.card himg
      _ = clique.length := List.toFinset_card_of_nodup hNodup
  exact ⟨hcard, hiff⟩

private def StaticNode.nodeSize : StaticNode → Nat
  | .leaf _ => 1
  | .branchPrune _ _ brs => 1 + brsSize brs
where
  brsSize : List (Nat × StaticNode) → Nat
    | [] => 0
    | (_, c) :: rest => c.nodeSize + brsSize rest

private theorem StaticNode.lt_brsSize_add_one :
    ∀ (brs : List (Nat × StaticNode)) (vc : Nat × StaticNode),
      vc ∈ brs → vc.2.nodeSize < 1 + StaticNode.nodeSize.brsSize brs
  | [], _, h => by cases h
  | (_, _) :: rest, vc, h => by
    simp only [StaticNode.nodeSize.brsSize]
    rcases List.mem_cons.mp h with rfl | hr
    · dsimp only; omega
    · have := StaticNode.lt_brsSize_add_one rest vc hr; omega

private theorem checkEkrNode_sound {masks : Array UInt64} {earBits : List Nat} {target : Nat}
    (node : StaticNode) (clique cand : List Nat) {S : Finset (Fin masks.size)}
    (hNode : checkEkrNode masks.size (IdxTree.ofArray masks) earBits target node clique cand = true)
    (hInter : ∀ u ∈ S, ∀ v ∈ S, ((masks[u.1]! &&& masks[v.1]!) != 0) = true)
    (hNodup : clique.Nodup)
    (hCliqueIn : ∀ u ∈ clique, ∃ hu : u < masks.size, (⟨u, hu⟩ : Fin masks.size) ∈ S)
    (hDisj : ∀ u ∈ clique, u ∉ cand)
    (hCover : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ cand) :
    S.card < target ∨
      (S.card = target ∧ ∃ e ∈ earBits, ∀ v : Fin masks.size,
        v ∈ S ↔ (((masks[v.1]! >>> e) &&& 1) == 1) = true) := by
  match node with
  | .leaf none =>
    unfold checkEkrNode at hNode
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hNode
    rcases hNode with ⟨hcand, hlt⟩
    subst hcand
    have ⟨hcard, _⟩ := clique_eq_S_of_cand_empty hNodup hCliqueIn
      (fun w hw => (hCover w hw).resolve_right List.not_mem_nil)
    exact Or.inl (by omega)
  | .leaf (some e) =>
    unfold checkEkrNode at hNode
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.contains_eq_mem,
       decide_eq_true_eq, List.all_eq_true] at hNode
    rcases hNode with ⟨⟨⟨hcand, hlen⟩, he_mem⟩, hall_v⟩
    subst hcand
    have ⟨hcard, hiff⟩ := clique_eq_S_of_cand_empty hNodup hCliqueIn
      (fun w hw => (hCover w hw).resolve_right List.not_mem_nil)
    refine Or.inr ⟨by omega, e, he_mem, fun v => ?_⟩
    rw [hiff v]
    have hv_eq := hall_v v.1 (List.mem_range.mpr v.2)
    rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray] at hv_eq
    have hiff_b := Bool.eq_iff_iff.mp hv_eq
    rwa [decide_eq_true_eq] at hiff_b
  | .branchPrune colorBound colorClasses branches =>
    unfold checkEkrNode at hNode
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hNode
    rcases hNode with ⟨hbound_lt, hbr⟩
    suffices hbranches : ∀ (brs : List (Nat × StaticNode)) (curCand : List Nat),
        (∀ vc ∈ brs, vc.2.nodeSize < (StaticNode.branchPrune colorBound colorClasses branches).nodeSize) →
        checkEkrNode.checkEkrBranches masks.size (IdxTree.ofArray masks) earBits target
          colorBound colorClasses clique curCand brs = true →
        (∀ u ∈ clique, u ∉ curCand) →
        (∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ curCand) →
        S.card < target ∨
          (S.card = target ∧ ∃ e ∈ earBits, ∀ v : Fin masks.size,
            v ∈ S ↔ (((masks[v.1]! >>> e) &&& 1) == 1) = true) from
      hbranches branches cand (fun vc hvc => StaticNode.lt_brsSize_add_one branches vc hvc) hbr hDisj hCover
    intro brs
    induction brs with
    | nil =>
      intro curCand _ hbc _ hcov_cur
      unfold checkEkrNode.checkEkrBranches at hbc
      have hle := checkColorClasses_card_le hbc hInter hcov_cur
      exact Or.inl (by omega)
    | cons hd rest ih =>
      rcases hd with ⟨v, child⟩
      intro curCand hsz hbc hdisj_cur hcov_cur
      unfold checkEkrNode.checkEkrBranches at hbc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hbc
      rcases hbc with ⟨⟨hv_lt, hv_mem⟩, hchild, hrest⟩
      let vFin : Fin masks.size := ⟨v, hv_lt⟩
      by_cases hvS : vFin ∈ S
      · have hv_not_clique : v ∉ clique := fun hvc => hdisj_cur v hvc hv_mem
        have hNodup' : (clique ++ [v]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hNodup, List.nodup_singleton v, fun x hx y hy heq => ?_⟩
          simp only [List.mem_singleton] at hy
          rw [heq, hy] at hx
          exact hv_not_clique hx
        have hCliqueIn' : ∀ u ∈ clique ++ [v], ∃ hu : u < masks.size, (⟨u, hu⟩ : Fin masks.size) ∈ S := by
          intro u hu
          rcases List.mem_append.mp hu with huc | huv
          · exact hCliqueIn u huc
          · simp only [List.mem_singleton] at huv
            rw [huv]; exact ⟨hv_lt, hvS⟩
        let remAfterV := curCand.filter (· != v)
        let nxtCand := remAfterV.filter (fun u => ((IdxTree.ofArray masks).getD v 0 &&&
          (IdxTree.ofArray masks).getD u 0) != 0)
        have hDisj' : ∀ u ∈ clique ++ [v], u ∉ nxtCand := by
          intro u hu hnxt
          have hrem : u ∈ remAfterV := (List.mem_filter.mp hnxt).1
          have hcur : u ∈ curCand ∧ (u != v) = true := List.mem_filter.mp hrem
          rcases List.mem_append.mp hu with huc | huv
          · exact hdisj_cur u huc hcur.1
          · simp only [List.mem_singleton] at huv
            rw [huv] at hcur; simp at hcur
        have hCover' : ∀ w ∈ S, w.1 ∈ clique ++ [v] ∨ w.1 ∈ nxtCand := by
          intro w hw
          rcases hcov_cur w hw with hwc | hwcur
          · exact Or.inl (List.mem_append_left [v] hwc)
          · by_cases hwv : w.1 = v
            · exact Or.inl (List.mem_append_right clique (by simp [hwv]))
            · apply Or.inr
              rw [List.mem_filter]
              refine ⟨List.mem_filter.mpr ⟨hwcur, by simpa using hwv⟩, ?_⟩
              rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray, IdxTree.getD_ofArray]
              exact hInter vFin hvS w hw
        have _hdec : child.nodeSize < (StaticNode.branchPrune colorBound colorClasses branches).nodeSize :=
          hsz (v, child) List.mem_cons_self
        exact checkEkrNode_sound child (clique ++ [v]) nxtCand hchild hInter hNodup' hCliqueIn' hDisj' hCover'
      · let remAfterV := curCand.filter (· != v)
        have hdisj_rem : ∀ u ∈ clique, u ∉ remAfterV := by
          intro u hu hrem
          exact hdisj_cur u hu (List.mem_filter.mp hrem).1
        have hcov_rem : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ remAfterV := by
          intro w hw
          rcases hcov_cur w hw with hwc | hwcur
          · exact Or.inl hwc
          · apply Or.inr
            rw [List.mem_filter]
            refine ⟨hwcur, ?_⟩
            have hwv : w.1 ≠ v := fun heq => hvS (Fin.ext (a := w) (b := vFin) heq ▸ hw)
            simpa using hwv
        exact ih remAfterV (fun vc hvc => hsz vc (List.mem_cons_of_mem _ hvc)) hrest hdisj_rem hcov_rem
termination_by node.nodeSize
decreasing_by assumption

private theorem orbit_perm_iff_of_closed {M : Nat} (f : Fin M → Fin M) (hinj : Function.Injective f)
    (orb : List Nat) (hclosed : ∀ z : Fin M, z.1 ∈ orb → (f z).1 ∈ orb) :
    ∀ x : Fin M, (f x).1 ∈ orb ↔ x.1 ∈ orb := by
  let O : Finset (Fin M) := Finset.univ.filter (fun z : Fin M => z.1 ∈ orb)
  have hsub : O.image f ⊆ O := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosed x (Finset.mem_filter.mp hx).2⟩
  have heq : O.image f = O :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective O hinj])
  intro x
  constructor
  · intro hfx
    have hfxO : f x ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
    rw [← heq, Finset.mem_image] at hfxO
    rcases hfxO with ⟨w, hwO, hfw⟩
    have hwx : w = x := hinj hfw
    subst hwx
    exact (Finset.mem_filter.mp hwO).2
  · exact hclosed x

private theorem ekrCert_nonempty_sound {masks : Array UInt64} {earBits : List Nat}
    {perms : List (Array Nat)} {target : Nat} {stages : List OrbitStage}
    (hCert : checkEkrCert masks earBits perms target stages = true)
    {S : Finset (Fin masks.size)} (hNonempty : S.Nonempty)
    (hInter : ∀ u ∈ S, ∀ v ∈ S, ((masks[u.1]! &&& masks[v.1]!) != 0) = true) :
    S.card < target ∨
      (S.card = target ∧ ∃ e ∈ earBits, ∀ v : Fin masks.size,
        v ∈ S ↔ (((masks[v.1]! >>> e) &&& 1) == 1) = true) := by
  unfold checkEkrCert at hCert
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hCert
  rcases hCert with ⟨⟨⟨_, hperms⟩, hstage_cov⟩, hstages⟩
  let M := masks.size
  let masksTree := IdxTree.ofArray masks
  let pTrees := perms.map IdxTree.ofArray
  suffices hloop : ∀ (sts : List OrbitStage) (avail : List Nat) (T : Finset (Fin M)),
      checkEkrStages M masksTree earBits pTrees target avail sts = true →
      T.Nonempty →
      (∀ u ∈ T, ∀ v ∈ T, ((masks[u.1]! &&& masks[v.1]!) != 0) = true) →
      (∀ w ∈ T, w.1 ∈ avail) →
      (∀ u ∈ avail, ∃ st ∈ sts, u ∈ st.orbitMembers) →
      (∀ p ∈ perms, ∀ (f : Fin M → Fin M), Function.Bijective f →
        (∀ i : Fin M, (f i).1 = p[i.1]!) → ∀ x : Fin M, (f x).1 ∈ avail ↔ x.1 ∈ avail) →
      T.card < target ∨
        (T.card = target ∧ ∃ e ∈ earBits, ∀ v : Fin M,
          v ∈ T ↔ (((masks[v.1]! >>> e) &&& 1) == 1) = true) by
    apply hloop stages (List.range M) S hstages hNonempty hInter
    · intro w _; exact List.mem_range.mpr w.2
    · intro u hu; exact hstage_cov u hu
    · intro _ _ f _ _ x; simp [(f x).2, x.2]
  intro sts
  induction sts with
  | nil =>
    intro avail T _ hT_ne _ hT_avail havail_cov _
    rcases hT_ne with ⟨w, hw⟩
    rcases havail_cov w.1 (hT_avail w hw) with ⟨_, hmem_nil, _⟩
    cases hmem_nil
  | cons st rest ih =>
    intro avail T hst hT_ne hT_inter hT_avail havail_cov havail_inv
    unfold checkEkrStages at hst
    simp only [Bool.and_eq_true, List.contains_eq_mem, List.all_eq_true, List.any_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hst
    rcases hst with ⟨⟨⟨⟨⟨hrep_lt, _⟩, _⟩, horb_closed⟩, horb_trans⟩, hroot, hrest⟩
    by_cases hhit : ∃ u ∈ T, u.1 ∈ st.orbitMembers
    · rcases hhit with ⟨u0, hu0_T, hu0_orb⟩
      rcases horb_trans u0.1 hu0_orb with ⟨pt, hpt_mem, hpt_eq⟩
      rcases List.mem_map.mp hpt_mem with ⟨p, hp_mem, rfl⟩
      rcases hperms p hp_mem with ⟨hbij_raw, hadj_raw, hear_raw⟩
      rcases checkPermBijection_spec hbij_raw with ⟨hsize, _, f, hf_bij, hf_eq⟩
      have hadj : ∀ i j : Fin M,
          ((masks[p[i.1]!]! &&& masks[p[j.1]!]!) != 0) = ((masks[i.1]! &&& masks[j.1]!) != 0) := by
        rcases Bool.or_eq_true_iff.mp hadj_raw with hsc | hpw
        · exact (checkPermStarCover_spec hsize hsc).1
        · exact checkPermAdjPairwise_spec hsize hpw
      let T' := T.image f
      have hcard_eq : T'.card = T.card := Finset.card_image_of_injective T hf_bij.1
      have hrep_Fin_eq : f u0 = ⟨st.rep, hrep_lt⟩ := by
        apply Fin.ext
        rw [hf_eq u0]
        rw [show (0 : Nat) = default from rfl, IdxTree.getD_ofArray] at hpt_eq
        exact hpt_eq
      have hrep_in_T' : (⟨st.rep, hrep_lt⟩ : Fin M) ∈ T' := by
        rw [← hrep_Fin_eq]; exact Finset.mem_image_of_mem f hu0_T
      have hT'_inter : ∀ a ∈ T', ∀ b ∈ T', ((masks[a.1]! &&& masks[b.1]!) != 0) = true := by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        rw [hf_eq x, hf_eq y, hadj x y]
        exact hT_inter x hx y hy
      let initCand := avail.filter (fun u =>
        u != st.rep && (masksTree.getD st.rep 0 &&& masksTree.getD u 0) != 0)
      have hCover_init : ∀ w ∈ T', w.1 ∈ [st.rep] ∨ w.1 ∈ initCand := by
        intro w hw
        by_cases hw_rep : w.1 = st.rep
        · exact Or.inl (by simp [hw_rep])
        · apply Or.inr
          rw [List.mem_filter]
          rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
          have hfx_avail : (f x).1 ∈ avail :=
            (havail_inv p hp_mem f hf_bij hf_eq x).mpr (hT_avail x hx)
          refine ⟨hfx_avail, ?_⟩
          simp only [Bool.and_eq_true]
          refine ⟨by simpa using hw_rep, ?_⟩
          rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray, IdxTree.getD_ofArray]
          exact hT'_inter ⟨st.rep, hrep_lt⟩ hrep_in_T' (f x) hw
      have hNode_res := checkEkrNode_sound st.rootTree [st.rep] initCand hroot hT'_inter
        (List.nodup_singleton st.rep)
        (fun u hu => by
          simp only [List.mem_singleton] at hu
          rw [hu]; exact ⟨hrep_lt, hrep_in_T'⟩)
        (fun u hu hc => by
          simp only [List.mem_singleton] at hu
          rw [hu] at hc
          have := (List.mem_filter.mp hc).2
          simp at this)
        hCover_init
      rcases hNode_res with hlt | ⟨heq_t, e', he'_mem, hiff'⟩
      · exact Or.inl (by omega)
      · rcases checkPermEarStars_pullback hsize hear_raw he'_mem with ⟨e, he_mem, hear_eq⟩
        refine Or.inr ⟨by omega, e, he_mem, fun v => ?_⟩
        have hv_img : v ∈ T ↔ f v ∈ T' := by
          simp only [T', Finset.mem_image]
          exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, hfw⟩ => hf_bij.1 hfw ▸ hw⟩
        rw [hv_img, hiff' (f v), hf_eq v, hear_eq v]
    · simp only [not_exists, not_and] at hhit
      let nextAvail := avail.filter (fun u => !st.orbitMembers.contains u)
      apply ih nextAvail T hrest hT_ne hT_inter
      · intro w hw
        rw [List.mem_filter]
        exact ⟨hT_avail w hw, by simp [List.contains_eq_mem, hhit w hw]⟩
      · intro u hu
        have ⟨hu_av, hu_not⟩ := List.mem_filter.mp hu
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hu_not
        rcases havail_cov u hu_av with ⟨st', hst'_mem, hu_st'⟩
        rcases List.mem_cons.mp hst'_mem with rfl | hst'_rest
        · exact absurd hu_st' hu_not
        · exact ⟨st', hst'_rest, hu_st'⟩
      · intro p hp_mem f hf_bij hf_eq x
        have hpt_mem : IdxTree.ofArray p ∈ pTrees := List.mem_map_of_mem hp_mem
        have horb_iff : (f x).1 ∈ st.orbitMembers ↔ x.1 ∈ st.orbitMembers := by
          apply orbit_perm_iff_of_closed f hf_bij.1 st.orbitMembers
          intro z hz
          have hcl := horb_closed (IdxTree.ofArray p) hpt_mem z.1 hz
          rw [show (0 : Nat) = default from rfl, IdxTree.getD_ofArray, ← hf_eq z] at hcl
          exact hcl
        simp only [nextAvail, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not]
        rw [havail_inv p hp_mem f hf_bij hf_eq x, horb_iff]

/-- Erdős-Ko-Rado cardinality soundness for `checkEkrCert`. -/
theorem ekrCert_card_le (masks : Array UInt64) (earBits : List Nat) (perms : List (Array Nat))
    (target : Nat) (stages : List OrbitStage)
    (hCert : checkEkrCert masks earBits perms target stages = true)
    (S : Finset (Fin masks.size))
    (hInter : ∀ u ∈ S, ∀ v ∈ S, ((masks[u.1]! &&& masks[v.1]!) != 0) = true) :
    S.card ≤ target := by
  by_cases hne : S.Nonempty
  · rcases ekrCert_nonempty_sound hCert hne hInter with hlt | ⟨heq, _⟩ <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Ear-star equality soundness for `checkEkrCert` at target cardinality `target ≥ 1`. -/
theorem ekrCert_eq_target_imp_earStar (masks : Array UInt64) (earBits : List Nat)
    (perms : List (Array Nat)) (target : Nat) (stages : List OrbitStage)
    (hCert : checkEkrCert masks earBits perms target stages = true)
    (hTarget : 1 ≤ target)
    (S : Finset (Fin masks.size))
    (hInter : ∀ u ∈ S, ∀ v ∈ S, ((masks[u.1]! &&& masks[v.1]!) != 0) = true)
    (hCard : S.card = target) :
    ∃ e ∈ earBits, ∀ v : Fin masks.size, v ∈ S ↔ (((masks[v.1]! >>> e) &&& 1) == 1) = true := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases ekrCert_nonempty_sound hCert hne hInter with hlt | ⟨_, hex⟩
  · omega
  · exact hex

/-! ### Hilton-Milner Tree & Orbit Peeling Soundness -/

private theorem common_chord_contradiction {masks : Array UInt64} {clique remCand : List Nat}
    {cBit : Nat} {S : Finset (Fin masks.size)}
    (hcBit : cBit < 64)
    (hFoldZero : S.fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) = 0)
    (hCliqueBit : ∀ u ∈ clique, (((masks[u]! >>> cBit) &&& 1) == 1) = true)
    (hRemBit : ∀ u ∈ remCand, (((masks[u]! >>> cBit) &&& 1) == 1) = true)
    (hCover : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ remCand) :
    False := by
  have hall_S : ∀ w ∈ S, (masks[w.1]!).toBitVec.getLsbD cBit = true := by
    intro w hw
    rw [← uint64_bit_eq_getLsbD _ cBit hcBit]
    rcases hCover w hw with hwc | hwr
    · exact hCliqueBit w.1 hwc
    · exact hRemBit w.1 hwr
  have hfold_b := finset_fold_and_getLsbD S (fun u => masks[u.1]!) cBit hcBit hall_S
  rw [hFoldZero, zero64_getLsbD] at hfold_b
  exact absurd hfold_b Bool.false_ne_true

private theorem chord_prune_contradiction {masks : Array UInt64} {clique remCand : List Nat}
    {interMask : UInt64} {S : Finset (Fin masks.size)}
    (hFoldZero : S.fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) = 0)
    (hInterEq : interMask = clique.foldl (fun acc u => acc &&& masks[u]!) allOnes64)
    (hCover : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ remCand)
    (hPrune : ((candDisjointMask masks remCand &&& interMask) != interMask) = true) :
    False := by
  have hne : (candDisjointMask masks remCand &&& interMask) ≠ interMask := by simpa using hPrune
  have hex_bit : ∃ (b : Nat), b < 64 ∧
      interMask.toBitVec.getLsbD b = true ∧
      (candDisjointMask masks remCand).toBitVec.getLsbD b = false := by
    by_contra h_all
    simp only [not_exists, not_and] at h_all
    apply hne
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    by_cases hi : interMask.toBitVec.getLsbD b = true
    · have hc : (candDisjointMask masks remCand).toBitVec.getLsbD b = true := by
        rcases Bool.eq_false_or_eq_true ((candDisjointMask masks remCand).toBitVec.getLsbD b) with ht | hf
        · exact ht
        · exact absurd hf (h_all b hb hi)
      rw [hc, hi]; rfl
    · have hif : interMask.toBitVec.getLsbD b = false := Bool.eq_false_iff.mpr hi
      rw [hif, Bool.and_false]
  rcases hex_bit with ⟨b, hb, hinter_b, hcand_b⟩
  rw [hInterEq, foldl_and_getLsbD clique (fun u => masks[u]!) allOnes64 b,
    allOnes64_getLsbD b hb, Bool.true_and, List.all_eq_true] at hinter_b
  unfold candDisjointMask at hcand_b
  rw [foldl_or_not_getLsbD remCand (fun u => masks[u]!) 0 b hb,
    zero64_getLsbD b, Bool.false_or, List.any_eq_false] at hcand_b
  have hall_S : ∀ w ∈ S, (masks[w.1]!).toBitVec.getLsbD b = true := by
    intro w hw
    rcases hCover w hw with hwc | hwr
    · exact hinter_b w.1 hwc
    · have hnot := hcand_b w.1 hwr
      simpa using hnot
  have hfold_b := finset_fold_and_getLsbD S (fun u => masks[u.1]!) b hb hall_S
  rw [hFoldZero, zero64_getLsbD] at hfold_b
  exact absurd hfold_b Bool.false_ne_true

private def HmNode.nodeSize : HmNode → Nat
  | .leaf => 1
  | .commonChord _ brs => 1 + brsSize brs
  | .chordPrune brs => 1 + brsSize brs
  | .branchPrune _ _ brs => 1 + brsSize brs
where
  brsSize : List (Nat × HmNode) → Nat
    | [] => 0
    | (_, c) :: rest => c.nodeSize + brsSize rest

private theorem HmNode.lt_brsSize_add_one :
    ∀ (brs : List (Nat × HmNode)) (vc : Nat × HmNode),
      vc ∈ brs → vc.2.nodeSize < 1 + HmNode.nodeSize.brsSize brs
  | [], _, h => by cases h
  | (_, _) :: rest, vc, h => by
    simp only [HmNode.nodeSize.brsSize]
    rcases List.mem_cons.mp h with rfl | hr
    · dsimp only; omega
    · have := HmNode.lt_brsSize_add_one rest vc hr; omega

private theorem checkHmNode_sound {masks : Array UInt64} {hmBound : Nat}
    (node : HmNode) (clique : List Nat) (interMask : UInt64) (cand : List Nat)
    {S : Finset (Fin masks.size)}
    (hNode : checkHmNode masks.size (IdxTree.ofArray masks) hmBound node clique interMask cand = true)
    (hInter : ∀ u ∈ S, ∀ v ∈ S, ((masks[u.1]! &&& masks[v.1]!) != 0) = true)
    (hFoldZero : S.fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) = 0)
    (hNodup : clique.Nodup)
    (hCliqueIn : ∀ u ∈ clique, ∃ hu : u < masks.size, (⟨u, hu⟩ : Fin masks.size) ∈ S)
    (hDisj : ∀ u ∈ clique, u ∉ cand)
    (hInterEq : interMask = clique.foldl (fun acc u => acc &&& masks[u]!) allOnes64)
    (hCover : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ cand) :
    S.card ≤ hmBound := by
  match node with
  | .leaf =>
    unfold checkHmNode at hNode
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, decide_eq_true_eq] at hNode
    rcases hNode with ⟨hcand, hle | hnz⟩
    · subst hcand
      have ⟨hcard, _⟩ := clique_eq_S_of_cand_empty hNodup hCliqueIn
        (fun w hw => (hCover w hw).resolve_right List.not_mem_nil)
      omega
    · subst hcand
      have hPrune : ((candDisjointMask masks [] &&& interMask) != interMask) = true := by
        unfold candDisjointMask
        simp only [List.foldl_nil, UInt64.zero_and]
        rw [bne_iff_ne]
        exact Ne.symm (by simpa using hnz)
      exact False.elim (chord_prune_contradiction hFoldZero hInterEq hCover hPrune)
  | .commonChord cBit branches =>
    unfold checkHmNode at hNode
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hNode
    rcases hNode with ⟨hcBit, hbr⟩
    suffices hcc : ∀ (brs : List (Nat × HmNode)) (curCand : List Nat),
        (∀ vc ∈ brs, vc.2.nodeSize < (HmNode.commonChord cBit branches).nodeSize) →
        checkHmNode.checkHmCommonChordBranches masks.size (IdxTree.ofArray masks) hmBound
          cBit clique interMask curCand brs = true →
        (∀ u ∈ clique, u ∉ curCand) →
        (∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ curCand) →
        S.card ≤ hmBound from
      hcc branches cand (fun vc hvc => HmNode.lt_brsSize_add_one branches vc hvc) hbr hDisj hCover
    intro brs
    induction brs with
    | nil =>
      intro curCand _ hbc _ hcov_cur
      unfold checkHmNode.checkHmCommonChordBranches at hbc
      simp only [Bool.and_eq_true, List.all_eq_true] at hbc
      rcases hbc with ⟨hcl_bit, hrem_bit⟩
      have hcl' : ∀ u ∈ clique, (((masks[u]! >>> cBit) &&& 1) == 1) = true := by
        intro u hu
        have h0 := hcl_bit u hu
        rwa [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray] at h0
      have hrem' : ∀ u ∈ curCand, (((masks[u]! >>> cBit) &&& 1) == 1) = true := by
        intro u hu
        have h0 := hrem_bit u hu
        rwa [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray] at h0
      exact False.elim (common_chord_contradiction hcBit hFoldZero hcl' hrem' hcov_cur)
    | cons hd rest ih =>
      rcases hd with ⟨v, child⟩
      intro curCand hsz hbc hdisj_cur hcov_cur
      unfold checkHmNode.checkHmCommonChordBranches at hbc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hbc
      rcases hbc with ⟨⟨hv_lt, hv_mem⟩, hchild, hrest⟩
      let vFin : Fin masks.size := ⟨v, hv_lt⟩
      by_cases hvS : vFin ∈ S
      · have hv_not_clique : v ∉ clique := fun hvc => hdisj_cur v hvc hv_mem
        have hNodup' : (clique ++ [v]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hNodup, List.nodup_singleton v, fun x hx y hy heq => ?_⟩
          simp only [List.mem_singleton] at hy
          rw [heq, hy] at hx; exact hv_not_clique hx
        have hCliqueIn' : ∀ u ∈ clique ++ [v], ∃ hu : u < masks.size, (⟨u, hu⟩ : Fin masks.size) ∈ S := by
          intro u hu
          rcases List.mem_append.mp hu with huc | huv
          · exact hCliqueIn u huc
          · simp only [List.mem_singleton] at huv; rw [huv]; exact ⟨hv_lt, hvS⟩
        let remAfterV := curCand.filter (· != v)
        let nxtCand := remAfterV.filter (fun u => ((IdxTree.ofArray masks).getD v 0 &&&
          (IdxTree.ofArray masks).getD u 0) != 0)
        have hDisj' : ∀ u ∈ clique ++ [v], u ∉ nxtCand := by
          intro u hu hnxt
          have hcur := List.mem_filter.mp (List.mem_filter.mp hnxt).1
          rcases List.mem_append.mp hu with huc | huv
          · exact hdisj_cur u huc hcur.1
          · simp only [List.mem_singleton] at huv; rw [huv] at hcur; simp at hcur
        have hInterEq' : interMask &&& (IdxTree.ofArray masks).getD v 0 =
            (clique ++ [v]).foldl (fun acc u => acc &&& masks[u]!) allOnes64 := by
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hInterEq,
            show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray]
        have hCover' : ∀ w ∈ S, w.1 ∈ clique ++ [v] ∨ w.1 ∈ nxtCand := by
          intro w hw
          rcases hcov_cur w hw with hwc | hwcur
          · exact Or.inl (List.mem_append_left [v] hwc)
          · by_cases hwv : w.1 = v
            · exact Or.inl (List.mem_append_right clique (by simp [hwv]))
            · apply Or.inr
              rw [List.mem_filter]
              refine ⟨List.mem_filter.mpr ⟨hwcur, by simpa using hwv⟩, ?_⟩
              rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray, IdxTree.getD_ofArray]
              exact hInter vFin hvS w hw
        have _hdec : child.nodeSize < (HmNode.commonChord cBit branches).nodeSize :=
          hsz (v, child) List.mem_cons_self
        exact checkHmNode_sound child (clique ++ [v]) (interMask &&& (IdxTree.ofArray masks).getD v 0)
          nxtCand hchild hInter hFoldZero hNodup' hCliqueIn' hDisj' hInterEq' hCover'
      · let remAfterV := curCand.filter (· != v)
        have hdisj_rem : ∀ u ∈ clique, u ∉ remAfterV := fun u hu hr =>
          hdisj_cur u hu (List.mem_filter.mp hr).1
        have hcov_rem : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ remAfterV := by
          intro w hw
          rcases hcov_cur w hw with hwc | hwcur
          · exact Or.inl hwc
          · apply Or.inr
            rw [List.mem_filter]
            refine ⟨hwcur, ?_⟩
            have hwv : w.1 ≠ v := fun heq => hvS (Fin.ext (a := w) (b := vFin) heq ▸ hw)
            simpa using hwv
        exact ih remAfterV (fun vc hvc => hsz vc (List.mem_cons_of_mem _ hvc)) hrest hdisj_rem hcov_rem
  | .chordPrune branches =>
    unfold checkHmNode at hNode
    suffices hbr : ∀ (brs : List (Nat × HmNode)) (curCand : List Nat),
        (∀ vc ∈ brs, vc.2.nodeSize < (HmNode.chordPrune branches).nodeSize) →
        checkHmNode.checkHmChordBranches masks.size (IdxTree.ofArray masks) hmBound
          clique interMask curCand brs = true →
        (∀ u ∈ clique, u ∉ curCand) →
        (∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ curCand) →
        S.card ≤ hmBound from
      hbr branches cand (fun vc hvc => HmNode.lt_brsSize_add_one branches vc hvc) hNode hDisj hCover
    intro brs
    induction brs with
    | nil =>
      intro curCand _ hbc _ hcov_cur
      unfold checkHmNode.checkHmChordBranches at hbc
      rw [candDisjointMaskFast_eq] at hbc
      exact False.elim (chord_prune_contradiction hFoldZero hInterEq hcov_cur hbc)
    | cons hd rest ih =>
      rcases hd with ⟨v, child⟩
      intro curCand hsz hbc hdisj_cur hcov_cur
      unfold checkHmNode.checkHmChordBranches at hbc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hbc
      rcases hbc with ⟨⟨hv_lt, hv_mem⟩, hchild, hrest⟩
      let vFin : Fin masks.size := ⟨v, hv_lt⟩
      by_cases hvS : vFin ∈ S
      · have hv_not_clique : v ∉ clique := fun hvc => hdisj_cur v hvc hv_mem
        have hNodup' : (clique ++ [v]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hNodup, List.nodup_singleton v, fun x hx y hy heq => ?_⟩
          simp only [List.mem_singleton] at hy
          rw [heq, hy] at hx; exact hv_not_clique hx
        have hCliqueIn' : ∀ u ∈ clique ++ [v], ∃ hu : u < masks.size, (⟨u, hu⟩ : Fin masks.size) ∈ S := by
          intro u hu
          rcases List.mem_append.mp hu with huc | huv
          · exact hCliqueIn u huc
          · simp only [List.mem_singleton] at huv; rw [huv]; exact ⟨hv_lt, hvS⟩
        let remAfterV := curCand.filter (· != v)
        let nxtCand := remAfterV.filter (fun u => ((IdxTree.ofArray masks).getD v 0 &&&
          (IdxTree.ofArray masks).getD u 0) != 0)
        have hDisj' : ∀ u ∈ clique ++ [v], u ∉ nxtCand := by
          intro u hu hnxt
          have hcur := List.mem_filter.mp (List.mem_filter.mp hnxt).1
          rcases List.mem_append.mp hu with huc | huv
          · exact hdisj_cur u huc hcur.1
          · simp only [List.mem_singleton] at huv; rw [huv] at hcur; simp at hcur
        have hInterEq' : interMask &&& (IdxTree.ofArray masks).getD v 0 =
            (clique ++ [v]).foldl (fun acc u => acc &&& masks[u]!) allOnes64 := by
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hInterEq,
            show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray]
        have hCover' : ∀ w ∈ S, w.1 ∈ clique ++ [v] ∨ w.1 ∈ nxtCand := by
          intro w hw
          rcases hcov_cur w hw with hwc | hwcur
          · exact Or.inl (List.mem_append_left [v] hwc)
          · by_cases hwv : w.1 = v
            · exact Or.inl (List.mem_append_right clique (by simp [hwv]))
            · apply Or.inr
              rw [List.mem_filter]
              refine ⟨List.mem_filter.mpr ⟨hwcur, by simpa using hwv⟩, ?_⟩
              rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray, IdxTree.getD_ofArray]
              exact hInter vFin hvS w hw
        have _hdec : child.nodeSize < (HmNode.chordPrune branches).nodeSize :=
          hsz (v, child) List.mem_cons_self
        exact checkHmNode_sound child (clique ++ [v]) (interMask &&& (IdxTree.ofArray masks).getD v 0)
          nxtCand hchild hInter hFoldZero hNodup' hCliqueIn' hDisj' hInterEq' hCover'
      · let remAfterV := curCand.filter (· != v)
        have hdisj_rem : ∀ u ∈ clique, u ∉ remAfterV := fun u hu hr =>
          hdisj_cur u hu (List.mem_filter.mp hr).1
        have hcov_rem : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ remAfterV := by
          intro w hw
          rcases hcov_cur w hw with hwc | hwcur
          · exact Or.inl hwc
          · apply Or.inr
            rw [List.mem_filter]
            refine ⟨hwcur, ?_⟩
            have hwv : w.1 ≠ v := fun heq => hvS (Fin.ext (a := w) (b := vFin) heq ▸ hw)
            simpa using hwv
        exact ih remAfterV (fun vc hvc => hsz vc (List.mem_cons_of_mem _ hvc)) hrest hdisj_rem hcov_rem
  | .branchPrune colorBound colorClasses branches =>
    unfold checkHmNode at hNode
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hNode
    rcases hNode with ⟨hbound_le, hbr⟩
    suffices hbranches : ∀ (brs : List (Nat × HmNode)) (curCand : List Nat),
        (∀ vc ∈ brs, vc.2.nodeSize < (HmNode.branchPrune colorBound colorClasses branches).nodeSize) →
        checkHmNode.checkHmColorBranches masks.size (IdxTree.ofArray masks) hmBound
          colorBound colorClasses clique interMask curCand brs = true →
        (∀ u ∈ clique, u ∉ curCand) →
        (∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ curCand) →
        S.card ≤ hmBound from
      hbranches branches cand (fun vc hvc => HmNode.lt_brsSize_add_one branches vc hvc) hbr hDisj hCover
    intro brs
    induction brs with
    | nil =>
      intro curCand _ hbc _ hcov_cur
      unfold checkHmNode.checkHmColorBranches at hbc
      have hle := checkColorClasses_card_le hbc hInter hcov_cur
      omega
    | cons hd rest ih =>
      rcases hd with ⟨v, child⟩
      intro curCand hsz hbc hdisj_cur hcov_cur
      unfold checkHmNode.checkHmColorBranches at hbc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hbc
      rcases hbc with ⟨⟨hv_lt, hv_mem⟩, hchild, hrest⟩
      let vFin : Fin masks.size := ⟨v, hv_lt⟩
      by_cases hvS : vFin ∈ S
      · have hv_not_clique : v ∉ clique := fun hvc => hdisj_cur v hvc hv_mem
        have hNodup' : (clique ++ [v]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hNodup, List.nodup_singleton v, fun x hx y hy heq => ?_⟩
          simp only [List.mem_singleton] at hy
          rw [heq, hy] at hx; exact hv_not_clique hx
        have hCliqueIn' : ∀ u ∈ clique ++ [v], ∃ hu : u < masks.size, (⟨u, hu⟩ : Fin masks.size) ∈ S := by
          intro u hu
          rcases List.mem_append.mp hu with huc | huv
          · exact hCliqueIn u huc
          · simp only [List.mem_singleton] at huv; rw [huv]; exact ⟨hv_lt, hvS⟩
        let remAfterV := curCand.filter (· != v)
        let nxtCand := remAfterV.filter (fun u => ((IdxTree.ofArray masks).getD v 0 &&&
          (IdxTree.ofArray masks).getD u 0) != 0)
        have hDisj' : ∀ u ∈ clique ++ [v], u ∉ nxtCand := by
          intro u hu hnxt
          have hcur := List.mem_filter.mp (List.mem_filter.mp hnxt).1
          rcases List.mem_append.mp hu with huc | huv
          · exact hdisj_cur u huc hcur.1
          · simp only [List.mem_singleton] at huv; rw [huv] at hcur; simp at hcur
        have hInterEq' : interMask &&& (IdxTree.ofArray masks).getD v 0 =
            (clique ++ [v]).foldl (fun acc u => acc &&& masks[u]!) allOnes64 := by
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hInterEq,
            show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray]
        have hCover' : ∀ w ∈ S, w.1 ∈ clique ++ [v] ∨ w.1 ∈ nxtCand := by
          intro w hw
          rcases hcov_cur w hw with hwc | hwcur
          · exact Or.inl (List.mem_append_left [v] hwc)
          · by_cases hwv : w.1 = v
            · exact Or.inl (List.mem_append_right clique (by simp [hwv]))
            · apply Or.inr
              rw [List.mem_filter]
              refine ⟨List.mem_filter.mpr ⟨hwcur, by simpa using hwv⟩, ?_⟩
              rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray, IdxTree.getD_ofArray]
              exact hInter vFin hvS w hw
        have _hdec : child.nodeSize < (HmNode.branchPrune colorBound colorClasses branches).nodeSize :=
          hsz (v, child) List.mem_cons_self
        exact checkHmNode_sound child (clique ++ [v]) (interMask &&& (IdxTree.ofArray masks).getD v 0)
          nxtCand hchild hInter hFoldZero hNodup' hCliqueIn' hDisj' hInterEq' hCover'
      · let remAfterV := curCand.filter (· != v)
        have hdisj_rem : ∀ u ∈ clique, u ∉ remAfterV := fun u hu hr =>
          hdisj_cur u hu (List.mem_filter.mp hr).1
        have hcov_rem : ∀ w ∈ S, w.1 ∈ clique ∨ w.1 ∈ remAfterV := by
          intro w hw
          rcases hcov_cur w hw with hwc | hwcur
          · exact Or.inl hwc
          · apply Or.inr
            rw [List.mem_filter]
            refine ⟨hwcur, ?_⟩
            have hwv : w.1 ≠ v := fun heq => hvS (Fin.ext (a := w) (b := vFin) heq ▸ hw)
            simpa using hwv
        exact ih remAfterV (fun vc hvc => hsz vc (List.mem_cons_of_mem _ hvc)) hrest hdisj_rem hcov_rem
termination_by node.nodeSize
decreasing_by all_goals assumption

/-- Hilton-Milner non-star cardinality soundness for `checkHmCert`. -/
theorem hmCert_card_le (masks : Array UInt64) (perms : List (Array Nat))
    (hmBound : Nat) (stages : List HmOrbitStage)
    (hCert : checkHmCert masks perms hmBound stages = true)
    (S : Finset (Fin masks.size)) (hNonempty : S.Nonempty)
    (hInter : ∀ u ∈ S, ∀ v ∈ S, ((masks[u.1]! &&& masks[v.1]!) != 0) = true)
    (hNonStar : (S.fold (fun a c : UInt64 => a &&& c) 0xFFFFFFFFFFFFFFFF (fun u => masks[u.1]!) == 0) = true) :
    S.card ≤ hmBound := by
  have hFoldZero : S.fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) = 0 := by
    simpa [allOnes64, beq_iff_eq] using hNonStar
  unfold checkHmCert at hCert
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hCert
  rcases hCert with ⟨⟨hperms, hstage_cov⟩, hstages⟩
  let M := masks.size
  let masksTree := IdxTree.ofArray masks
  let pTrees := perms.map IdxTree.ofArray
  suffices hloop : ∀ (sts : List HmOrbitStage) (avail : List Nat) (T : Finset (Fin M)),
      checkHmStages M masksTree pTrees hmBound avail sts = true →
      T.Nonempty →
      (∀ u ∈ T, ∀ v ∈ T, ((masks[u.1]! &&& masks[v.1]!) != 0) = true) →
      T.fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) = 0 →
      (∀ w ∈ T, w.1 ∈ avail) →
      (∀ u ∈ avail, ∃ st ∈ sts, u ∈ st.orbitMembers) →
      (∀ p ∈ perms, ∀ (f : Fin M → Fin M), Function.Bijective f →
        (∀ i : Fin M, (f i).1 = p[i.1]!) → ∀ x : Fin M, (f x).1 ∈ avail ↔ x.1 ∈ avail) →
      T.card ≤ hmBound by
    apply hloop stages (List.range M) S hstages hNonempty hInter hFoldZero
    · intro w _; exact List.mem_range.mpr w.2
    · intro u hu; exact hstage_cov u hu
    · intro _ _ f _ _ x; simp [(f x).2, x.2]
  intro sts
  induction sts with
  | nil =>
    intro avail T _ hT_ne _ _ hT_avail havail_cov _
    rcases hT_ne with ⟨w, hw⟩
    rcases havail_cov w.1 (hT_avail w hw) with ⟨_, hmem_nil, _⟩
    cases hmem_nil
  | cons st rest ih =>
    intro avail T hst hT_ne hT_inter hT_fold hT_avail havail_cov havail_inv
    unfold checkHmStages at hst
    simp only [Bool.and_eq_true, List.contains_eq_mem, List.all_eq_true, List.any_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hst
    rcases hst with ⟨⟨⟨⟨⟨hrep_lt, _⟩, _⟩, horb_closed⟩, horb_trans⟩, hroot, hrest⟩
    by_cases hhit : ∃ u ∈ T, u.1 ∈ st.orbitMembers
    · rcases hhit with ⟨u0, hu0_T, hu0_orb⟩
      rcases horb_trans u0.1 hu0_orb with ⟨pt, hpt_mem, hpt_eq⟩
      rcases List.mem_map.mp hpt_mem with ⟨p, hp_mem, rfl⟩
      rcases hperms p hp_mem with ⟨hbij_raw, hsc_raw⟩
      rcases checkPermBijection_spec hbij_raw with ⟨hsize, _, f, hf_bij, hf_eq⟩
      have ⟨hadj, hpres_zero⟩ := checkPermStarCover_spec hsize hsc_raw
      let T' := T.image f
      have hcard_eq : T'.card = T.card := Finset.card_image_of_injective T hf_bij.1
      have hrep_Fin_eq : f u0 = ⟨st.rep, hrep_lt⟩ := by
        apply Fin.ext
        rw [hf_eq u0]
        rw [show (0 : Nat) = default from rfl, IdxTree.getD_ofArray] at hpt_eq
        exact hpt_eq
      have hrep_in_T' : (⟨st.rep, hrep_lt⟩ : Fin M) ∈ T' := by
        rw [← hrep_Fin_eq]; exact Finset.mem_image_of_mem f hu0_T
      have hT'_inter : ∀ a ∈ T', ∀ b ∈ T', ((masks[a.1]! &&& masks[b.1]!) != 0) = true := by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        rw [hf_eq x, hf_eq y, hadj x y]
        exact hT_inter x hx y hy
      have hT'_zero : T'.fold (fun a c : UInt64 => a &&& c) allOnes64 (fun u => masks[u.1]!) = 0 :=
        hpres_zero f hf_eq T hT_fold
      let initCand := avail.filter (fun u =>
        u != st.rep && (masksTree.getD st.rep 0 &&& masksTree.getD u 0) != 0)
      have hCover_init : ∀ w ∈ T', w.1 ∈ [st.rep] ∨ w.1 ∈ initCand := by
        intro w hw
        by_cases hw_rep : w.1 = st.rep
        · exact Or.inl (by simp [hw_rep])
        · apply Or.inr
          rw [List.mem_filter]
          rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
          have hfx_avail : (f x).1 ∈ avail :=
            (havail_inv p hp_mem f hf_bij hf_eq x).mpr (hT_avail x hx)
          refine ⟨hfx_avail, ?_⟩
          simp only [Bool.and_eq_true]
          refine ⟨by simpa using hw_rep, ?_⟩
          rw [show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray, IdxTree.getD_ofArray]
          exact hT'_inter ⟨st.rep, hrep_lt⟩ hrep_in_T' (f x) hw
      have hInterEq_init : masksTree.getD st.rep 0 =
          [st.rep].foldl (fun acc u => acc &&& masks[u]!) allOnes64 := by
        simp only [List.foldl_cons, List.foldl_nil, masksTree,
          show (0 : UInt64) = default from rfl, IdxTree.getD_ofArray]
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro b hb
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, allOnes64_getLsbD b hb, Bool.true_and]
      have hle := checkHmNode_sound st.rootTree [st.rep] (masksTree.getD st.rep 0) initCand
        hroot hT'_inter hT'_zero (List.nodup_singleton st.rep)
        (fun u hu => by
          simp only [List.mem_singleton] at hu
          rw [hu]; exact ⟨hrep_lt, hrep_in_T'⟩)
        (fun u hu hc => by
          simp only [List.mem_singleton] at hu
          rw [hu] at hc
          have := (List.mem_filter.mp hc).2
          simp at this)
        hInterEq_init hCover_init
      omega
    · simp only [not_exists, not_and] at hhit
      let nextAvail := avail.filter (fun u => !st.orbitMembers.contains u)
      apply ih nextAvail T hrest hT_ne hT_inter hT_fold
      · intro w hw
        rw [List.mem_filter]
        exact ⟨hT_avail w hw, by simp [List.contains_eq_mem, hhit w hw]⟩
      · intro u hu
        have ⟨hu_av, hu_not⟩ := List.mem_filter.mp hu
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hu_not
        rcases havail_cov u hu_av with ⟨st', hst'_mem, hu_st'⟩
        rcases List.mem_cons.mp hst'_mem with rfl | hst'_rest
        · exact absurd hu_st' hu_not
        · exact ⟨st', hst'_rest, hu_st'⟩
      · intro p hp_mem f hf_bij hf_eq x
        have hpt_mem : IdxTree.ofArray p ∈ pTrees := List.mem_map_of_mem hp_mem
        have horb_iff : (f x).1 ∈ st.orbitMembers ↔ x.1 ∈ st.orbitMembers := by
          apply orbit_perm_iff_of_closed f hf_bij.1 st.orbitMembers
          intro z hz
          have hcl := horb_closed (IdxTree.ofArray p) hpt_mem z.1 hz
          rw [show (0 : Nat) = default from rfl, IdxTree.getD_ofArray, ← hf_eq z] at hcl
          exact hcl
        simp only [nextAvail, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not]
        rw [havail_inv p hp_mem f hf_bij hf_eq x, horb_iff]

/-! ### Pentagon (`n = 5`) Kernel Smoke Tests -/

private def smokeMasks5 : Array UInt64 := #[5, 10, 20, 9, 18]

private def smokePerms5 : List (Array Nat) :=
  [#[0, 1, 2, 3, 4], #[1, 2, 3, 4, 0], #[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2], #[4, 0, 1, 2, 3]]

private def smokeEkrStages5 : List OrbitStage :=
  [{ rep := 0
     orbitMembers := [0, 1, 2, 3, 4]
     rootTree := .branchPrune 0 [] [(2, .leaf (some 2)), (3, .leaf (some 0))] }]

private def smokeHmStages5 : List HmOrbitStage :=
  [{ rep := 0
     orbitMembers := [0, 1, 2, 3, 4]
     rootTree := .commonChord 0 [(2, .leaf)] }]

private theorem smoke_ekr5_cert :
    checkEkrCert smokeMasks5 [0, 1, 2, 3, 4] smokePerms5 2 smokeEkrStages5 = true := by
  decide +kernel

private theorem smoke_ekr5_card (S : Finset (Fin smokeMasks5.size))
    (h : ∀ u ∈ S, ∀ v ∈ S, ((smokeMasks5[u.1]! &&& smokeMasks5[v.1]!) != 0) = true) :
    S.card ≤ 2 :=
  ekrCert_card_le smokeMasks5 [0, 1, 2, 3, 4] smokePerms5 2 smokeEkrStages5 smoke_ekr5_cert S h

private theorem smoke_ekr5_earStar (S : Finset (Fin smokeMasks5.size))
    (h : ∀ u ∈ S, ∀ v ∈ S, ((smokeMasks5[u.1]! &&& smokeMasks5[v.1]!) != 0) = true)
    (hc : S.card = 2) :
    ∃ e ∈ ([0, 1, 2, 3, 4] : List Nat), ∀ v : Fin smokeMasks5.size,
      v ∈ S ↔ (((smokeMasks5[v.1]! >>> e) &&& 1) == 1) = true :=
  ekrCert_eq_target_imp_earStar smokeMasks5 [0, 1, 2, 3, 4] smokePerms5 2 smokeEkrStages5
    smoke_ekr5_cert (by decide) S h hc

private theorem smoke_hm5_cert :
    checkHmCert smokeMasks5 smokePerms5 1 smokeHmStages5 = true := by
  decide +kernel

private theorem smoke_hm5_card (S : Finset (Fin smokeMasks5.size)) (hne : S.Nonempty)
    (h : ∀ u ∈ S, ∀ v ∈ S, ((smokeMasks5[u.1]! &&& smokeMasks5[v.1]!) != 0) = true)
    (hns : (S.fold (fun a c : UInt64 => a &&& c) 0xFFFFFFFFFFFFFFFF (fun u => smokeMasks5[u.1]!) == 0) = true) :
    S.card ≤ 1 :=
  hmCert_card_le smokeMasks5 smokePerms5 1 smokeHmStages5 smoke_hm5_cert S hne h hns


end KalaiMeagher
