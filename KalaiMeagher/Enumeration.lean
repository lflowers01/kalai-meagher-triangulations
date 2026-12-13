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
# Pruning Triangulation Enumeration, Soundness/Completeness Bridge, and `UInt64` Bitmasks

This module builds the kernel-verified enumeration of convex `n`-gon triangulations and connects
three representations:

1. **Mathematical specification (`IsTriangulation n T`):** `Finset (ℕ × ℕ)` of `n - 3` pairwise
   non-crossing chords.
2. **Pruning chord-extension recursion (`triangulationsList n` / `triangulationsFinset n`):**
   Enumerates non-crossing chord subsets of size `n - 3` over `chordsList n` while pruning
   crossing chords and short suffixes. `mem_triangulationsFinset_iff` is proved for all `n : ℕ`
   by structural induction with zero brute force.
3. **Indexed `UInt64` chord bitmasks (`triMasks n : Array UInt64`):** Maps chord sets
   homomorphically `(∅, ∪, ∩) ↦ (0, |||, &&&)` for `(chordsList n).length ≤ 64` (`n ≤ 12`),
   providing explicit computable bijections `triMasksEquiv` and `triMasksTriangulationEquiv`
   together with `O(1)` bitwise intersection and ear-membership equivalences, plus kernel-checked
   Catalan counts for `4 ≤ n ≤ 10`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace KalaiMeagher

/-! ## 1. Canonical Chord and Ear Lists -/

private theorem not_eq_true_iff (b : Bool) : (!b) = true ↔ ¬ (b = true) := by
  cases b <;> decide

private theorem blt_eq_false_iff {a b : ℕ} : Nat.blt a b = false ↔ ¬ a < b := by
  rw [← Nat.blt_eq]
  cases Nat.blt a b <;> decide

/-- Pure-`Bool` test for `IsChord` (avoids `Decidable` proof terms during kernel reduction). -/
def isChordBool (n : ℕ) (c : ℕ × ℕ) : Bool :=
  Nat.ble (c.1 + 2) c.2 && Nat.blt c.2 n && !(c.1 == 0 && c.2 == n - 1)

/-- Pure-`Bool` test for `Crosses` (avoids `Decidable` proof terms during kernel reduction). -/
def crossesBool (c d : ℕ × ℕ) : Bool :=
  (Nat.blt c.1 d.1 && Nat.blt d.1 c.2 && Nat.blt c.2 d.2) ||
  (Nat.blt d.1 c.1 && Nat.blt c.1 d.2 && Nat.blt d.2 c.2)

/-- Pure-`Bool` test for `IsEar` (avoids `Decidable` proof terms during kernel reduction). -/
def isEarBool (n : ℕ) (c : ℕ × ℕ) : Bool :=
  isChordBool n c &&
  (c.2 == c.1 + 2 || (c.1 == 0 && c.2 == n - 2) || (c.1 == 1 && c.2 == n - 1))

@[simp]
theorem isChordBool_eq_true_iff (n : ℕ) (c : ℕ × ℕ) : isChordBool n c = true ↔ IsChord n c := by
  unfold isChordBool IsChord
  simp only [Bool.and_eq_true, not_eq_true_iff, Nat.ble_eq, Nat.blt_eq, beq_iff_eq, and_assoc]

@[simp]
theorem crossesBool_eq_true_iff (c d : ℕ × ℕ) : crossesBool c d = true ↔ Crosses c d := by
  unfold crossesBool Crosses
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, and_assoc]

@[simp]
theorem crossesBool_eq_false_iff (c d : ℕ × ℕ) : crossesBool c d = false ↔ ¬ Crosses c d := by
  rw [← crossesBool_eq_true_iff]
  cases crossesBool c d <;> decide

@[simp]
theorem isEarBool_eq_true_iff (n : ℕ) (c : ℕ × ℕ) : isEarBool n c = true ↔ IsEar n c := by
  unfold isEarBool IsEar
  simp only [Bool.and_eq_true, Bool.or_eq_true, isChordBool_eq_true_iff, beq_iff_eq, or_assoc]

/-- Chords `(i, j)` of the `n`-gon with fixed left endpoint `i`, in ascending order of `j`. -/
def chordsFrom (n i : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).filter (fun j => Nat.ble (i + 2) j && !(i == 0 && j == n - 1))).map
    (fun j => (i, j))

/-- Canonical lexicographically ordered list of all chords of the `n`-gon.
Matches `[(i, j) for i in range(n) for j in range(i + 2, n) if not (i == 0 and j == n - 1)]`. -/
def chordsList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap (chordsFrom n)

theorem mem_chordsFrom_iff {n i : ℕ} {c : ℕ × ℕ} :
    c ∈ chordsFrom n i ↔ c.1 = i ∧ IsChord n c := by
  rcases c with ⟨a, b⟩
  simp only [chordsFrom, IsChord, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, not_eq_true_iff, Nat.ble_eq, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hjn, hij, hnot⟩, rfl, rfl⟩
    exact ⟨rfl, hij, hjn, hnot⟩
  · rintro ⟨rfl, hij, hbn, hnot⟩
    exact ⟨b, ⟨hbn, hij, hnot⟩, rfl, rfl⟩

theorem mem_chordsList_iff (n : ℕ) (c : ℕ × ℕ) : c ∈ chordsList n ↔ IsChord n c := by
  simp only [chordsList, List.mem_flatMap, List.mem_range, mem_chordsFrom_iff]
  constructor
  · rintro ⟨_, _, _, hc⟩
    exact hc
  · intro hc
    exact ⟨c.1, hc.fst_lt, rfl, hc⟩

private theorem nodup_append_of_disjoint {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a as ih =>
    rw [List.cons_append, List.nodup_cons]
    rcases List.nodup_cons.mp h₁ with ⟨ha, has⟩
    refine ⟨?_, ih has (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
    rw [List.mem_append]
    rintro (hmem | hmem)
    · exact ha hmem
    · exact hd a List.mem_cons_self hmem

private theorem nodup_map_on {α β : Type*} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih has (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rw [List.mem_map]
    rintro ⟨b, hb, hfb⟩
    have hab := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    exact ha (hab ▸ hb)

theorem chordsFrom_nodup (n i : ℕ) : (chordsFrom n i).Nodup :=
  nodup_map_on (List.nodup_range.filter _) (fun _ _ _ _ h => (Prod.mk.inj h).2)

private theorem flatMap_chordsFrom_nodup (n : ℕ) : ∀ {is : List ℕ}, is.Nodup →
    (is.flatMap (chordsFrom n)).Nodup
  | [], _ => List.Pairwise.nil
  | i :: is, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hi, his⟩
    rw [List.flatMap_cons]
    refine nodup_append_of_disjoint (chordsFrom_nodup n i) (flatMap_chordsFrom_nodup n his) ?_
    intro c hci hcis
    have hfst : c.1 = i := (mem_chordsFrom_iff.mp hci).1
    rw [List.mem_flatMap] at hcis
    rcases hcis with ⟨j, hj_mem, hcj⟩
    have hfst' : c.1 = j := (mem_chordsFrom_iff.mp hcj).1
    exact hi (hfst.symm.trans hfst' ▸ hj_mem)

theorem chordsList_nodup (n : ℕ) : (chordsList n).Nodup :=
  flatMap_chordsFrom_nodup n List.nodup_range

/-- Finite set of all chords of the `n`-gon. -/
def allChords (n : ℕ) : Finset (ℕ × ℕ) :=
  ⟨Multiset.ofList (chordsList n), Multiset.coe_nodup.mpr (chordsList_nodup n)⟩

@[simp]
theorem mem_allChords_iff (n : ℕ) (c : ℕ × ℕ) : c ∈ allChords n ↔ IsChord n c := by
  simp [allChords, mem_chordsList_iff]

/-- Canonical ordered list of all ears of the `n`-gon. -/
def earsList (n : ℕ) : List (ℕ × ℕ) :=
  (chordsList n).filter (isEarBool n)

theorem earsList_nodup (n : ℕ) : (earsList n).Nodup :=
  (chordsList_nodup n).filter _

theorem mem_earsList_iff (n : ℕ) (e : ℕ × ℕ) : e ∈ earsList n ↔ IsEar n e := by
  simp only [earsList, List.mem_filter, mem_chordsList_iff, isEarBool_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.isChord, h⟩⟩

/-- Finite set of all ears of the `n`-gon. -/
def allEars (n : ℕ) : Finset (ℕ × ℕ) :=
  ⟨Multiset.ofList (earsList n), Multiset.coe_nodup.mpr (earsList_nodup n)⟩

@[simp]
theorem mem_allEars_iff (n : ℕ) (e : ℕ × ℕ) : e ∈ allEars n ↔ IsEar n e := by
  simp [allEars, mem_earsList_iff]

/-! ## 2. Pruning Non-Crossing Chord-Extension Recursion & Bridge Theorem -/

/-- Fuel-driven structural recursion enumerating all `k`-element pairwise non-crossing sublists of
`rem`, pruning whenever remaining chords cannot reach `k` or `k = 0`. Uses pure-`Bool` length
and crossing guards for fast kernel reduction. -/
def nonCrossingSubsetsAux : ℕ → ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, [] => []
  | fuel + 1, k + 1, c :: rest =>
    if Nat.blt rest.length k then
      []
    else
      let compat := rest.filter (fun d => !crossesBool c d)
      (if Nat.blt compat.length k then [] else (nonCrossingSubsetsAux fuel k compat).map (c :: ·)) ++
      (if Nat.blt rest.length (k + 1) then [] else nonCrossingSubsetsAux fuel (k + 1) rest)

/-- All `k`-element pairwise non-crossing sublists of `rem`. -/
def nonCrossingSubsets (k : ℕ) (rem : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  nonCrossingSubsetsAux rem.length k rem

/-- All triangulations of the `n`-gon as canonical ordered chord lists of length `n - 3`. -/
def triangulationsList (n : ℕ) : List (List (ℕ × ℕ)) :=
  nonCrossingSubsets (n - 3) (chordsList n)

private theorem sublist_filter_iff {α : Type*} (p : α → Bool) {L rem : List α} :
    L.Sublist (rem.filter p) ↔ L.Sublist rem ∧ ∀ x ∈ L, p x = true := by
  induction rem generalizing L with
  | nil =>
    simp only [List.filter_nil, List.sublist_nil]
    constructor
    · rintro rfl
      exact ⟨rfl, by simp⟩
    · rintro ⟨rfl, _⟩
      rfl
  | cons a rest ih =>
    cases hp : p a
    · have hnp : ¬ p a = true := by simp [hp]
      simp only [List.filter_cons_of_neg hnp, ih, List.sublist_cons_iff]
      constructor
      · rintro ⟨hsub, hall⟩
        exact ⟨Or.inl hsub, hall⟩
      · rintro ⟨hsub | ⟨L', rfl, _⟩, hall⟩
        · exact ⟨hsub, hall⟩
        · have ha := hall a List.mem_cons_self
          rw [hp] at ha
          cases ha
    · simp only [List.filter_cons_of_pos hp, List.sublist_cons_iff, ih]
      constructor
      · rintro (⟨hsub, hall⟩ | ⟨L', rfl, hsub, hall⟩)
        · exact ⟨Or.inl hsub, hall⟩
        · refine ⟨Or.inr ⟨L', rfl, hsub⟩, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hp
          · exact hall x hx'
      · rintro ⟨hsub | ⟨L', rfl, hsub⟩, hall⟩
        · exact Or.inl ⟨hsub, hall⟩
        · exact Or.inr ⟨L', rfl, hsub, fun x hx => hall x (List.mem_cons_of_mem a hx)⟩

theorem mem_nonCrossingSubsetsAux_iff {fuel k : ℕ} {rem L : List (ℕ × ℕ)}
    (hfuel : rem.length ≤ fuel) :
    L ∈ nonCrossingSubsetsAux fuel k rem ↔
      L.Sublist rem ∧ L.Pairwise (fun c d => ¬ Crosses c d) ∧ L.length = k := by
  induction fuel generalizing k rem L with
  | zero =>
    cases rem with
    | nil =>
      cases k with
      | zero =>
        simp only [nonCrossingSubsetsAux, List.mem_singleton, List.sublist_nil]
        constructor
        · rintro rfl
          exact ⟨rfl, List.Pairwise.nil, rfl⟩
        · rintro ⟨rfl, _, _⟩
          rfl
      | succ k' =>
        simp only [nonCrossingSubsetsAux, List.not_mem_nil, List.sublist_nil, false_iff]
        rintro ⟨rfl, _, hlen⟩
        cases hlen
    | cons c rest =>
      simp at hfuel
  | succ fuel ih =>
    cases k with
    | zero =>
      simp only [nonCrossingSubsetsAux, List.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl
        exact ⟨List.nil_sublist rem, List.Pairwise.nil, rfl⟩
      · rintro ⟨_, _, rfl⟩
        rfl
    | succ k =>
      cases rem with
      | nil =>
        simp only [nonCrossingSubsetsAux, List.not_mem_nil, List.sublist_nil, false_iff]
        rintro ⟨rfl, _, hlen⟩
        cases hlen
      | cons c rest =>
        have hrest_fuel : rest.length ≤ fuel := Nat.le_of_succ_le_succ hfuel
        let compat := rest.filter (fun d => !crossesBool c d)
        have hcompat_fuel : compat.length ≤ fuel :=
          Nat.le_trans (List.length_filter_le _ _) hrest_fuel
        simp only [nonCrossingSubsetsAux]
        cases hshort : Nat.blt rest.length k
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
          have hwith :
              (L ∈ if Nat.blt compat.length k then []
                   else (nonCrossingSubsetsAux fuel k compat).map (c :: ·)) ↔
                ∃ L', L = c :: L' ∧ L'.Sublist compat ∧
                  L'.Pairwise (fun x y => ¬ Crosses x y) ∧ L'.length = k := by
            cases hcshort : Nat.blt compat.length k
            · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map]
              constructor
              · rintro ⟨L', hmem, rfl⟩
                rcases (ih hcompat_fuel).mp hmem with ⟨hsub, hpw, hlen⟩
                exact ⟨L', rfl, hsub, hpw, hlen⟩
              · rintro ⟨L', rfl, hsub, hpw, hlen⟩
                exact ⟨L', (ih hcompat_fuel).mpr ⟨hsub, hpw, hlen⟩, rfl⟩
            · have hclt : compat.length < k := by simpa using hcshort
              simp only [↓reduceIte, List.not_mem_nil, false_iff]
              rintro ⟨L', _, hsub, _, hlen⟩
              have hle := hsub.length_le
              omega
          have hwithout :
              (L ∈ if Nat.blt rest.length (k + 1) then []
                   else nonCrossingSubsetsAux fuel (k + 1) rest) ↔
                L.Sublist rest ∧ L.Pairwise (fun x y => ¬ Crosses x y) ∧ L.length = k + 1 := by
            cases hrshort : Nat.blt rest.length (k + 1)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih hrest_fuel
            · have hrlt : rest.length < k + 1 := by simpa using hrshort
              simp only [↓reduceIte, List.not_mem_nil, false_iff]
              rintro ⟨hsub, _, hlen⟩
              have hle := hsub.length_le
              omega
          rw [hwith, hwithout, List.sublist_cons_iff]
          constructor
          · rintro (⟨L', rfl, hsub, hpw, hlen⟩ | ⟨hsub, hpw, hlen⟩)
            · rcases (sublist_filter_iff _).mp hsub with ⟨hsub_rest, hall⟩
              refine ⟨Or.inr ⟨L', rfl, hsub_rest⟩, List.pairwise_cons.mpr ⟨?_, hpw⟩, by simp [hlen]⟩
              intro d hd
              have hbd := hall d hd
              rw [not_eq_true_iff, crossesBool_eq_true_iff] at hbd
              exact hbd
            · exact ⟨Or.inl hsub, hpw, hlen⟩
          · rintro ⟨hsub | ⟨L', rfl, hsub_rest⟩, hpw, hlen⟩
            · exact Or.inr ⟨hsub, hpw, hlen⟩
            · rcases List.pairwise_cons.mp hpw with ⟨hall, hpw'⟩
              have hlen' : L'.length = k := Nat.succ.inj hlen
              have hsub_compat : L'.Sublist compat := by
                refine (sublist_filter_iff _).mpr ⟨hsub_rest, ?_⟩
                intro d hd
                rw [not_eq_true_iff, crossesBool_eq_true_iff]
                exact hall d hd
              exact Or.inl ⟨L', rfl, hsub_compat, hpw', hlen'⟩
        · have hlt : rest.length < k := by simpa using hshort
          simp only [↓reduceIte, List.not_mem_nil, false_iff]
          rintro ⟨hsub, _, hlen⟩
          have hle := hsub.length_le
          simp only [List.length_cons] at hle
          omega

theorem mem_nonCrossingSubsets_iff (k : ℕ) (rem L : List (ℕ × ℕ)) :
    L ∈ nonCrossingSubsets k rem ↔
      L.Sublist rem ∧ L.Pairwise (fun c d => ¬ Crosses c d) ∧ L.length = k :=
  mem_nonCrossingSubsetsAux_iff (Nat.le_refl _)

theorem nonCrossingSubsetsAux_nodup {fuel k : ℕ} {rem : List (ℕ × ℕ)}
    (hfuel : rem.length ≤ fuel) (hnd : rem.Nodup) :
    (nonCrossingSubsetsAux fuel k rem).Nodup := by
  induction fuel generalizing k rem with
  | zero =>
    cases rem <;> cases k <;> simp [nonCrossingSubsetsAux]
  | succ fuel ih =>
    cases k with
    | zero => simp [nonCrossingSubsetsAux]
    | succ k =>
      cases rem with
      | nil => simp [nonCrossingSubsetsAux]
      | cons c rest =>
        rcases List.nodup_cons.mp hnd with ⟨hc_not_mem, hnd_rest⟩
        have hrest_fuel : rest.length ≤ fuel := Nat.le_of_succ_le_succ hfuel
        let compat := rest.filter (fun d => !crossesBool c d)
        have hcompat_fuel : compat.length ≤ fuel :=
          Nat.le_trans (List.length_filter_le _ _) hrest_fuel
        have hnd_compat : compat.Nodup := hnd_rest.filter _
        have hmap_nd : ((nonCrossingSubsetsAux fuel k compat).map (c :: ·)).Nodup :=
          nodup_map_on (ih hcompat_fuel hnd_compat) (fun _ _ _ _ h => (List.cons.inj h).2)
        simp only [nonCrossingSubsetsAux]
        cases h₁ : Nat.blt rest.length k
        · cases h₂ : Nat.blt compat.length k <;> cases h₃ : Nat.blt rest.length (k + 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine nodup_append_of_disjoint hmap_nd (ih hrest_fuel hnd_rest) ?_
            intro L hwith hwithout
            rw [List.mem_map] at hwith
            rcases hwith with ⟨L', _, rfl⟩
            have hsub : (c :: L').Sublist rest :=
              ((mem_nonCrossingSubsetsAux_iff hrest_fuel).mp hwithout).1
            exact hc_not_mem (hsub.subset List.mem_cons_self)
          · simpa using hmap_nd
          · simpa using ih hrest_fuel hnd_rest
          · simp
        · simp

theorem triangulationsList_nodup (n : ℕ) : (triangulationsList n).Nodup :=
  nonCrossingSubsetsAux_nodup (Nat.le_refl _) (chordsList_nodup n)

private theorem sublist_eq_of_mem_iff {α : Type*} {rem L₁ L₂ : List α}
    (hnd : rem.Nodup) (h₁ : L₁.Sublist rem) (h₂ : L₂.Sublist rem)
    (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction rem generalizing L₁ L₂ with
  | nil =>
    rw [List.sublist_nil.mp h₁, List.sublist_nil.mp h₂]
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    rcases List.sublist_cons_iff.mp h₁ with h₁' | ⟨L₁', rfl, h₁'⟩
    · rcases List.sublist_cons_iff.mp h₂ with h₂' | ⟨L₂', rfl, h₂'⟩
      · exact ih hrest h₁' h₂' heq
      · have ha₁ : a ∈ L₁ := (heq a).mpr List.mem_cons_self
        exact absurd (h₁'.subset ha₁) ha
    · rcases List.sublist_cons_iff.mp h₂ with h₂' | ⟨L₂', rfl, h₂'⟩
      · have ha₂ : a ∈ L₂ := (heq a).mp List.mem_cons_self
        exact absurd (h₂'.subset ha₂) ha
      · congr 1
        refine ih hrest h₁' h₂' ?_
        intro x
        by_cases hxa : x = a
        · subst hxa
          exact ⟨fun hx => absurd (h₁'.subset hx) ha, fun hx => absurd (h₂'.subset hx) ha⟩
        · have hcons := heq x
          simp only [List.mem_cons, hxa, false_or] at hcons
          exact hcons

theorem triangulationsList_map_toFinset_nodup (n : ℕ) :
    ((triangulationsList n).map List.toFinset).Nodup := by
  refine nodup_map_on (triangulationsList_nodup n) ?_
  intro L₁ hL₁ L₂ hL₂ hfeq
  have hsub₁ := ((mem_nonCrossingSubsets_iff _ _ _).mp hL₁).1
  have hsub₂ := ((mem_nonCrossingSubsets_iff _ _ _).mp hL₂).1
  refine sublist_eq_of_mem_iff (chordsList_nodup n) hsub₁ hsub₂ ?_
  intro x
  have hmem := Finset.ext_iff.mp hfeq x
  simpa only [List.mem_toFinset] using hmem

/-- Finite set of all triangulations of the `n`-gon, built without quadratic `Finset` deduplication
using the proved `Nodup` invariant of `(triangulationsList n).map List.toFinset`. -/
def triangulationsFinset (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ⟨Multiset.ofList ((triangulationsList n).map List.toFinset),
    Multiset.coe_nodup.mpr (triangulationsList_map_toFinset_nodup n)⟩

private theorem pairwise_of_forall_mem {α : Type*} {R : α → α → Prop} {L : List α}
    (h : ∀ x ∈ L, ∀ y ∈ L, R x y) : L.Pairwise R := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    exact List.pairwise_cons.mpr ⟨fun y hy => h a List.mem_cons_self y (List.mem_cons_of_mem a hy),
      ih (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩

private theorem pairwise_rel_of_mem {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {x y}, R x y → R y x) {L : List α} (hpw : L.Pairwise R)
    {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : R x y := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    rcases List.pairwise_cons.mp hpw with ⟨ha, hpw'⟩
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact ha y hy'
    · exact hsym (ha x hx')
    · exact ih hpw' hx' hy'

/-- **Soundness and Completeness Bridge Theorem:**
`T` belongs to `triangulationsFinset n` if and only if `IsTriangulation n T`, for all `n : ℕ`. -/
theorem mem_triangulationsFinset_iff (n : ℕ) (T : Finset (ℕ × ℕ)) :
    T ∈ triangulationsFinset n ↔ IsTriangulation n T := by
  simp only [triangulationsFinset, Finset.mem_mk, Multiset.mem_coe, List.mem_map]
  constructor
  · rintro ⟨L, hL, rfl⟩
    rcases (mem_nonCrossingSubsets_iff (n - 3) (chordsList n) L).mp hL with ⟨hsub, hpw, hlen⟩
    have hndL : L.Nodup := (chordsList_nodup n).sublist hsub
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_toFinset] at hc
      exact (mem_chordsList_iff n c).mp (hsub.subset hc)
    · intro c hc d hd
      rw [List.mem_toFinset] at hc hd
      by_cases hcd : c = d
      · subst hcd
        exact Crosses.irrefl c
      · exact pairwise_rel_of_mem (fun h => mt Crosses.symm h) hpw hc hd hcd
    · rw [List.toFinset_card_of_nodup hndL, hlen]
  · rintro ⟨hch, hnc, hcard⟩
    let L := (chordsList n).filter (fun c => decide (c ∈ T))
    have hsub : L.Sublist (chordsList n) := List.filter_sublist
    have hndL : L.Nodup := (chordsList_nodup n).sublist hsub
    have hto : L.toFinset = T := by
      ext c
      simp only [L, List.mem_toFinset, List.mem_filter, mem_chordsList_iff, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hch c h, h⟩⟩
    have hlen : L.length = n - 3 := by
      rw [← List.toFinset_card_of_nodup hndL, hto, hcard]
    have hpw : L.Pairwise (fun c d => ¬ Crosses c d) := by
      refine pairwise_of_forall_mem ?_
      intro c hc d hd
      have hcT : c ∈ T := by
        rw [← hto, List.mem_toFinset]
        exact hc
      have hdT : d ∈ T := by
        rw [← hto, List.mem_toFinset]
        exact hd
      exact hnc c hcT d hdT
    exact ⟨L, (mem_nonCrossingSubsets_iff (n - 3) (chordsList n) L).mpr ⟨hsub, hpw, hlen⟩, hto⟩

/-- Computable ear-star family `(triangulationsFinset n).filter (e ∈ ·)`. -/
def earStarFinset (n : ℕ) (e : ℕ × ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (triangulationsFinset n).filter (e ∈ ·)

theorem isEarStar_iff_eq_earStarFinset (n : ℕ) (e : ℕ × ℕ) (ℱ : Finset (Finset (ℕ × ℕ))) :
    IsEarStar n e ℱ ↔ IsEar n e ∧ ℱ = earStarFinset n e := by
  unfold IsEarStar earStarFinset
  rw [Finset.ext_iff]
  simp only [Finset.mem_filter, mem_triangulationsFinset_iff]

theorem isEarStar_earStarFinset {n : ℕ} {e : ℕ × ℕ} (he : IsEar n e) :
    IsEarStar n e (earStarFinset n e) :=
  (isEarStar_iff_eq_earStarFinset n e _).mpr ⟨he, rfl⟩

/-- Constructive `Decidable` instance for `IsEarStar`. -/
instance instDecidableIsEarStar (n : ℕ) (e : ℕ × ℕ) (ℱ : Finset (Finset (ℕ × ℕ))) :
    Decidable (IsEarStar n e ℱ) :=
  decidable_of_iff (IsEar n e ∧ ℱ = earStarFinset n e)
    (isEarStar_iff_eq_earStarFinset n e ℱ).symm

/-! ## 3. `UInt64` Chord-Bitmask Algebra and `triMasks` Bijection -/

/-- Bitmask with bit `i` set (`1 <<< i`). -/
def chordBit (i : ℕ) : UInt64 :=
  (1 : UInt64) <<< i.toUInt64

/-- Test bit `i` of a `UInt64` mask. -/
def testBit64 (m : UInt64) (i : ℕ) : Bool :=
  m.toBitVec.getLsbD i

private theorem uint64_ext_bits {a b : UInt64} (h : ∀ j < 64, testBit64 a j = testBit64 b j) :
    a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq_iff.mpr h)

@[simp]
theorem testBit64_zero (j : ℕ) : testBit64 0 j = false :=
  BitVec.getLsbD_zero

@[simp]
theorem testBit64_or (a b : UInt64) (j : ℕ) :
    testBit64 (a ||| b) j = (testBit64 a j || testBit64 b j) :=
  BitVec.getLsbD_or

@[simp]
theorem testBit64_and (a b : UInt64) (j : ℕ) :
    testBit64 (a &&& b) j = (testBit64 a j && testBit64 b j) :=
  BitVec.getLsbD_and

private theorem chordBit_getLsbD_fin :
    ∀ (i j : Fin 64), testBit64 (chordBit i.1) j.1 = decide (j.1 = i.1) := by
  decide +kernel

theorem testBit64_chordBit {i j : ℕ} (hi : i < 64) (hj : j < 64) :
    testBit64 (chordBit i) j = decide (j = i) :=
  chordBit_getLsbD_fin ⟨i, hi⟩ ⟨j, hj⟩

/-- Encode a chord set `T` against `cs` starting at bit index `i`. -/
def encodeFrom : ℕ → List (ℕ × ℕ) → Finset (ℕ × ℕ) → UInt64
  | _, [], _ => 0
  | i, c :: cs, T =>
    let rest := encodeFrom (i + 1) cs T
    if c ∈ T then chordBit i ||| rest else rest

/-- Encode `T : Finset (ℕ × ℕ)` into its canonical `UInt64` chord bitmask. -/
def encodeFinset (n : ℕ) (T : Finset (ℕ × ℕ)) : UInt64 :=
  encodeFrom 0 (chordsList n) T

/-- Decode a `UInt64` bitmask against `cs` starting at bit index `i`. -/
def decodeFrom : ℕ → List (ℕ × ℕ) → UInt64 → List (ℕ × ℕ)
  | _, [], _ => []
  | i, c :: cs, m =>
    if testBit64 m i then c :: decodeFrom (i + 1) cs m
    else decodeFrom (i + 1) cs m

/-- Ordered chord list decoded from `m : UInt64`. -/
def decodeMaskList (n : ℕ) (m : UInt64) : List (ℕ × ℕ) :=
  decodeFrom 0 (chordsList n) m

theorem decodeFrom_sublist (i : ℕ) (cs : List (ℕ × ℕ)) (m : UInt64) :
    (decodeFrom i cs m).Sublist cs := by
  induction cs generalizing i with
  | nil => exact List.Sublist.slnil
  | cons c cs ih =>
    simp only [decodeFrom]
    split_ifs
    · exact List.Sublist.cons_cons c (ih (i + 1))
    · exact List.Sublist.cons c (ih (i + 1))

theorem decodeMaskList_nodup (n : ℕ) (m : UInt64) : (decodeMaskList n m).Nodup :=
  (chordsList_nodup n).sublist (decodeFrom_sublist 0 (chordsList n) m)

/-- Decode `m : UInt64` into a `Finset (ℕ × ℕ)` of chords of the `n`-gon. -/
def decodeMask (n : ℕ) (m : UInt64) : Finset (ℕ × ℕ) :=
  ⟨Multiset.ofList (decodeMaskList n m), Multiset.coe_nodup.mpr (decodeMaskList_nodup n m)⟩

private theorem encodeFrom_empty (i : ℕ) (cs : List (ℕ × ℕ)) : encodeFrom i cs ∅ = 0 := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [encodeFrom, ih]

@[simp]
theorem encodeFinset_empty (n : ℕ) : encodeFinset n ∅ = 0 :=
  encodeFrom_empty 0 (chordsList n)

private theorem decodeFrom_zero (i : ℕ) (cs : List (ℕ × ℕ)) : decodeFrom i cs 0 = [] := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [decodeFrom, ih]

@[simp]
theorem decodeMask_zero (n : ℕ) : decodeMask n 0 = ∅ := by
  ext c
  simp [decodeMask, decodeMaskList, decodeFrom_zero]

private theorem encodeFrom_union (i : ℕ) (cs : List (ℕ × ℕ)) (T₁ T₂ : Finset (ℕ × ℕ)) :
    encodeFrom i cs (T₁ ∪ T₂) = encodeFrom i cs T₁ ||| encodeFrom i cs T₂ := by
  induction cs generalizing i with
  | nil =>
    exact uint64_ext_bits fun _ _ => by simp [encodeFrom]
  | cons c cs ih =>
    simp only [encodeFrom, Finset.mem_union, ih (i + 1)]
    by_cases h₁ : c ∈ T₁ <;> by_cases h₂ : c ∈ T₂ <;> simp [h₁, h₂] <;>
      exact uint64_ext_bits fun j _ => by
        simp only [testBit64_or]
        cases testBit64 (chordBit i) j <;>
          cases testBit64 (encodeFrom (i + 1) cs T₁) j <;>
          cases testBit64 (encodeFrom (i + 1) cs T₂) j <;> rfl

theorem encodeFinset_union (n : ℕ) (T₁ T₂ : Finset (ℕ × ℕ)) :
    encodeFinset n (T₁ ∪ T₂) = encodeFinset n T₁ ||| encodeFinset n T₂ :=
  encodeFrom_union 0 (chordsList n) T₁ T₂

private theorem testBit64_encodeFrom_out {i : ℕ} {cs : List (ℕ × ℕ)} (T : Finset (ℕ × ℕ))
    (hlen : i + cs.length ≤ 64) {j : ℕ} (hj64 : j < 64) (hj : j < i ∨ i + cs.length ≤ j) :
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

private theorem encodeFrom_inter {i : ℕ} {cs : List (ℕ × ℕ)} (hlen : i + cs.length ≤ 64)
    (T₁ T₂ : Finset (ℕ × ℕ)) :
    encodeFrom i cs (T₁ ∩ T₂) = encodeFrom i cs T₁ &&& encodeFrom i cs T₂ := by
  induction cs generalizing i with
  | nil =>
    exact uint64_ext_bits fun _ _ => by simp [encodeFrom]
  | cons c cs ih =>
    simp only [List.length_cons] at hlen
    have hi64 : i < 64 := by omega
    have hlen' : (i + 1) + cs.length ≤ 64 := by omega
    simp only [encodeFrom, Finset.mem_inter, ih hlen']
    refine uint64_ext_bits fun j hj64 => ?_
    by_cases hji : j = i
    · subst hji
      have hr₁ : testBit64 (encodeFrom (j + 1) cs T₁) j = false :=
        testBit64_encodeFrom_out T₁ hlen' hj64 (Or.inl (Nat.lt_succ_self j))
      have hr₂ : testBit64 (encodeFrom (j + 1) cs T₂) j = false :=
        testBit64_encodeFrom_out T₂ hlen' hj64 (Or.inl (Nat.lt_succ_self j))
      by_cases h₁ : c ∈ T₁ <;> by_cases h₂ : c ∈ T₂ <;>
        simp [h₁, h₂, testBit64_chordBit hi64 hj64, hr₁, hr₂]
    · by_cases h₁ : c ∈ T₁ <;> by_cases h₂ : c ∈ T₂ <;>
        simp [h₁, h₂, testBit64_chordBit hi64 hj64, hji]

theorem encodeFinset_inter {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    (T₁ T₂ : Finset (ℕ × ℕ)) :
    encodeFinset n (T₁ ∩ T₂) = encodeFinset n T₁ &&& encodeFinset n T₂ :=
  encodeFrom_inter (by simpa using hlen) T₁ T₂

private theorem decodeFrom_congr {i : ℕ} {cs : List (ℕ × ℕ)} {m₁ m₂ : UInt64}
    (h : ∀ j, i ≤ j → j < i + cs.length → testBit64 m₁ j = testBit64 m₂ j) :
    decodeFrom i cs m₁ = decodeFrom i cs m₂ := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have hi_lt : i < i + (c :: cs).length := by
      rw [List.length_cons]
      omega
    simp only [decodeFrom, h i (Nat.le_refl i) hi_lt,
      ih (fun j hj₁ hj₂ => h j (Nat.le_of_succ_le hj₁) (by rw [List.length_cons]; omega))]

private theorem decodeFrom_encodeFrom {i : ℕ} {cs : List (ℕ × ℕ)} (hlen : i + cs.length ≤ 64)
    (T : Finset (ℕ × ℕ)) :
    decodeFrom i cs (encodeFrom i cs T) = cs.filter (fun c => decide (c ∈ T)) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons] at hlen
    have hi64 : i < 64 := by omega
    have hlen' : (i + 1) + cs.length ≤ 64 := by omega
    have hrest_i : testBit64 (encodeFrom (i + 1) cs T) i = false :=
      testBit64_encodeFrom_out T hlen' hi64 (Or.inl (Nat.lt_succ_self i))
    by_cases hc : c ∈ T
    · have hbit : testBit64 (chordBit i ||| encodeFrom (i + 1) cs T) i = true := by
        simp [testBit64_chordBit hi64 hi64]
      have hcongr :
          decodeFrom (i + 1) cs (chordBit i ||| encodeFrom (i + 1) cs T) =
            decodeFrom (i + 1) cs (encodeFrom (i + 1) cs T) := by
        refine decodeFrom_congr fun j hj₁ hj₂ => ?_
        have hj64 : j < 64 := by omega
        have hji : j ≠ i := by omega
        simp [testBit64_chordBit hi64 hj64, hji]
      have hflt : (c :: cs).filter (fun d => decide (d ∈ T)) =
          c :: cs.filter (fun d => decide (d ∈ T)) :=
        List.filter_cons_of_pos (decide_eq_true hc)
      rw [encodeFrom]
      simp only [hc, ↓reduceIte]
      rw [decodeFrom]
      simp only [hbit, ↓reduceIte, hcongr, ih hlen', hflt]
    · have hflt : (c :: cs).filter (fun d => decide (d ∈ T)) =
          cs.filter (fun d => decide (d ∈ T)) :=
        List.filter_cons_of_neg (by simpa using hc)
      rw [encodeFrom]
      simp only [hc, ↓reduceIte]
      rw [decodeFrom]
      simp only [hrest_i, Bool.false_eq_true, ↓reduceIte, ih hlen', hflt]

theorem decodeMask_encodeFinset {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    {T : Finset (ℕ × ℕ)} (hT : ∀ c ∈ T, IsChord n c) :
    decodeMask n (encodeFinset n T) = T := by
  ext c
  simp only [decodeMask, decodeMaskList, encodeFinset, Finset.mem_mk, Multiset.mem_coe]
  rw [decodeFrom_encodeFrom (by simpa using hlen) T]
  simp only [List.mem_filter, mem_chordsList_iff, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hT c h, h⟩⟩

theorem encodeFinset_eq_zero_iff {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    {S : Finset (ℕ × ℕ)} (hS : ∀ c ∈ S, IsChord n c) :
    encodeFinset n S = 0 ↔ S = ∅ := by
  constructor
  · intro hz
    have hdec := decodeMask_encodeFinset hlen hS
    rw [hz, decodeMask_zero] at hdec
    exact hdec.symm
  · rintro rfl
    exact encodeFinset_empty n

theorem inter_nonempty_iff_and_ne_zero {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    {T₁ T₂ : Finset (ℕ × ℕ)} (hT₁ : ∀ c ∈ T₁, IsChord n c) :
    (T₁ ∩ T₂).Nonempty ↔ ((encodeFinset n T₁ &&& encodeFinset n T₂) != 0) = true := by
  rw [Finset.nonempty_iff_ne_empty, bne_iff_ne, ne_eq, ← encodeFinset_inter hlen]
  exact not_congr
    (encodeFinset_eq_zero_iff hlen (fun c hc => hT₁ c (Finset.mem_of_mem_inter_left hc))).symm

theorem mem_iff_and_singleton_ne_zero {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    {c : ℕ × ℕ} (hc : IsChord n c) {T : Finset (ℕ × ℕ)} :
    c ∈ T ↔ ((encodeFinset n T &&& encodeFinset n {c}) != 0) = true := by
  have hcs : ∀ d ∈ ({c} : Finset (ℕ × ℕ)), IsChord n d := by
    intro d hd
    rw [Finset.mem_singleton] at hd
    exact hd ▸ hc
  have hinter : (T ∩ {c}).Nonempty ↔ c ∈ T := by
    simp [Finset.Nonempty]
  rw [← hinter, ← encodeFinset_inter hlen, bne_iff_ne, ne_eq, Finset.nonempty_iff_ne_empty]
  exact not_congr
    (encodeFinset_eq_zero_iff hlen (fun d hd => hcs d (Finset.mem_of_mem_inter_right hd))).symm

/-- Pair each chord in `cs` with its `UInt64` bitmask starting at index `i`. -/
def zipWithBit : ℕ → List (ℕ × ℕ) → List ((ℕ × ℕ) × UInt64)
  | _, [] => []
  | i, c :: cs => (c, chordBit i) :: zipWithBit (i + 1) cs

/-- Canonical list of `(chord, chordBit idx)` pairs for the `n`-gon. -/
def indexedChords (n : ℕ) : List ((ℕ × ℕ) × UInt64) :=
  zipWithBit 0 (chordsList n)

/-- Pruning bitmask recursion mirroring `nonCrossingSubsetsAux` directly in `UInt64`. -/
def nonCrossingMasksAux : ℕ → ℕ → List ((ℕ × ℕ) × UInt64) → List UInt64
  | 0, 0, _ => [0]
  | 0, _ + 1, _ => []
  | _ + 1, 0, _ => [0]
  | _ + 1, _ + 1, [] => []
  | fuel + 1, k + 1, cb :: rest =>
    if Nat.blt rest.length k then
      []
    else
      let compat := rest.filter (fun db => !crossesBool cb.1 db.1)
      (if Nat.blt compat.length k then [] else (nonCrossingMasksAux fuel k compat).map (cb.2 ||| ·)) ++
      (if Nat.blt rest.length (k + 1) then [] else nonCrossingMasksAux fuel (k + 1) rest)

/-- Canonical list of `UInt64` chord bitmasks of all triangulations of the `n`-gon. -/
def triMasksList (n : ℕ) : List UInt64 :=
  nonCrossingMasksAux (indexedChords n).length (n - 3) (indexedChords n)

/-- Canonical `Array UInt64` of chord bitmasks of all triangulations of the `n`-gon. -/
def triMasks (n : ℕ) : Array UInt64 :=
  Array.mk (triMasksList n)

private theorem zipWithBit_map_fst (i : ℕ) (cs : List (ℕ × ℕ)) :
    (zipWithBit i cs).map Prod.fst = cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [zipWithBit, ih]

private theorem encodeFrom_singleton_of_mem_zipWithBit {i : ℕ} {cs : List (ℕ × ℕ)}
    (hnd : cs.Nodup) {cb : (ℕ × ℕ) × UInt64} (hmem : cb ∈ zipWithBit i cs) :
    encodeFrom i cs {cb.1} = cb.2 := by
  induction cs generalizing i with
  | nil => cases hmem
  | cons c cs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hc_not_mem, hcs⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hzero : encodeFrom (i + 1) cs {c} = 0 := by
        have hsub : ∀ {j : ℕ} {ds : List (ℕ × ℕ)}, c ∉ ds → encodeFrom j ds {c} = 0 := by
          intro j ds hnot
          induction ds generalizing j with
          | nil => rfl
          | cons d ds ihd =>
            have hne : d ≠ c := fun h => hnot (h ▸ List.mem_cons_self)
            have hnot' : c ∉ ds := fun h => hnot (List.mem_cons_of_mem d h)
            simp [encodeFrom, hne, ihd hnot']
        exact hsub hc_not_mem
      simp only [encodeFrom, Finset.mem_singleton_self, ite_true, hzero]
      exact uint64_ext_bits fun _ _ => by simp
    · have hmem_fst : cb.1 ∈ cs := by
        rw [← zipWithBit_map_fst (i + 1) cs]
        exact List.mem_map_of_mem hmem'
      have hne : c ≠ cb.1 := fun heq => hc_not_mem (heq ▸ hmem_fst)
      simp [encodeFrom, hne, ih hcs hmem']

private theorem map_fst_filter_crosses (c : ℕ × ℕ) (rest : List ((ℕ × ℕ) × UInt64)) :
    (rest.filter (fun db => !crossesBool c db.1)).map Prod.fst =
      (rest.map Prod.fst).filter (fun d => !crossesBool c d) := by
  induction rest with
  | nil => rfl
  | cons db dbs ih =>
    cases h : !crossesBool c db.1 <;> simp [h, ih]

private theorem nonCrossingMasksAux_eq_map (n : ℕ) :
    ∀ (fuel k : ℕ) (rem : List ((ℕ × ℕ) × UInt64)),
      (∀ cb ∈ rem, encodeFinset n {cb.1} = cb.2) →
      nonCrossingMasksAux fuel k rem =
        (nonCrossingSubsetsAux fuel k (rem.map Prod.fst)).map (fun L => encodeFinset n L.toFinset)
  | 0, 0, _, _ => by simp [nonCrossingMasksAux, nonCrossingSubsetsAux]
  | 0, _ + 1, _, _ => by simp [nonCrossingMasksAux, nonCrossingSubsetsAux]
  | _ + 1, 0, _, _ => by simp [nonCrossingMasksAux, nonCrossingSubsetsAux]
  | _ + 1, _ + 1, [], _ => by simp [nonCrossingMasksAux, nonCrossingSubsetsAux]
  | fuel + 1, k + 1, cb :: rest, hrem => by
    have hcb : encodeFinset n {cb.1} = cb.2 := hrem cb List.mem_cons_self
    have hrest : ∀ db ∈ rest, encodeFinset n {db.1} = db.2 :=
      fun db hdb => hrem db (List.mem_cons_of_mem cb hdb)
    let compat := rest.filter (fun db => !crossesBool cb.1 db.1)
    have hcompat : ∀ db ∈ compat, encodeFinset n {db.1} = db.2 :=
      fun db hdb => hrest db (List.mem_of_mem_filter hdb)
    have hmap_compat : compat.map Prod.fst =
        (rest.map Prod.fst).filter (fun d => !crossesBool cb.1 d) :=
      map_fst_filter_crosses cb.1 rest
    have hlen_compat : compat.length = ((rest.map Prod.fst).filter (fun d => !crossesBool cb.1 d)).length := by
      rw [← hmap_compat, List.length_map]
    simp only [nonCrossingMasksAux, nonCrossingSubsetsAux, List.map_cons, List.length_map]
    cases hshort : Nat.blt rest.length k
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_append]
      congr 1
      · rw [← hlen_compat]
        cases hcshort : Nat.blt compat.length k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [nonCrossingMasksAux_eq_map n fuel k compat hcompat, hmap_compat,
            List.map_map, List.map_map]
          refine List.map_congr_left fun L _ => ?_
          have hcons_fs : (cb.1 :: L).toFinset = ({cb.1} : Finset (ℕ × ℕ)) ∪ L.toFinset := by
            ext x
            simp
          simp only [Function.comp_apply, hcons_fs, encodeFinset_union, hcb]
        · simp
      · cases hrshort : Nat.blt rest.length (k + 1)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [nonCrossingMasksAux_eq_map n fuel (k + 1) rest hrest]
        · simp
    · simp

theorem triMasksList_eq_map_encodeFinset (n : ℕ) :
    triMasksList n = (triangulationsList n).map (fun L => encodeFinset n L.toFinset) := by
  unfold triMasksList triangulationsList nonCrossingSubsets indexedChords
  have hmap : (zipWithBit 0 (chordsList n)).map Prod.fst = chordsList n :=
    zipWithBit_map_fst 0 (chordsList n)
  have hlen : (zipWithBit 0 (chordsList n)).length = (chordsList n).length := by
    simpa only [List.length_map] using congrArg List.length hmap
  rw [hlen, nonCrossingMasksAux_eq_map n (chordsList n).length (n - 3) (zipWithBit 0 (chordsList n)), hmap]
  intro cb hcb
  exact encodeFrom_singleton_of_mem_zipWithBit (chordsList_nodup n) hcb

theorem triangulationsFinset_card_eq_triMasksList_length (n : ℕ) :
    (triangulationsFinset n).card = (triMasksList n).length := by
  simp [triangulationsFinset, triMasksList_eq_map_encodeFinset]

theorem triangulationsFinset_card_eq_triMasks_size (n : ℕ) :
    (triangulationsFinset n).card = (triMasks n).size :=
  triangulationsFinset_card_eq_triMasksList_length n

theorem triMasksList_nodup {n : ℕ} (hlen : (chordsList n).length ≤ 64) :
    (triMasksList n).Nodup := by
  rw [triMasksList_eq_map_encodeFinset]
  have hcomp :
      (triangulationsList n).map (fun L => encodeFinset n L.toFinset) =
        ((triangulationsList n).map List.toFinset).map (encodeFinset n) := by
    rw [List.map_map]
    rfl
  rw [hcomp]
  refine nodup_map_on (triangulationsList_map_toFinset_nodup n) ?_
  intro T₁ hT₁ T₂ hT₂ henc
  have hmem₁ : IsTriangulation n T₁ := (mem_triangulationsFinset_iff n T₁).mp (by
    simpa [triangulationsFinset] using hT₁)
  have hmem₂ : IsTriangulation n T₂ := (mem_triangulationsFinset_iff n T₂).mp (by
    simpa [triangulationsFinset] using hT₂)
  have hd₁ := decodeMask_encodeFinset hlen hmem₁.1
  have hd₂ := decodeMask_encodeFinset hlen hmem₂.1
  rw [← hd₁, ← hd₂, henc]

/-- Constructive lookup of a known member `m ∈ l` returning `Fin l.length`. -/
def findMaskIdx : (l : List UInt64) → (m : UInt64) → m ∈ l → Fin l.length
  | a :: as, m, hm =>
    if h : m = a then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      have hm' : m ∈ as := by
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact absurd rfl h
        · exact hmem
      let idx := findMaskIdx as m hm'
      ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩

private theorem findMaskIdx_congr {l : List UInt64} {m₁ m₂ : UInt64}
    (h : m₁ = m₂) {hm₁ : m₁ ∈ l} (hm₂ : m₂ ∈ l) :
    findMaskIdx l m₁ hm₁ = findMaskIdx l m₂ hm₂ := by
  subst h
  rfl

private theorem getElem_findMaskIdx (l : List UInt64) (m : UInt64) (hm : m ∈ l) :
    l[(findMaskIdx l m hm).1] = m := by
  induction l with
  | nil => cases hm
  | cons a as ih =>
    simp only [findMaskIdx]
    split_ifs with h
    · exact h.symm
    · exact ih _

private theorem findMaskIdx_getElem {l : List UInt64} (hnd : l.Nodup) (i : Fin l.length)
    (hm : l[i.1] ∈ l) : findMaskIdx l l[i.1] hm = i := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    rcases i with ⟨_ | k, hk⟩
    · simp [findMaskIdx]
    · have hne : as[k]'(Nat.lt_of_succ_lt_succ hk) ≠ a := by
        intro heq
        exact ha (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hk))
      simp only [List.getElem_cons_succ, findMaskIdx]
      split_ifs with h
      · exact absurd h hne
      · have heq := ih has ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (List.getElem_mem _)
        exact Fin.ext (by simpa using congrArg Fin.val heq)

theorem decodeMask_triMasks_mem {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    (i : Fin (triMasks n).size) :
    decodeMask n (triMasks n)[i.1] ∈ triangulationsFinset n := by
  have hi : i.1 < (triMasksList n).length := i.2
  let m : UInt64 := (triMasks n)[i.1]
  have hm_eq : m = (triMasksList n)[i.1] := by simp [m, triMasks]
  have hmem_mask : m ∈ triMasksList n := hm_eq ▸ List.getElem_mem hi
  rw [triMasksList_eq_map_encodeFinset, List.mem_map] at hmem_mask
  rcases hmem_mask with ⟨L, hL, hLm⟩
  have hT_mem : L.toFinset ∈ triangulationsFinset n := by
    simp only [triangulationsFinset, Finset.mem_mk, Multiset.mem_coe, List.mem_map]
    exact ⟨L, hL, rfl⟩
  have hT_tri : IsTriangulation n L.toFinset :=
    (mem_triangulationsFinset_iff n L.toFinset).mp hT_mem
  change decodeMask n m ∈ triangulationsFinset n
  rw [← hLm, decodeMask_encodeFinset hlen hT_tri.1]
  exact hT_mem

theorem encodeFinset_decodeMask_triMasks {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    (i : Fin (triMasks n).size) :
    encodeFinset n (decodeMask n (triMasks n)[i.1]) = (triMasks n)[i.1] := by
  have hi : i.1 < (triMasksList n).length := i.2
  let m : UInt64 := (triMasks n)[i.1]
  have hm_eq : m = (triMasksList n)[i.1] := by simp [m, triMasks]
  have hmem_mask : m ∈ triMasksList n := hm_eq ▸ List.getElem_mem hi
  rw [triMasksList_eq_map_encodeFinset, List.mem_map] at hmem_mask
  rcases hmem_mask with ⟨L, hL, hLm⟩
  have hT_tri : IsTriangulation n L.toFinset :=
    (mem_triangulationsFinset_iff n L.toFinset).mp (by
      simp only [triangulationsFinset, Finset.mem_mk, Multiset.mem_coe, List.mem_map]
      exact ⟨L, hL, rfl⟩)
  change encodeFinset n (decodeMask n m) = m
  rw [← hLm, decodeMask_encodeFinset hlen hT_tri.1]

theorem encodeFinset_mem_triMasksList {n : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : T ∈ triangulationsFinset n) : encodeFinset n T ∈ triMasksList n := by
  simp only [triangulationsFinset, Finset.mem_mk, Multiset.mem_coe, List.mem_map] at hT
  rcases hT with ⟨L, hL, rfl⟩
  rw [triMasksList_eq_map_encodeFinset, List.mem_map]
  exact ⟨L, hL, rfl⟩

/-- **Computable Bijection `Fin (triMasks n).size ≃ { T // T ∈ triangulationsFinset n }`:**
Indexes all triangulations of the `n`-gon directly by `UInt64` bitmasks for `n ≤ 12`. -/
def triMasksEquiv (n : ℕ) (hlen : (chordsList n).length ≤ 64) :
    Fin (triMasks n).size ≃ { T : Finset (ℕ × ℕ) // T ∈ triangulationsFinset n } where
  toFun i := ⟨decodeMask n (triMasks n)[i.1], decodeMask_triMasks_mem hlen i⟩
  invFun T :=
    let idx := findMaskIdx (triMasksList n) (encodeFinset n T.1)
      (encodeFinset_mem_triMasksList T.2)
    ⟨idx.1, idx.2⟩
  left_inv i := by
    have hi : i.1 < (triMasksList n).length := i.2
    have harr : (triMasks n)[i.1] = (triMasksList n)[i.1] := by simp [triMasks]
    have henc : encodeFinset n (decodeMask n (triMasks n)[i.1]) = (triMasksList n)[i.1] :=
      (encodeFinset_decodeMask_triMasks hlen i).trans harr
    have hidx :
        findMaskIdx (triMasksList n) (encodeFinset n (decodeMask n (triMasks n)[i.1]))
          (encodeFinset_mem_triMasksList (decodeMask_triMasks_mem hlen i)) = ⟨i.1, hi⟩ :=
      (findMaskIdx_congr henc (List.getElem_mem hi)).trans
        (findMaskIdx_getElem (triMasksList_nodup hlen) ⟨i.1, hi⟩ (List.getElem_mem hi))
    exact Fin.ext (congrArg Fin.val hidx)
  right_inv T := by
    apply Subtype.ext
    dsimp only
    have harr :
        (triMasks n)[(findMaskIdx (triMasksList n) (encodeFinset n T.1)
          (encodeFinset_mem_triMasksList T.2)).1] = encodeFinset n T.1 := by
      simpa [triMasks] using getElem_findMaskIdx (triMasksList n) (encodeFinset n T.1)
        (encodeFinset_mem_triMasksList T.2)
    rw [harr,
      decodeMask_encodeFinset hlen ((mem_triangulationsFinset_iff n T.1).mp T.2).1]

/-- **Computable Bijection `Fin (triMasks n).size ≃ { T // IsTriangulation n T }`:**
Composes `triMasksEquiv` with the soundness and completeness bridge `mem_triangulationsFinset_iff`. -/
def triMasksTriangulationEquiv (n : ℕ) (hlen : (chordsList n).length ≤ 64) :
    Fin (triMasks n).size ≃ { T : Finset (ℕ × ℕ) // IsTriangulation n T } :=
  (triMasksEquiv n hlen).trans
    { toFun := fun T => ⟨T.1, (mem_triangulationsFinset_iff n T.1).mp T.2⟩
      invFun := fun T => ⟨T.1, (mem_triangulationsFinset_iff n T.1).mpr T.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `O(1)` bitwise chord-sharing equivalence on `triMasks n` for static certificate verification. -/
theorem triMasks_inter_nonempty_iff {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    (i j : Fin (triMasks n).size) :
    ((decodeMask n (triMasks n)[i.1]) ∩ (decodeMask n (triMasks n)[j.1])).Nonempty ↔
      (((triMasks n)[i.1] &&& (triMasks n)[j.1]) != 0) = true := by
  have hT_i : IsTriangulation n (decodeMask n (triMasks n)[i.1]) :=
    (mem_triangulationsFinset_iff n _).mp (decodeMask_triMasks_mem hlen i)
  rw [inter_nonempty_iff_and_ne_zero hlen hT_i.1,
    encodeFinset_decodeMask_triMasks hlen i,
    encodeFinset_decodeMask_triMasks hlen j]

/-! ## 4. Kernel-Checked Catalan Counts and Ear-Star Sizes -/

private theorem length_filter_eq_countP {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [hp, ih]

theorem earStarFinset_card_eq_countP_triMasksList {n : ℕ} (hlen : (chordsList n).length ≤ 64)
    {e : ℕ × ℕ} (he : IsChord n e) :
    (earStarFinset n e).card =
      (triMasksList n).countP (fun m => (m &&& encodeFinset n {e}) != 0) := by
  let l := (triangulationsList n).map List.toFinset
  have hnd : l.Nodup := triangulationsList_map_toFinset_nodup n
  let S' : Finset (Finset (ℕ × ℕ)) :=
    ⟨Multiset.ofList (l.filter (fun T => decide (e ∈ T))),
      Multiset.coe_nodup.mpr (hnd.filter _)⟩
  have heq : earStarFinset n e = S' := by
    ext T
    simp [earStarFinset, triangulationsFinset, S', l]
  have hcard : (earStarFinset n e).card = l.countP (fun T => decide (e ∈ T)) := by
    rw [heq]
    simp only [S', Finset.card_mk, Multiset.coe_card, length_filter_eq_countP]
  rw [hcard, triMasksList_eq_map_encodeFinset, List.countP_map]
  simp only [List.countP_map]
  refine List.countP_congr fun L _ => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact mem_iff_and_singleton_ne_zero hlen he

/-- Single-pass `Finset`-free `UInt64` verifier checking both `|triangulationsFinset n| = totalTarget`
and `|earStarFinset n e| = earTarget` for every ear `e` of the `n`-gon. -/
def checkCounts (n totalTarget earTarget : ℕ) : Bool :=
  let idx := indexedChords n
  let masks := nonCrossingMasksAux idx.length (n - 3) idx
  masks.length == totalTarget &&
  (idx.filter (fun cb => isEarBool n cb.1)).all (fun eb =>
    masks.countP (fun m => (m &&& eb.2) != 0) == earTarget)

theorem card_of_checkCounts {n totalTarget earTarget : ℕ}
    (hok : checkCounts n totalTarget earTarget = true) :
    (triangulationsFinset n).card = totalTarget := by
  unfold checkCounts at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨htot, _⟩
  rw [triangulationsFinset_card_eq_triMasksList_length]
  exact beq_iff_eq.mp htot

theorem earStar_card_of_checkCounts {n totalTarget earTarget : ℕ}
    (hlen : (chordsList n).length ≤ 64) (hok : checkCounts n totalTarget earTarget = true)
    {e : ℕ × ℕ} (he : IsEar n e) :
    ((triangulationsFinset n).filter (e ∈ ·)).card = earTarget := by
  unfold checkCounts at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨_, hears⟩
  rw [List.all_eq_true] at hears
  have hmem_ch : e ∈ (indexedChords n).map Prod.fst := by
    rw [indexedChords, zipWithBit_map_fst, mem_chordsList_iff]
    exact he.isChord
  rcases List.mem_map.mp hmem_ch with ⟨eb, heb_mem, rfl⟩
  have heb_ear : eb ∈ (indexedChords n).filter (fun cb => isEarBool n cb.1) :=
    List.mem_filter.mpr ⟨heb_mem, (isEarBool_eq_true_iff n eb.1).mpr he⟩
  have hcnt : (triMasksList n).countP (fun m => (m &&& eb.2) != 0) = earTarget :=
    beq_iff_eq.mp (hears eb heb_ear)
  have heb_enc : encodeFinset n {eb.1} = eb.2 :=
    encodeFrom_singleton_of_mem_zipWithBit (chordsList_nodup n) heb_mem
  change (earStarFinset n eb.1).card = earTarget
  rw [earStarFinset_card_eq_countP_triMasksList hlen he.isChord, heb_enc, hcnt]

theorem chordsList_len_le_64_of_le_12 {n : ℕ} (hn : n ≤ 12) : (chordsList n).length ≤ 64 := by
  have hall : ∀ m : Fin 13, (chordsList m.1).length ≤ 64 := by decide +kernel
  exact hall ⟨n, Nat.lt_succ_of_le hn⟩

private theorem counts_ok_four : checkCounts 4 2 1 = true := by decide +kernel
private theorem counts_ok_five : checkCounts 5 5 2 = true := by decide +kernel
private theorem counts_ok_six : checkCounts 6 14 5 = true := by decide +kernel
private theorem counts_ok_seven : checkCounts 7 42 14 = true := by decide +kernel
private theorem counts_ok_eight : checkCounts 8 132 42 = true := by decide +kernel
private theorem counts_ok_nine : checkCounts 9 429 132 = true := by decide +kernel
private theorem counts_ok_ten : checkCounts 10 1430 429 = true := by decide +kernel

theorem triangulationsFinset_card_four : (triangulationsFinset 4).card = 2 :=
  card_of_checkCounts counts_ok_four

theorem triangulationsFinset_card_five : (triangulationsFinset 5).card = 5 :=
  card_of_checkCounts counts_ok_five

theorem triangulationsFinset_card_six : (triangulationsFinset 6).card = 14 :=
  card_of_checkCounts counts_ok_six

theorem triangulationsFinset_card_seven : (triangulationsFinset 7).card = 42 :=
  card_of_checkCounts counts_ok_seven

theorem triangulationsFinset_card_eight : (triangulationsFinset 8).card = 132 :=
  card_of_checkCounts counts_ok_eight

theorem triangulationsFinset_card_nine : (triangulationsFinset 9).card = 429 :=
  card_of_checkCounts counts_ok_nine

theorem triangulationsFinset_card_ten : (triangulationsFinset 10).card = 1430 :=
  card_of_checkCounts counts_ok_ten

/-- Kernel-verified Catalan triangulation count `|𝒯_n| = C_{n-2}` for all `4 ≤ n ≤ 10`. -/
theorem triangulationsFinset_card_eq_catalan_le_ten {n : ℕ} (h4 : 4 ≤ n) (h10 : n ≤ 10) :
    (triangulationsFinset n).card = catalan (n - 2) := by
  have hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [triangulationsFinset_card_four, show 4 - 2 = 2 from rfl, catalan_two]
  · rw [triangulationsFinset_card_five, show 5 - 2 = 3 from rfl, catalan_three]
  · rw [triangulationsFinset_card_six, show 6 - 2 = 4 from rfl, catalan_four]
  · rw [triangulationsFinset_card_seven, show 7 - 2 = 5 from rfl, catalan_five]
  · rw [triangulationsFinset_card_eight, show 8 - 2 = 6 from rfl, catalan_six]
  · rw [triangulationsFinset_card_nine, show 9 - 2 = 7 from rfl, catalan_seven]
  · rw [triangulationsFinset_card_ten, show 10 - 2 = 8 from rfl, catalan_eight]

theorem earStar_card_four {e : ℕ × ℕ} (he : IsEar 4 e) :
    ((triangulationsFinset 4).filter (e ∈ ·)).card = 1 :=
  earStar_card_of_checkCounts (chordsList_len_le_64_of_le_12 (by decide)) counts_ok_four he

theorem earStar_card_five {e : ℕ × ℕ} (he : IsEar 5 e) :
    ((triangulationsFinset 5).filter (e ∈ ·)).card = 2 :=
  earStar_card_of_checkCounts (chordsList_len_le_64_of_le_12 (by decide)) counts_ok_five he

theorem earStar_card_six {e : ℕ × ℕ} (he : IsEar 6 e) :
    ((triangulationsFinset 6).filter (e ∈ ·)).card = 5 :=
  earStar_card_of_checkCounts (chordsList_len_le_64_of_le_12 (by decide)) counts_ok_six he

theorem earStar_card_seven {e : ℕ × ℕ} (he : IsEar 7 e) :
    ((triangulationsFinset 7).filter (e ∈ ·)).card = 14 :=
  earStar_card_of_checkCounts (chordsList_len_le_64_of_le_12 (by decide)) counts_ok_seven he

theorem earStar_card_eight {e : ℕ × ℕ} (he : IsEar 8 e) :
    ((triangulationsFinset 8).filter (e ∈ ·)).card = 42 :=
  earStar_card_of_checkCounts (chordsList_len_le_64_of_le_12 (by decide)) counts_ok_eight he

theorem earStar_card_nine {e : ℕ × ℕ} (he : IsEar 9 e) :
    ((triangulationsFinset 9).filter (e ∈ ·)).card = 132 :=
  earStar_card_of_checkCounts (chordsList_len_le_64_of_le_12 (by decide)) counts_ok_nine he

theorem earStar_card_ten {e : ℕ × ℕ} (he : IsEar 10 e) :
    ((triangulationsFinset 10).filter (e ∈ ·)).card = 429 :=
  earStar_card_of_checkCounts (chordsList_len_le_64_of_le_12 (by decide)) counts_ok_ten he

/-- Kernel-verified ear-star cardinality `|Star(e)| = C_{n-3}` for all `4 ≤ n ≤ 10`. -/
theorem earStar_card_eq_catalan_le_ten {n : ℕ} (h4 : 4 ≤ n) (h10 : n ≤ 10)
    {e : ℕ × ℕ} (he : IsEar n e) :
    ((triangulationsFinset n).filter (e ∈ ·)).card = catalan (n - 3) := by
  have hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [earStar_card_four he, show 4 - 3 = 1 from rfl, catalan_one]
  · rw [earStar_card_five he, show 5 - 3 = 2 from rfl, catalan_two]
  · rw [earStar_card_six he, show 6 - 3 = 3 from rfl, catalan_three]
  · rw [earStar_card_seven he, show 7 - 3 = 4 from rfl, catalan_four]
  · rw [earStar_card_eight he, show 8 - 3 = 5 from rfl, catalan_five]
  · rw [earStar_card_nine he, show 9 - 3 = 6 from rfl, catalan_six]
  · rw [earStar_card_ten he, show 10 - 3 = 7 from rfl, catalan_seven]

theorem isEarStar_card_eq_catalan_le_ten {n : ℕ} (h4 : 4 ≤ n) (h10 : n ≤ 10)
    {e : ℕ × ℕ} {ℱ : Finset (Finset (ℕ × ℕ))} (hℱ : IsEarStar n e ℱ) :
    ℱ.card = catalan (n - 3) := by
  rcases (isEarStar_iff_eq_earStarFinset n e ℱ).mp hℱ with ⟨he, rfl⟩
  exact earStar_card_eq_catalan_le_ten h4 h10 he

/-! ## 5. Equivalence with `ambientTriangulations` and Proof of Challenge Target 1 -/

theorem mem_ambientTriangulations_iff (n : ℕ) (T : Finset (ℕ × ℕ)) :
    T ∈ ambientTriangulations n ↔ IsTriangulation n T := by
  simp only [ambientTriangulations, IsTriangulation, IsChord, Crosses,
    Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    Finset.mem_product, Finset.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hnc⟩
    refine ⟨?_, hnc, hcard⟩
    intro c hc
    exact (hsub hc).2
  · rintro ⟨hch, hnc, hcard⟩
    refine ⟨⟨?_, hcard⟩, hnc⟩
    intro c hc
    have h := hch c hc
    have hlt : c.1 < n := by omega
    exact ⟨⟨hlt, h.2.1⟩, h⟩

theorem ambientTriangulations_eq_triangulationsFinset (n : ℕ) :
    ambientTriangulations n = triangulationsFinset n := by
  ext T
  rw [mem_ambientTriangulations_iff, mem_triangulationsFinset_iff]

theorem isEar_zero_two {n : ℕ} (hn : 4 ≤ n) : IsEar n (0, 2) := by
  refine ⟨⟨by omega, by omega, ?_⟩, Or.inl rfl⟩
  rintro ⟨_, h⟩
  omega

/-- Proof of Challenge Target 1 (`ambientTriangulations_spec_and_card`): specification
equivalence, Catalan triangulation count `C_{n-2}`, and ear-star attainment of `C_{n-3}`
for all `4 ≤ n ≤ 10`. -/
theorem ambientTriangulations_spec_and_card (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10) :
    (∀ T, T ∈ ambientTriangulations n ↔ IsTriangulation n T) ∧
      (ambientTriangulations n).card = catalan (n - 2) ∧
      ∃ e, ∃ ℱ, IsEarStar n e ℱ ∧ IsIntersectingFamily n ℱ ∧ ℱ.card = catalan (n - 3) := by
  refine ⟨mem_ambientTriangulations_iff n, ?_, (0, 2), earStarFinset n (0, 2), ?_⟩
  · rw [ambientTriangulations_eq_triangulationsFinset]
    exact triangulationsFinset_card_eq_catalan_le_ten hn h10
  · have hstar : IsEarStar n (0, 2) (earStarFinset n (0, 2)) :=
      isEarStar_earStarFinset (isEar_zero_two hn)
    exact ⟨hstar, hstar.isIntersectingFamily, isEarStar_card_eq_catalan_le_ten hn h10 hstar⟩

end KalaiMeagher
