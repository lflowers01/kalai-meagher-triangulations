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

public import KalaiMeagher.Bridge
public import KalaiMeagher.CertDataSmall

/-!
# Soundness of 60-Bit Scalar Certificate Verifiers

Establishes soundness of the Mathlib-free 60-bit certificate verifiers in `CertDataSmall`:
1. Continuation, strict list, merge-sort, subset, and binary search tree (`FastTree`) primitives.
2. 60-bit chunk bitset membership, nodup enumeration, and single-bit updates.
3. Inverse-verified chord-bit bijections (`checkDihedralGenerators60`) and finite-orbit dihedral
   peeling (`checkStageOrb`).
4. Multi-class pairwise-disjoint color bounds (`checkColors60`) and common-chord pruning.
5. Step-chaining soundness combinators for subgoal tables and stage chunks (`EkrSubTable`,
   `EkrAvailState`, `HmSubTable`, `HmAvailState`), connecting directly to `IsTriangulation`,
   `IsEarStar`, and `IsNonTrivialIntersecting`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KalaiMeagher

/-! ## 1. Continuation, List, and Bitwise Nat Primitives -/

private theorem evalNat_eq {a : Type} (x : Nat) (k : Nat → a) : evalNat x k = k x := rfl

private theorem withForcedList_eq {a b : Type} (xs : List a) (k : List a → b) :
    withForcedList xs k = k xs := by
  cases xs <;> rfl

private theorem revListAux_eq {a : Type} (xs acc : List a) :
    revListAux xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [revListAux]
  | cons x xs ih => simp [revListAux, ih (x :: acc)]

private theorem filterRevAux_eq (p : Nat → Bool) (xs acc : List Nat) :
    filterRevAux p xs acc = (xs.filter p).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [filterRevAux]
  | cons x xs ih =>
    simp only [filterRevAux, List.filter]
    cases p x <;> simp [ih]

private theorem filterStrict_eq {b : Type} (p : Nat → Bool) (xs : List Nat) (k : List Nat → b) :
    filterStrict p xs k = k (xs.filter p) := by
  simp [filterStrict, withForcedList_eq, revListAux_eq, filterRevAux_eq]

private theorem strictNatListAux_eq (xs acc : List Nat) :
    strictNatListAux xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [strictNatListAux]
  | cons x xs ih => simp [strictNatListAux, evalNat_eq, ih (x :: acc)]

private theorem strictNatList_eq {b : Type} (xs : List Nat) (k : List Nat → b) :
    strictNatList xs k = k xs := by
  simp [strictNatList, withForcedList_eq, revListAux_eq, strictNatListAux_eq]

private theorem memNat_eq_true_iff (u : Nat) (xs : List Nat) :
    memNat u xs = true ↔ u ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons x xs ih =>
    simp only [memNat, List.mem_cons]
    cases h : Nat.beq u x
    · have hne : u ≠ x := fun heq => by subst heq; simp at h
      simp [hne, ih]
    · have heq : u = x := Nat.eq_of_beq_eq_true h
      simp [heq]

private theorem nat_beq_eq_false_iff_ne {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h heq
    subst heq
    simp at h
  · intro hne
    cases h : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hne

private theorem listEqNat_eq_true_iff (as bs : List Nat) :
    listEqNat as bs = true ↔ as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs <;> simp [listEqNat]
  | cons a as ih =>
    cases bs with
    | nil => simp [listEqNat]
    | cons b bs =>
      simp only [listEqNat, List.cons.injEq]
      cases h : Nat.beq a b
      · have hne : a ≠ b := fun heq => by subst heq; simp at h
        simp [hne]
      · have heq : a = b := Nat.eq_of_beq_eq_true h
        simp [heq, ih]

private theorem isStrictSorted_pairwise : ∀ xs : List Nat,
    isStrictSorted xs = true → xs.Pairwise (· < ·)
  | [] => fun _ => List.Pairwise.nil
  | [_] => fun _ => List.pairwise_singleton _ _
  | a :: b :: rest => by
    unfold isStrictSorted
    cases hba : Nat.ble b a
    · intro hrest
      have hab : a < b := Nat.lt_of_not_le fun hle => by
        rw [Nat.ble_eq_true_of_le hle] at hba
        cases hba
      have hp := isStrictSorted_pairwise (b :: rest) hrest
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hp⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hab
      · exact Nat.lt_trans hab ((List.pairwise_cons.mp hp).1 z hz')
    · intro h
      cases h

private theorem isStrictSorted_nodup {xs : List Nat} (h : isStrictSorted xs = true) :
    xs.Nodup :=
  (isStrictSorted_pairwise xs h).imp ne_of_lt

private theorem nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private theorem nat_shiftRight_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem nat_shiftLeft_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl

private theorem nat_and_one_eq_ite (x : Nat) :
    Nat.land x 1 = if x.testBit 0 then 1 else 0 := by
  rw [nat_land_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero =>
    have h1 : (1 : Nat).testBit 0 = true := by decide
    rw [h1, Bool.and_true]
    cases x.testBit 0 <;> decide
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
      simp
    rw [h1, Bool.and_false]
    cases x.testBit 0 <;> simp [h1]

private theorem testBitNat_eq_testBit (m b : Nat) : testBitNat m b = m.testBit b := by
  unfold testBitNat
  rw [nat_and_one_eq_ite, nat_shiftRight_eq]
  have hsh : (m >>> b).testBit 0 = m.testBit b := by
    rw [Nat.testBit_shiftRight]
    simp
  rw [hsh]
  cases m.testBit b <;> rfl

private theorem testBit_shiftLeft_one (b c : Nat) :
    (Nat.shiftLeft 1 b).testBit c = decide (c = b) := by
  rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : b = c
  · subst h; simp
  · have h' : c ≠ b := Ne.symm h
    simp [h, h']

private theorem exists_testBit_of_ne_zero {x : Nat} (hx : x ≠ 0) :
    ∃ b : Nat, x.testBit b = true := by
  by_contra hno
  apply hx
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro htb
  exact hno ⟨b, htb⟩

private theorem testBit_false_of_shiftRight_eq_zero {m K b : Nat}
    (hsh : Nat.shiftRight m K = 0) (hb : K ≤ b) : m.testBit b = false := by
  have htb := congrArg (fun z : Nat => z.testBit (b - K)) hsh
  rw [nat_shiftRight_eq, Nat.testBit_shiftRight, Nat.zero_testBit] at htb
  convert htb using 2
  omega

private theorem uint64_and_ne_zero_iff_toNat_land {x y : UInt64} :
    ((x &&& y) != 0) = true ↔ Nat.land x.toNat y.toNat ≠ 0 := by
  rw [bne_iff_ne, ne_eq, nat_land_eq, ← UInt64.toNat_and]
  constructor
  · intro hne heq
    apply hne
    exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
  · intro hne heq
    exact hne (congrArg UInt64.toNat heq)

/-! ## 2. Merge Sort, Subset Check, and `FastTree` Lookup -/

private theorem mergeSortedFast_perm : ∀ (xs ys : List Nat),
    (mergeSortedFast xs ys).Perm (xs ++ ys)
  | [], ys => by simp [mergeSortedFast]
  | x :: xs, ys => by
    have ih_xs := mergeSortedFast_perm xs
    suffices hgo : ∀ zs : List Nat,
        (mergeSortedGo x xs (mergeSortedFast xs) zs).Perm (x :: xs ++ zs) from hgo ys
    intro zs
    induction zs with
    | nil => simp [mergeSortedGo]
    | cons y ys' ih_zs =>
      simp only [mergeSortedGo]
      cases Nat.ble x y
      · exact (ih_zs.cons y).trans (List.perm_middle.symm)
      · simp only [List.cons_append]
        exact (ih_xs (y :: ys')).cons x

private theorem mergePairsFast_flatten_perm : ∀ xss : List (List Nat),
    (mergePairsFast xss).flatten.Perm xss.flatten
  | [] => List.Perm.nil
  | [a] => by simp [mergePairsFast]
  | a :: b :: rest => by
    simp only [mergePairsFast, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeSortedFast_perm a b).append (mergePairsFast_flatten_perm rest)

private theorem foldl_mergeSortedFast_perm (xss : List (List Nat)) :
    ∀ acc : List Nat, (xss.foldl mergeSortedFast acc).Perm (acc ++ xss.flatten) := by
  induction xss with
  | nil => intro acc; simp
  | cons a rest ih =>
    intro acc
    simp only [List.foldl_cons, List.flatten_cons]
    refine (ih (mergeSortedFast acc a)).trans ?_
    rw [← List.append_assoc]
    exact (mergeSortedFast_perm acc a).append (List.Perm.refl _)

private theorem mergeAllFast_perm (f : Fuel) :
    ∀ xss : List (List Nat), (mergeAllFast f xss).Perm xss.flatten := by
  induction f with
  | one =>
    intro xss
    simpa [mergeAllFast] using foldl_mergeSortedFast_perm xss []
  | dbl f' ih =>
    intro xss
    cases xss with
    | nil => simp [mergeAllFast]
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAllFast]
      | cons b rest' =>
        simp only [mergeAllFast]
        exact (ih (mergePairsFast (a :: b :: rest'))).trans
          (mergePairsFast_flatten_perm (a :: b :: rest'))

private theorem map_singleton_flatten (xs : List Nat) :
    (xs.map (· :: [])).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem mergeSortFast_perm (xs : List Nat) : (mergeSortFast xs).Perm xs := by
  unfold mergeSortFast
  exact (mergeAllFast_perm f11 (xs.map (· :: []))).trans (by rw [map_singleton_flatten])

private theorem isSubsetSortedFast_subset : ∀ (as bs : List Nat),
    isSubsetSortedFast as bs = true → ∀ x ∈ as, x ∈ bs
  | [], _, _ => fun _ hx => absurd hx List.not_mem_nil
  | a :: as, bs, h => by
    have ih_as := isSubsetSortedFast_subset as
    suffices hgo : ∀ cs : List Nat,
        isSubsetSortedGo a (isSubsetSortedFast as) cs = true →
          a ∈ cs ∧ ∀ x ∈ as, x ∈ cs by
      rcases hgo bs h with ⟨ha, has⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact has x hx'
    intro cs
    induction cs with
    | nil => intro hf; cases hf
    | cons b cs' ih_cs =>
      unfold isSubsetSortedGo
      cases hab : Nat.beq a b
      · cases Nat.ble a b
        · intro hcs'
          rcases ih_cs hcs' with ⟨ha, has⟩
          exact ⟨List.mem_cons_of_mem b ha, fun x hx => List.mem_cons_of_mem b (has x hx)⟩
        · intro hf; cases hf
      · intro has_cs
        have heq : a = b := Nat.eq_of_beq_eq_true hab
        exact ⟨heq ▸ List.mem_cons_self, ih_as (b :: cs') has_cs⟩

private theorem checkTreeAt_spec (t : FastTree Nat) :
    ∀ (i : Nat) (ms : List Nat), checkTreeAt t i ms = true →
      ∀ (k : Nat) (hk : k < ms.length), getDFast t (i + k) 0 = ms[k] := by
  intro i ms
  induction ms generalizing i with
  | nil => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons m ms ih =>
    unfold checkTreeAt
    rw [evalNat_eq]
    cases hbeq : Nat.beq (getDFast t i 0) m
    · intro hf; cases hf
    · intro hrest k hk
      cases k with
      | zero =>
        simpa using Nat.eq_of_beq_eq_true hbeq
      | succ k' =>
        have hk' : k' < ms.length := Nat.lt_of_succ_lt_succ hk
        have hadd : i + (k' + 1) = (i + 1) + k' := by omega
        rw [hadd]
        exact ih (i + 1) hrest k' hk'

private theorem forceNatTree_eq : ∀ t : FastTree Nat, forceNatTree t = (true, t)
  | .empty => rfl
  | .node idx val l r => by
    simp [forceNatTree, evalNat_eq, forceNatTree_eq l, forceNatTree_eq r]

private theorem strictNatTree_eq {b : Type} (t : FastTree Nat) (k : FastTree Nat → b) :
    strictNatTree t k = k t := by
  simp [strictNatTree, forceNatTree_eq]

private def fuelCap : Fuel → Nat
  | .one => 1
  | .dbl f => 2 * fuelCap f + 1

private theorem fuelCap_f11 : fuelCap f11 = 4095 := rfl

private theorem buildTreeF_spec (f : Fuel) :
    ∀ (xs : List Nat) (lo cnt : Nat)
      (_hcap : cnt ≤ fuelCap f) (hlen : cnt ≤ xs.length),
      (buildTreeF f xs lo cnt).2 = xs.drop cnt ∧
        ∀ (i d : Nat) (hlo : lo ≤ i) (hhi : i < lo + cnt),
          have hi_sub : i - lo < xs.length := by omega
          getDFast (buildTreeF f xs lo cnt).1 i d = xs[i - lo] := by
  induction f with
  | one =>
    intro xs lo cnt hcap hlen
    have hcases : cnt = 0 ∨ cnt = 1 := by simp [fuelCap] at hcap; omega
    rcases hcases with rfl | rfl
    · simp [buildTreeF]
      intro _ _ hlo hhi; omega
    · cases xs with
      | nil => simp at hlen
      | cons v rest =>
        simp only [buildTreeF, evalNat_eq, List.drop_succ_cons, List.drop_zero, true_and]
        intro i d hlo hhi
        have hi : i = lo := by omega
        subst hi
        simp [getDFast]
  | dbl f' ih =>
    intro xs lo cnt hcap hlen
    by_cases hcnt0 : cnt = 0
    · subst hcnt0
      simp [buildTreeF]
      intro _ _ hlo hhi; omega
    · have hbeq : Nat.beq cnt 0 = false := nat_beq_eq_false_iff_ne.mpr hcnt0
      have hhalf_cap : cnt / 2 ≤ fuelCap f' := by simp [fuelCap] at hcap; omega
      have hhalf_lt : cnt / 2 < xs.length := by omega
      rcases ih xs lo (cnt / 2) hhalf_cap (Nat.le_of_lt hhalf_lt) with ⟨hdrop_l, hget_l⟩
      have hdrop_cons : xs.drop (cnt / 2) = xs[cnt / 2] :: xs.drop (cnt / 2 + 1) :=
        List.drop_eq_getElem_cons hhalf_lt
      let l := (buildTreeF f' xs lo (cnt / 2)).1
      have hbl : buildTreeF f' xs lo (cnt / 2) = (l, xs[cnt / 2] :: xs.drop (cnt / 2 + 1)) :=
        Prod.ext rfl (hdrop_l.trans hdrop_cons)
      have hrcnt_cap : cnt - cnt / 2 - 1 ≤ fuelCap f' := by simp [fuelCap] at hcap; omega
      have hrcnt_len : cnt - cnt / 2 - 1 ≤ (xs.drop (cnt / 2 + 1)).length := by
        rw [List.length_drop]; omega
      rcases ih (xs.drop (cnt / 2 + 1)) (lo + cnt / 2 + 1) (cnt - cnt / 2 - 1) hrcnt_cap hrcnt_len
        with ⟨hdrop_r, hget_r⟩
      let r := (buildTreeF f' (xs.drop (cnt / 2 + 1)) (lo + cnt / 2 + 1) (cnt - cnt / 2 - 1)).1
      have hbr :
          buildTreeF f' (xs.drop (cnt / 2 + 1)) (lo + cnt / 2 + 1) (cnt - cnt / 2 - 1) =
            (r, (xs.drop (cnt / 2 + 1)).drop (cnt - cnt / 2 - 1)) :=
        Prod.ext rfl hdrop_r
      simp only [buildTreeF, hbeq, evalNat_eq, hbl, hbr]
      refine ⟨?_, ?_⟩
      · rw [List.drop_drop]
        congr 1
        omega
      · intro i d hlo hhi
        simp only [getDFast]
        by_cases heq : i = lo + cnt / 2
        · subst heq
          simp [show lo + cnt / 2 - lo = cnt / 2 by omega]
        · have hbeq_i : Nat.beq i (lo + cnt / 2) = false := nat_beq_eq_false_iff_ne.mpr heq
          rw [hbeq_i]
          by_cases hle : i ≤ lo + cnt / 2
          · have hble_i : Nat.ble i (lo + cnt / 2) = true := Nat.ble_eq_true_of_le hle
            rw [hble_i]
            exact hget_l i d hlo (by omega)
          · have hble_i : Nat.ble i (lo + cnt / 2) = false := by
              cases h : Nat.ble i (lo + cnt / 2)
              · rfl
              · exact absurd (Nat.le_of_ble_eq_true h) hle
            rw [hble_i]
            dsimp only
            have hr_val : getDFast r i d =
                (xs.drop (cnt / 2 + 1))[i - (lo + cnt / 2 + 1)]'(by rw [List.length_drop]; omega) :=
              hget_r i d (by omega) (by omega)
            rw [hr_val, List.getElem_drop]
            simp only [show cnt / 2 + 1 + (i - (lo + cnt / 2 + 1)) = i - lo by omega]

private theorem getDFast_ofListFast (xs : List Nat) (hlen : xs.length ≤ 4095)
    (i : Nat) (hi : i < xs.length) (d : Nat) :
    getDFast (ofListFast xs) i d = xs[i] := by
  unfold ofListFast
  rw [evalNat_eq]
  have hcap : xs.length ≤ fuelCap f11 := by rwa [fuelCap_f11]
  have h := (buildTreeF_spec f11 xs 0 xs.length hcap (Nat.le_refl _)).2 i d (Nat.zero_le _) (by omega)
  simpa using h

/-! ## 3. 60-Bit Chunk Bitsets (`testBit60`, `setBit60`, `chunksList60`) -/

private theorem testBitChunks_zeros : ∀ (zs : List Nat) (_ : ∀ w ∈ zs, w = 0) (q r : Nat),
    testBitChunks zs q r = false
  | [], _, _, _ => rfl
  | w :: _, hz, 0, r => by
    rw [hz w List.mem_cons_self]
    change testBitNat 0 r = false
    rw [testBitNat_eq_testBit, Nat.zero_testBit]
  | _ :: ws, hz, k + 1, r =>
    testBitChunks_zeros ws (fun x hx => hz x (List.mem_cons_of_mem _ hx)) k r

private theorem testBit60_zeros24 (u : Nat) : testBit60 zeros24 u = false := by
  unfold testBit60
  rw [evalNat_eq, evalNat_eq]
  exact testBitChunks_zeros zeros24 (by decide) _ _

private theorem testBitChunks_orBitAt (cs : List Nat) (q r q' r' : Nat) :
    testBitChunks (orBitAt cs q r) q' r' =
      (if q' = q ∧ r' = r then true else testBitChunks cs q' r') := by
  induction cs generalizing q q' with
  | nil =>
    induction q generalizing q' with
    | zero =>
      cases q' with
      | zero =>
        simp only [orBitAt, evalNat_eq, testBitChunks, true_and]
        change testBitNat (Nat.shiftLeft 1 r) r' = _
        rw [testBitNat_eq_testBit, testBit_shiftLeft_one]
        by_cases h : r' = r <;> simp [h]
      | succ k' =>
        simp [orBitAt, evalNat_eq, testBitChunks]
    | succ k ih_q =>
      cases q' with
      | zero =>
        simp only [orBitAt, withForcedList_eq, testBitChunks, Nat.zero_ne_add_one, false_and, ↓reduceIte]
        change testBitNat 0 r' = false
        rw [testBitNat_eq_testBit, Nat.zero_testBit]
      | succ k' =>
        simp only [orBitAt, withForcedList_eq, testBitChunks, Nat.add_right_cancel_iff]
        exact ih_q k'
  | cons w ws ih =>
    cases q with
    | zero =>
      cases q' with
      | zero =>
        simp only [orBitAt, evalNat_eq, testBitChunks, true_and]
        change testBitNat (Nat.lor w (Nat.shiftLeft 1 r)) r' = if r' = r then true else testBitNat w r'
        rw [testBitNat_eq_testBit, testBitNat_eq_testBit, nat_lor_eq,
          Nat.testBit_or, testBit_shiftLeft_one]
        by_cases h : r' = r <;> simp [h]
      | succ k' =>
        simp [orBitAt, evalNat_eq, testBitChunks]
    | succ k =>
      cases q' with
      | zero =>
        simp [orBitAt, withForcedList_eq, testBitChunks]
      | succ k' =>
        simp only [orBitAt, withForcedList_eq, testBitChunks, Nat.add_right_cancel_iff]
        exact ih k k'

private theorem testBit60_setBit60 (cs : List Nat) (u v : Nat) :
    testBit60 (setBit60 cs u) v = (if v = u then true else testBit60 cs v) := by
  unfold testBit60 setBit60
  simp only [evalNat_eq, testBitChunks_orBitAt]
  have heq : (v / 60 = u / 60 ∧ v % 60 = u % 60) ↔ v = u := by omega
  by_cases h : v = u
  · simp [h]
  · have hn : ¬ (v / 60 = u / 60 ∧ v % 60 = u % 60) := fun hc => h (heq.mp hc)
    simp [hn, h]

private theorem wordBitsRev_append : ∀ (k base w : Nat) (acc : List Nat),
    wordBitsRev k base w acc = wordBitsRev k base w [] ++ acc
  | 0, _, _, acc => by simp [wordBitsRev]
  | k + 1, base, w, acc => by
    unfold wordBitsRev
    cases Nat.beq w 0
    · simp only [evalNat_eq]
      cases Nat.beq (Nat.land w 1) 1
      · exact wordBitsRev_append k (base + 1) (Nat.shiftRight w 1) acc
      · rw [wordBitsRev_append k (base + 1) (Nat.shiftRight w 1) (base :: acc),
          wordBitsRev_append k (base + 1) (Nat.shiftRight w 1) [base]]
        simp
    · simp

private theorem mem_wordBitsRev_rev : ∀ (k base w x : Nat),
    x ∈ (wordBitsRev k base w []).reverse ↔ ∃ i < k, x = base + i ∧ w.testBit i = true
  | 0, _, _, _ => by simp [wordBitsRev]
  | k + 1, base, w, x => by
    unfold wordBitsRev
    cases hw0 : Nat.beq w 0
    · simp only [evalNat_eq]
      have hbit0 : Nat.beq (Nat.land w 1) 1 = w.testBit 0 := by
        have h := testBitNat_eq_testBit w 0
        simpa [testBitNat, Nat.shiftRight] using h
      rw [hbit0]
      cases hb0 : w.testBit 0
      · rw [mem_wordBitsRev_rev k (base + 1) (Nat.shiftRight w 1) x]
        constructor
        · rintro ⟨j, hj, rfl, hjbit⟩
          refine ⟨j + 1, by omega, by omega, ?_⟩
          rw [nat_shiftRight_eq, Nat.testBit_shiftRight] at hjbit
          simpa [Nat.add_comm] using hjbit
        · rintro ⟨i, hi, rfl, hibit⟩
          cases i with
          | zero => rw [hb0] at hibit; cases hibit
          | succ j =>
            refine ⟨j, by omega, by omega, ?_⟩
            rw [nat_shiftRight_eq, Nat.testBit_shiftRight]
            simpa [Nat.add_comm] using hibit
      · rw [wordBitsRev_append k (base + 1) (Nat.shiftRight w 1) [base],
          List.reverse_append, List.reverse_singleton, List.singleton_append, List.mem_cons,
          mem_wordBitsRev_rev k (base + 1) (Nat.shiftRight w 1) x]
        constructor
        · rintro (rfl | ⟨j, hj, rfl, hjbit⟩)
          · exact ⟨0, by omega, by omega, hb0⟩
          · refine ⟨j + 1, by omega, by omega, ?_⟩
            rw [nat_shiftRight_eq, Nat.testBit_shiftRight] at hjbit
            simpa [Nat.add_comm] using hjbit
        · rintro ⟨i, hi, rfl, hibit⟩
          cases i with
          | zero => exact Or.inl (by omega)
          | succ j =>
            refine Or.inr ⟨j, by omega, by omega, ?_⟩
            rw [nat_shiftRight_eq, Nat.testBit_shiftRight]
            simpa [Nat.add_comm] using hibit
    · have hw : w = 0 := Nat.eq_of_beq_eq_true hw0
      subst hw
      simp [Nat.zero_testBit]

private theorem pairwise_wordBitsRev_rev : ∀ (k base w : Nat),
    ((wordBitsRev k base w []).reverse).Pairwise (· < ·)
  | 0, _, _ => List.Pairwise.nil
  | k + 1, base, w => by
    unfold wordBitsRev
    cases Nat.beq w 0
    · simp only [evalNat_eq]
      cases Nat.beq (Nat.land w 1) 1
      · exact pairwise_wordBitsRev_rev k (base + 1) (Nat.shiftRight w 1)
      · rw [wordBitsRev_append k (base + 1) (Nat.shiftRight w 1) [base],
          List.reverse_append, List.reverse_singleton, List.singleton_append]
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_wordBitsRev_rev k (base + 1) (Nat.shiftRight w 1)⟩
        rcases (mem_wordBitsRev_rev k (base + 1) (Nat.shiftRight w 1) z).mp hz with ⟨i, _, rfl, _⟩
        omega
    · exact List.Pairwise.nil

private theorem chunksBitsRev_append (M : Nat) : ∀ (base : Nat) (cs acc : List Nat),
    chunksBitsRev M base cs acc = chunksBitsRev M base cs [] ++ acc
  | _, [], acc => by simp [chunksBitsRev]
  | base, w :: ws, acc => by
    unfold chunksBitsRev
    simp only [evalNat_eq, withForcedList_eq]
    cases Nat.beq w 0
    · rw [chunksBitsRev_append M (base + 60) ws (wordBitsRev 60 base w acc),
        chunksBitsRev_append M (base + 60) ws (wordBitsRev 60 base w []),
        wordBitsRev_append 60 base w acc]
      simp
    · exact chunksBitsRev_append M (base + 60) ws acc

private theorem chunksBitsRev_rev_cons (M base w : Nat) (ws : List Nat) :
    (chunksBitsRev M base (w :: ws) []).reverse =
      (wordBitsRev 60 base w []).reverse ++ (chunksBitsRev M (base + 60) ws []).reverse := by
  conv_lhs => unfold chunksBitsRev
  simp only [evalNat_eq, withForcedList_eq]
  cases hw0 : Nat.beq w 0
  · rw [chunksBitsRev_append M (base + 60) ws (wordBitsRev 60 base w []),
      List.reverse_append]
  · have hw : w = 0 := Nat.eq_of_beq_eq_true hw0
    subst hw
    have hwb : wordBitsRev 60 base 0 [] = [] := by simp [wordBitsRev]
    simp [hwb]

private theorem mem_chunksBitsRev_rev (M : Nat) : ∀ (base : Nat) (cs : List Nat) (u : Nat),
    u ∈ (chunksBitsRev M base cs []).reverse ↔
      ∃ q r : Nat, r < 60 ∧ u = base + 60 * q + r ∧ testBitChunks cs q r = true
  | _, [], _ => by simp [chunksBitsRev, testBitChunks]
  | base, w :: ws, u => by
    rw [chunksBitsRev_rev_cons, List.mem_append, mem_wordBitsRev_rev,
      mem_chunksBitsRev_rev M (base + 60) ws u]
    constructor
    · rintro (⟨r, hr, rfl, hrbit⟩ | ⟨q', r, hr, rfl, hbit⟩)
      · refine ⟨0, r, hr, by omega, ?_⟩
        change testBitNat w r = true
        rwa [testBitNat_eq_testBit]
      · refine ⟨q' + 1, r, hr, by omega, ?_⟩
        simpa [testBitChunks] using hbit
    · rintro ⟨q, r, hr, rfl, hbit⟩
      cases q with
      | zero =>
        refine Or.inl ⟨r, hr, by omega, ?_⟩
        change testBitNat w r = true at hbit
        rwa [testBitNat_eq_testBit] at hbit
      | succ q' =>
        refine Or.inr ⟨q', r, hr, by omega, ?_⟩
        simpa [testBitChunks] using hbit

private theorem pairwise_chunksBitsRev_rev (M : Nat) : ∀ (base : Nat) (cs : List Nat),
    ((chunksBitsRev M base cs []).reverse).Pairwise (· < ·)
  | _, [] => List.Pairwise.nil
  | base, w :: ws => by
    rw [chunksBitsRev_rev_cons]
    refine List.pairwise_append.mpr ⟨pairwise_wordBitsRev_rev 60 base w,
      pairwise_chunksBitsRev_rev M (base + 60) ws, ?_⟩
    intro x hx y hy
    rcases (mem_wordBitsRev_rev 60 base w x).mp hx with ⟨r, hr, rfl, _⟩
    rcases (mem_chunksBitsRev_rev M (base + 60) ws y).mp hy with ⟨q, r', _, rfl, _⟩
    omega

/-- Canonical sorted list of set bit indices `< M` decoded from 60-bit chunks `cs`. -/
def chunksList60 (M : Nat) (cs : List Nat) : List Nat :=
  (revListAux (chunksBitsRev M 0 cs []) []).filter (fun u => Bool.not (Nat.ble M u))

theorem chunksToList60_eq {b : Type} (M : Nat) (cs : List Nat) (k : List Nat → b) :
    chunksToList60 M cs k = k (chunksList60 M cs) :=
  filterStrict_eq _ _ _

theorem chunksList60_nodup (M : Nat) (cs : List Nat) : (chunksList60 M cs).Nodup := by
  unfold chunksList60
  rw [revListAux_eq, List.append_nil]
  exact ((pairwise_chunksBitsRev_rev M 0 cs).imp ne_of_lt).filter _

theorem mem_chunksList60_iff (M : Nat) (cs : List Nat) (u : Nat) :
    u ∈ chunksList60 M cs ↔ u < M ∧ testBit60 cs u = true := by
  unfold chunksList60
  rw [revListAux_eq, List.append_nil, List.mem_filter, mem_chunksBitsRev_rev]
  have hlt_iff : Bool.not (Nat.ble M u) = true ↔ u < M := by
    cases h : Nat.ble M u
    · simp only [Bool.not_false, true_iff]
      exact Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      have hle := Nat.le_of_ble_eq_true h
      omega
  rw [hlt_iff, and_comm]
  constructor
  · rintro ⟨hu_lt, q, r, hr, rfl, hbit⟩
    refine ⟨hu_lt, ?_⟩
    unfold testBit60
    simp only [evalNat_eq]
    have hq : (0 + 60 * q + r) / 60 = q := by omega
    have hrem : (0 + 60 * q + r) % 60 = r := by omega
    rwa [hq, hrem]
  · rintro ⟨hu_lt, hbit⟩
    unfold testBit60 at hbit
    simp only [evalNat_eq] at hbit
    exact ⟨hu_lt, u / 60, u % 60, by omega, by omega, hbit⟩

/-! ## 4. Dihedral Automorphisms (`checkDihedralGenerators60`) and Orbit Peeling -/

/-- Mask-level dihedral symmetry preserving intersections, ear-chord stars, and common-chord
non-emptiness across `Fin M`. -/
structure IsMaskAuto (M : Nat) (mt : FastTree Nat) (earBits : List Nat)
    (g : Fin M → Fin M) : Prop where
  bijective : Function.Bijective g
  preserves_inter : ∀ u v : Fin M,
    (Nat.land (getDFast mt (g u).1 0) (getDFast mt (g v).1 0) ≠ 0) ↔
      (Nat.land (getDFast mt u.1 0) (getDFast mt v.1 0) ≠ 0)
  preserves_ear : ∀ e ∈ earBits, ∃ e' ∈ earBits, ∀ u : Fin M,
    testBitNat (getDFast mt (g u).1 0) e = testBitNat (getDFast mt u.1 0) e'
  pullback_bit : ∀ c : Nat, (∃ u : Fin M, (getDFast mt (g u).1 0).testBit c = true) →
    ∃ b : Nat, ∀ u : Fin M,
      (getDFast mt (g u).1 0).testBit c = (getDFast mt u.1 0).testBit b

private theorem IsMaskAuto.id (M : Nat) (mt : FastTree Nat) (earBits : List Nat) :
    IsMaskAuto M mt earBits _root_.id where
  bijective := Function.bijective_id
  preserves_inter := fun _ _ => Iff.rfl
  preserves_ear := fun e he => ⟨e, he, fun _ => rfl⟩
  pullback_bit := fun c _ => ⟨c, fun _ => rfl⟩

private theorem IsMaskAuto.comp {M : Nat} {mt : FastTree Nat} {earBits : List Nat}
    {g₁ g₂ : Fin M → Fin M} (h₁ : IsMaskAuto M mt earBits g₁) (h₂ : IsMaskAuto M mt earBits g₂) :
    IsMaskAuto M mt earBits (g₁ ∘ g₂) where
  bijective := h₁.bijective.comp h₂.bijective
  preserves_inter := fun u v => (h₁.preserves_inter (g₂ u) (g₂ v)).trans (h₂.preserves_inter u v)
  preserves_ear := fun e he => by
    rcases h₁.preserves_ear e he with ⟨e₁, he₁, hbit₁⟩
    rcases h₂.preserves_ear e₁ he₁ with ⟨e₂, he₂, hbit₂⟩
    exact ⟨e₂, he₂, fun u => (hbit₁ (g₂ u)).trans (hbit₂ u)⟩
  pullback_bit := fun c ⟨u₀, hu₀⟩ => by
    rcases h₁.pullback_bit c ⟨g₂ u₀, hu₀⟩ with ⟨b₁, hb₁⟩
    have hu₀' : (getDFast mt (g₂ u₀).1 0).testBit b₁ = true := (hb₁ (g₂ u₀)).symm.trans hu₀
    rcases h₂.pullback_bit b₁ ⟨u₀, hu₀'⟩ with ⟨b₂, hb₂⟩
    exact ⟨b₂, fun u => (hb₁ (g₂ u)).trans (hb₂ u)⟩

private theorem testBit_applyBitMap : ∀ (bs : List Nat) (m acc c : Nat),
    (applyBitMap bs m acc).testBit c = true ↔
      acc.testBit c = true ∨ ∃ (i : Nat) (hi : i < bs.length), bs[i] = c ∧ m.testBit i = true
  | [], _, acc, c => by simp [applyBitMap]
  | bImg :: rest, m, acc, c => by
    unfold applyBitMap
    have hbit0 : Nat.beq (Nat.land m 1) 1 = m.testBit 0 := by
      simpa [testBitNat, Nat.shiftRight] using testBitNat_eq_testBit m 0
    rw [hbit0]
    cases hm0 : m.testBit 0
    · simp only [evalNat_eq]
      rw [testBit_applyBitMap rest (Nat.shiftRight m 1) acc c]
      constructor
      · rintro (hacc | ⟨j, hj, rfl, hjbit⟩)
        · exact Or.inl hacc
        · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hj, rfl, ?_⟩
          rw [nat_shiftRight_eq, Nat.testBit_shiftRight] at hjbit
          simpa [Nat.add_comm] using hjbit
      · rintro (hacc | ⟨i, hi, rfl, hibit⟩)
        · exact Or.inl hacc
        · cases i with
          | zero => rw [hm0] at hibit; cases hibit
          | succ j =>
            refine Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, rfl, ?_⟩
            rw [nat_shiftRight_eq, Nat.testBit_shiftRight]
            simpa [Nat.add_comm] using hibit
    · simp only [evalNat_eq]
      rw [testBit_applyBitMap rest (Nat.shiftRight m 1) (Nat.lor acc (Nat.shiftLeft 1 bImg)) c,
        nat_lor_eq, Nat.testBit_or, testBit_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((hacc | rfl) | ⟨j, hj, rfl, hjbit⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨0, Nat.zero_lt_succ _, rfl, hm0⟩
        · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hj, rfl, ?_⟩
          rw [nat_shiftRight_eq, Nat.testBit_shiftRight] at hjbit
          simpa [Nat.add_comm] using hjbit
      · rintro (hacc | ⟨i, hi, rfl, hibit⟩)
        · exact Or.inl (Or.inl hacc)
        · cases i with
          | zero => exact Or.inl (Or.inr rfl)
          | succ j =>
            refine Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, rfl, ?_⟩
            rw [nat_shiftRight_eq, Nat.testBit_shiftRight]
            simpa [Nat.add_comm] using hibit

private theorem nat_not_ble_iff_lt (a b : Nat) : Bool.not (Nat.ble a b) = true ↔ b < a := by
  cases h : Nat.ble a b
  · simp only [Bool.not_false, true_iff]
    exact Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    have hle := Nat.le_of_ble_eq_true h
    omega

private theorem checkBitMapInv_spec {K : Nat} {bMap bInv earBits : List Nat}
    (h : checkBitMapInv K bMap bInv earBits = true) :
    ∃ (hlenM : bMap.length = K) (hlenI : bInv.length = K), K < 60 ∧
      (∀ (b : Nat) (hb : b < K),
        have hbm : b < bMap.length := by omega
        have hbi : b < bInv.length := by omega
        bMap[b] < K ∧ bInv[b] < K ∧
          (∀ h1 : bMap[b] < bInv.length, bInv[bMap[b]] = b) ∧
          (∀ h2 : bInv[b] < bMap.length, bMap[bInv[b]] = b)) ∧
      (∀ e ∈ earBits, e < K ∧
        (∀ he : e < bInv.length, bInv[e] ∈ earBits)) := by
  unfold checkBitMapInv at h
  simp only [strictNatTree_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    nat_not_ble_iff_lt, memNat_eq_true_iff] at h
  rcases h with ⟨⟨⟨hlenM_b, hlenI_b⟩, hK60⟩, hrng, hears⟩
  have hlenM : bMap.length = K := Nat.eq_of_beq_eq_true hlenM_b
  have hlenI : bInv.length = K := Nat.eq_of_beq_eq_true hlenI_b
  have hcapM : bMap.length ≤ 4095 := by omega
  have hcapI : bInv.length ≤ 4095 := by omega
  refine ⟨hlenM, hlenI, hK60, ?_, ?_⟩
  · intro b hb
    rcases hrng b hb with ⟨⟨⟨himg_lt, hinv_lt⟩, hbi_img⟩, hbm_inv⟩
    rw [getDFast_ofListFast bMap hcapM b (by omega) 64] at himg_lt hbi_img
    rw [getDFast_ofListFast bInv hcapI b (by omega) 64] at hinv_lt hbm_inv
    refine ⟨himg_lt, hinv_lt, ?_, ?_⟩
    · intro h1
      rw [getDFast_ofListFast bInv hcapI _ h1 64] at hbi_img
      exact Nat.eq_of_beq_eq_true hbi_img
    · intro h2
      rw [getDFast_ofListFast bMap hcapM _ h2 64] at hbm_inv
      exact Nat.eq_of_beq_eq_true hbm_inv
  · intro e he
    rcases hears e he with ⟨⟨he_lt, _⟩, he_inv⟩
    refine ⟨he_lt, fun he_len => ?_⟩
    rwa [getDFast_ofListFast bInv hcapI e he_len 64] at he_inv

private theorem checkPermMasksLoop_spec (M K : Nat) (mt : FastTree Nat) (bMap : List Nat) :
    ∀ (ms pus : List Nat), checkPermMasksLoop M K mt bMap ms pus = true →
      ms.length = pus.length ∧
        ∀ (i : Nat) (hi : i < ms.length) (hip : i < pus.length),
          pus[i] < M ∧ Nat.shiftRight ms[i] K = 0 ∧
            getDFast mt pus[i] 0 = applyBitMap bMap ms[i] 0
  | [], [], _ => ⟨rfl, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | m :: ms, pu :: pus, h => by
    unfold checkPermMasksLoop at h
    simp only [evalNat_eq] at h
    cases hbeq : Nat.beq (getDFast mt pu 0) (applyBitMap bMap m 0)
    · simp [hbeq] at h
    · simp only [hbeq, Bool.and_eq_true, nat_not_ble_iff_lt] at h
      rcases h with ⟨⟨hpu_lt, hsh_b⟩, hrest⟩
      rcases checkPermMasksLoop_spec M K mt bMap ms pus hrest with ⟨hlen, hspec⟩
      refine ⟨congrArg Nat.succ hlen, fun i hi hip => ?_⟩
      cases i with
      | zero =>
        exact ⟨hpu_lt, Nat.eq_of_beq_eq_true hsh_b, Nat.eq_of_beq_eq_true hbeq⟩
      | succ j =>
        exact hspec j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hip)

private theorem checkSingleGen_spec {M K : Nat} {mt permTree : FastTree Nat}
    {masksNat earBits bMap bInv permList : List Nat}
    (hMt : checkTreeAt mt 0 masksNat = true) (hMasksLen : masksNat.length = M)
    (hGen : checkSingleGen (List.range M) M K mt permTree masksNat earBits bMap bInv permList = true) :
    ∃ f : Fin M → Fin M,
      (∀ u : Fin M, getDFast permTree u.1 0 = (f u).1) ∧
      IsMaskAuto M mt earBits f := by
  unfold checkSingleGen at hGen
  simp only [Bool.and_eq_true, listEqNat_eq_true_iff] at hGen
  rcases hGen with ⟨⟨⟨hInv, hSort⟩, hPermTree⟩, hLoop⟩
  rcases checkBitMapInv_spec hInv with ⟨hbMapLen, hbInvLen, _, hbBij, hbEars⟩
  have hPerm : permList.Perm (List.range M) := (mergeSortFast_perm permList).symm.trans (by rw [hSort])
  have hPermLen : permList.length = M := by rw [hPerm.length_eq, List.length_range]
  have hPermNodup : permList.Nodup := hPerm.nodup_iff.mpr List.nodup_range
  have hMtGet : ∀ u : Fin M, getDFast mt u.1 0 = masksNat[u.1]'(by omega) := by
    intro u
    simpa using checkTreeAt_spec mt 0 masksNat hMt u.1 (by omega)
  have hPermTreeGet : ∀ u : Fin M, getDFast permTree u.1 0 = permList[u.1]'(by omega) := by
    intro u
    simpa using checkTreeAt_spec permTree 0 permList hPermTree u.1 (by omega)
  rcases checkPermMasksLoop_spec M K mt bMap masksNat permList hLoop with ⟨_, hLoopIdx⟩
  let f : Fin M → Fin M := fun u =>
    ⟨permList[u.1]'(by omega), (hLoopIdx u.1 (by omega) (by omega)).1⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hval : permList[u.1]'(by omega) = permList[v.1]'(by omega) := congrArg Fin.val huv
    exact Fin.ext ((List.Nodup.getElem_inj_iff hPermNodup).mp hval)
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  have hMaskRel : ∀ (u : Fin M) (c : Nat) (hc : c < K),
      (getDFast mt (f u).1 0).testBit c =
        (getDFast mt u.1 0).testBit (bInv[c]'(by omega)) := by
    intro u c hc
    rcases hLoopIdx u.1 (by omega) (by omega) with ⟨_, _, hImgEq⟩
    rw [hMtGet u]
    change (getDFast mt permList[u.1] 0).testBit c = _
    rw [hImgEq]
    rcases hbBij c hc with ⟨_, hinv_lt, hbi_bm, hbm_bi⟩
    have hbm_eq : bMap[bInv[c]'(by omega)]'(by omega) = c := hbm_bi (by omega)
    cases hrhs : (masksNat[u.1]'(by omega)).testBit (bInv[c]'(by omega))
    · apply Bool.eq_false_iff.mpr
      intro hlhs
      rcases (testBit_applyBitMap bMap (masksNat[u.1]'(by omega)) 0 c).mp hlhs with
        (hz | ⟨i, hi, hic, hibit⟩)
      · rw [Nat.zero_testBit] at hz; cases hz
      · rcases hbBij i (by omega) with ⟨_, _, hbi_i, _⟩
        have hi_eq : i = bInv[c]'(by omega) := by
          have h1 := hbi_i (by omega)
          simpa [hic] using h1.symm
        rw [hi_eq, hrhs] at hibit; cases hibit
    · apply (testBit_applyBitMap bMap (masksNat[u.1]'(by omega)) 0 c).mpr
      exact Or.inr ⟨bInv[c]'(by omega), by omega, hbm_eq, hrhs⟩
  have hMaskHigh : ∀ (u : Fin M) (c : Nat), K ≤ c → (getDFast mt u.1 0).testBit c = false := by
    intro u c hc
    rw [hMtGet u]
    exact testBit_false_of_shiftRight_eq_zero (hLoopIdx u.1 (by omega) (by omega)).2.1 hc
  refine ⟨f, hPermTreeGet, ⟨hf_bij, ?_, ?_, ?_⟩⟩
  · intro u v
    constructor
    · intro hnz
      rcases exists_testBit_of_ne_zero hnz with ⟨c, hcbit⟩
      rw [nat_land_eq, Nat.testBit_and, Bool.and_eq_true] at hcbit
      have hcK : c < K := by
        by_contra hge
        rw [hMaskHigh (f u) c (by omega)] at hcbit
        cases hcbit.1
      rw [hMaskRel u c hcK, hMaskRel v c hcK] at hcbit
      intro hz
      have hzbit := congrArg (fun z : Nat => z.testBit (bInv[c]'(by omega))) hz
      rw [nat_land_eq, Nat.testBit_and, hcbit.1, hcbit.2, Nat.zero_testBit] at hzbit
      cases hzbit
    · intro hnz
      rcases exists_testBit_of_ne_zero hnz with ⟨b, hbbit⟩
      rw [nat_land_eq, Nat.testBit_and, Bool.and_eq_true] at hbbit
      have hbK : b < K := by
        by_contra hge
        rw [hMaskHigh u b (by omega)] at hbbit
        cases hbbit.1
      rcases hbBij b hbK with ⟨hbm_lt, _, hbi_bm, _⟩
      let c := bMap[b]'(by omega)
      have hc_inv : bInv[c]'(by omega) = b := hbi_bm (by omega)
      have hfu : (getDFast mt (f u).1 0).testBit c = true := by
        rw [hMaskRel u c hbm_lt, hc_inv]; exact hbbit.1
      have hfv : (getDFast mt (f v).1 0).testBit c = true := by
        rw [hMaskRel v c hbm_lt, hc_inv]; exact hbbit.2
      intro hz
      have hzbit := congrArg (fun z : Nat => z.testBit c) hz
      rw [nat_land_eq, Nat.testBit_and, hfu, hfv, Nat.zero_testBit] at hzbit
      cases hzbit
  · intro e he
    rcases hbEars e he with ⟨heK, heInv⟩
    refine ⟨bInv[e]'(by omega), heInv (by omega), fun u => ?_⟩
    rw [testBitNat_eq_testBit, testBitNat_eq_testBit]
    exact hMaskRel u e heK
  · intro c ⟨u₀, hu₀⟩
    have hcK : c < K := by
      by_contra hge
      rw [hMaskHigh (f u₀) c (by omega)] at hu₀
      cases hu₀
    exact ⟨bInv[c]'(by omega), fun u => hMaskRel u c hcK⟩

/-- Extracts `masksNat.length = M` from a verified `checkDihedralGenerators60`. -/
theorem gen_masks_len {M : Nat} {mt rTree sTree : FastTree Nat}
    {masksNat earBits rotB rotInv reflB reflInv : List Nat} {genWords : List (List Nat)}
    (hGen : checkDihedralGenerators60 M mt rTree sTree masksNat earBits
      rotB rotInv reflB reflInv genWords = true) : masksNat.length = M := by
  unfold checkDihedralGenerators60 at hGen
  rw [strictNatList_eq] at hGen
  simp only [Bool.and_eq_true] at hGen
  exact Nat.eq_of_beq_eq_true hGen.1

private theorem checkDihedralGenerators60_spec {M : Nat} {mt rTree sTree : FastTree Nat}
    {masksNat earBits rotB rotInv reflB reflInv : List Nat} {genWords : List (List Nat)}
    (hMt : checkTreeAt mt 0 masksNat = true)
    (hGen : checkDihedralGenerators60 M mt rTree sTree masksNat earBits
      rotB rotInv reflB reflInv genWords = true) :
    masksNat.length = M ∧
      ∃ f_rot f_refl : Fin M → Fin M,
        (∀ u : Fin M, getDFast rTree u.1 0 = (f_rot u).1) ∧
        (∀ u : Fin M, getDFast sTree u.1 0 = (f_refl u).1) ∧
        IsMaskAuto M mt earBits f_rot ∧
        IsMaskAuto M mt earBits f_refl := by
  unfold checkDihedralGenerators60 at hGen
  rw [strictNatList_eq, evalNat_eq] at hGen
  rcases decodeTwoGenPerms60 genWords with ⟨plen, rotP, reflP⟩
  simp only [Bool.and_eq_true] at hGen
  rcases hGen with ⟨hMLen_b, ⟨_, hRot⟩, hRefl⟩
  have hMLen : masksNat.length = M := Nat.eq_of_beq_eq_true hMLen_b
  rcases checkSingleGen_spec hMt hMLen hRot with ⟨f_rot, hrTree, hAutoRot⟩
  rcases checkSingleGen_spec hMt hMLen hRefl with ⟨f_refl, hsTree, hAutoRefl⟩
  exact ⟨hMLen, f_rot, f_refl, hrTree, hsTree, hAutoRot, hAutoRefl⟩

private def iterFun {α : Type} : List Unit → (α → α) → α → α
  | [], _, x => x
  | _ :: rest, f, x => iterFun rest f (f x)

private theorem iterTree_eq_iterFun {M : Nat} {rTree : FastTree Nat} {f_rot : Fin M → Fin M}
    (hr : ∀ u : Fin M, getDFast rTree u.1 0 = (f_rot u).1) :
    ∀ (us : List Unit) (u : Fin M), iterTree us rTree u.1 = (iterFun us f_rot u).1
  | [], _ => rfl
  | _ :: rest, u => by
    simp only [iterTree, evalNat_eq, hr u, iterFun]
    exact iterTree_eq_iterFun hr rest (f_rot u)

private theorem iterFun_auto_and_avail {M : Nat} {mt : FastTree Nat} {earBits avail : List Nat}
    {f_rot : Fin M → Fin M} (hAuto : IsMaskAuto M mt earBits f_rot)
    (hAv : ∀ w : Fin M, (f_rot w).1 ∈ avail ↔ w.1 ∈ avail) :
    ∀ us : List Unit,
      IsMaskAuto M mt earBits (fun w => iterFun us f_rot w) ∧
      (∀ w : Fin M, (iterFun us f_rot w).1 ∈ avail ↔ w.1 ∈ avail)
  | [] => ⟨IsMaskAuto.id M mt earBits, fun _ => Iff.rfl⟩
  | _ :: rest => by
    rcases iterFun_auto_and_avail hAuto hAv rest with ⟨hRestAuto, hRestAv⟩
    exact ⟨IsMaskAuto.comp hRestAuto hAuto, fun w => (hRestAv (f_rot w)).trans (hAv w)⟩

private theorem checkOrbCodes_spec {M : Nat} {mt rTree sTree : FastTree Nat}
    {earBits avail : List Nat} {f_rot f_refl : Fin M → Fin M}
    (hr : ∀ u : Fin M, getDFast rTree u.1 0 = (f_rot u).1)
    (hs : ∀ u : Fin M, getDFast sTree u.1 0 = (f_refl u).1)
    (hAutoRot : IsMaskAuto M mt earBits f_rot) (hAutoRefl : IsMaskAuto M mt earBits f_refl)
    (hAvRot : ∀ w : Fin M, (f_rot w).1 ∈ avail ↔ w.1 ∈ avail)
    (hAvRefl : ∀ w : Fin M, (f_refl w).1 ∈ avail ↔ w.1 ∈ avail)
    (rep : Nat) :
    ∀ (us cs : List Nat),
      checkOrbCodes rTree sTree rep us cs = true →
      ∀ u : Fin M, u.1 ∈ us →
        ∃ g : Fin M → Fin M,
          IsMaskAuto M mt earBits g ∧
          (∀ w : Fin M, (g w).1 ∈ avail ↔ w.1 ∈ avail) ∧
          (g u).1 = rep
  | [], [], _, u, hu => absurd hu List.not_mem_nil
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | x :: us, c :: cs, h, u, hu => by
    unfold checkOrbCodes at h
    let usUnits := makeUnitsSmall units20 (Nat.shiftRight c 1)
    rcases iterFun_auto_and_avail hAutoRot hAvRot usUnits with ⟨hIterAuto, hIterAv⟩
    cases hc1 : Nat.beq (Nat.land c 1) 1
    · simp only [hc1] at h
      change (match Nat.beq (iterTree usUnits rTree x) rep with
        | true => checkOrbCodes rTree sTree rep us cs
        | false => false) = true at h
      cases hbeq : Nat.beq (iterTree usUnits rTree x) rep
      · rw [hbeq] at h; cases h
      · rw [hbeq] at h
        rcases List.mem_cons.mp hu with hux | hu_rest
        · refine ⟨fun w => iterFun usUnits f_rot w, hIterAuto, hIterAv, ?_⟩
          rw [← iterTree_eq_iterFun hr usUnits u, hux]
          exact Nat.eq_of_beq_eq_true hbeq
        · exact checkOrbCodes_spec hr hs hAutoRot hAutoRefl hAvRot hAvRefl rep us cs h u hu_rest
    · simp only [hc1] at h
      change (match Nat.beq (iterTree usUnits rTree (getDFast sTree x 0)) rep with
        | true => checkOrbCodes rTree sTree rep us cs
        | false => false) = true at h
      cases hbeq : Nat.beq (iterTree usUnits rTree (getDFast sTree x 0)) rep
      · rw [hbeq] at h; cases h
      · rw [hbeq] at h
        rcases List.mem_cons.mp hu with hux | hu_rest
        · refine ⟨(fun w => iterFun usUnits f_rot w) ∘ f_refl,
            IsMaskAuto.comp hIterAuto hAutoRefl,
            fun w => (hIterAv (f_refl w)).trans (hAvRefl w), ?_⟩
          change (iterFun usUnits f_rot (f_refl u)).1 = rep
          rw [← iterTree_eq_iterFun hr usUnits (f_refl u), ← hs u, hux]
          exact Nat.eq_of_beq_eq_true hbeq
        · exact checkOrbCodes_spec hr hs hAutoRot hAutoRefl hAvRot hAvRefl rep us cs h u hu_rest

private theorem finite_closed_iff {M : Nat} {f : Fin M → Fin M} (hbij : Function.Bijective f)
    {members : List Nat} (hclosed : ∀ u : Fin M, u.1 ∈ members → (f u).1 ∈ members) :
    ∀ u : Fin M, (f u).1 ∈ members ↔ u.1 ∈ members := by
  let Orb : Finset (Fin M) := Finset.univ.filter (fun u : Fin M => u.1 ∈ members)
  have hsub : Orb.image f ⊆ Orb := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    simp only [Orb, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hclosed u hu
  have hcard : Orb.card ≤ (Orb.image f).card := by
    rw [Finset.card_image_of_injective _ hbij.injective]
  have heq : Orb.image f = Orb := Finset.eq_of_subset_of_card_le hsub hcard
  intro u
  constructor
  · intro hfu
    have hmem : f u ∈ Orb := by simp [Orb, hfu]
    rw [← heq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hw, hfw⟩
    have hwu : w = u := hbij.injective hfw
    subst hwu
    exact (Finset.mem_filter.mp hw).2
  · exact hclosed u

private theorem checkStageOrb_spec {M : Nat} {mt rTree sTree : FastTree Nat}
    {earBits avail : List Nat} {f_rot f_refl : Fin M → Fin M}
    (hr : ∀ u : Fin M, getDFast rTree u.1 0 = (f_rot u).1)
    (hs : ∀ u : Fin M, getDFast sTree u.1 0 = (f_refl u).1)
    (hAutoRot : IsMaskAuto M mt earBits f_rot) (hAutoRefl : IsMaskAuto M mt earBits f_refl)
    (hAvRot : ∀ w : Fin M, (f_rot w).1 ∈ avail ↔ w.1 ∈ avail)
    (hAvRefl : ∀ w : Fin M, (f_refl w).1 ∈ avail ↔ w.1 ∈ avail)
    {rep : Nat} {members codes : List Nat}
    (hOrb : checkStageOrb M rTree sTree rep members codes = true) :
    rep < M ∧
      (∀ u : Fin M, (f_rot u).1 ∈ members ↔ u.1 ∈ members) ∧
      (∀ u : Fin M, (f_refl u).1 ∈ members ↔ u.1 ∈ members) ∧
      (∀ u : Fin M, u.1 ∈ members →
        ∃ g : Fin M → Fin M,
          IsMaskAuto M mt earBits g ∧
          (∀ w : Fin M, (g w).1 ∈ avail ↔ w.1 ∈ avail) ∧
          (g u).1 = rep) := by
  unfold checkStageOrb at hOrb
  simp only [Bool.and_eq_true, List.all_eq_true, nat_not_ble_iff_lt, memNat_eq_true_iff] at hOrb
  rcases hOrb with ⟨⟨⟨⟨_, hrep_lt⟩, _⟩, hall⟩, hcodes⟩
  have hrot_cl : ∀ u : Fin M, u.1 ∈ members → (f_rot u).1 ∈ members := by
    intro u hu
    rw [← hr u]
    exact (hall u.1 hu).1.2
  have hrefl_cl : ∀ u : Fin M, u.1 ∈ members → (f_refl u).1 ∈ members := by
    intro u hu
    rw [← hs u]
    exact (hall u.1 hu).2
  exact ⟨hrep_lt,
    finite_closed_iff hAutoRot.bijective hrot_cl,
    finite_closed_iff hAutoRefl.bijective hrefl_cl,
    checkOrbCodes_spec hr hs hAutoRot hAutoRefl hAvRot hAvRefl rep members codes hcodes⟩

/-! ## 5. Color Pruning (`checkColors60`) -/

private theorem land_lor_eq_zero_iff (a b c : Nat) :
    Nat.land (Nat.lor a b) c = 0 ↔ Nat.land a c = 0 ∧ Nat.land b c = 0 := by
  simp only [nat_land_eq, nat_lor_eq]
  constructor
  · intro h
    constructor <;> {
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun z : Nat => z.testBit i) h
      rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      revert hi
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide
    }
  · rintro ⟨ha, hb⟩
    apply Nat.eq_of_testBit_eq; intro i
    have hia := congrArg (fun z : Nat => z.testBit i) ha
    have hib := congrArg (fun z : Nat => z.testBit i) hb
    rw [Nat.testBit_and, Nat.zero_testBit] at hia hib
    rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
    revert hia hib
    cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

private theorem checkDisjFast_spec (mt : FastTree Nat) :
    ∀ (cls : List Nat) (acc : Nat), checkDisjFast mt cls acc = true →
      (∀ u ∈ cls, Nat.land acc (getDFast mt u 0) = 0) ∧
      cls.Pairwise (fun u v => Nat.land (getDFast mt u 0) (getDFast mt v 0) = 0)
  | [], _, _ => ⟨fun _ hu => absurd hu List.not_mem_nil, List.Pairwise.nil⟩
  | u :: rest, acc, h => by
    unfold checkDisjFast at h
    simp only [evalNat_eq, Bool.and_eq_true] at h
    rcases h with ⟨hacc_b, hrest⟩
    have hacc_u : Nat.land acc (getDFast mt u 0) = 0 := Nat.eq_of_beq_eq_true hacc_b
    rcases checkDisjFast_spec mt rest (Nat.lor acc (getDFast mt u 0)) hrest with ⟨hall, hpw⟩
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun x hx => ?_, hpw⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hacc_u
      · exact (land_lor_eq_zero_iff _ _ _).mp (hall x hx') |>.1
    · exact (land_lor_eq_zero_iff _ _ _).mp (hall x hx) |>.2

private theorem checkMultiDisj_card_le (M : Nat) (mt : FastTree Nat)
    {A : Finset (Fin M)}
    (hInter : ∀ u ∈ A, ∀ v ∈ A, Nat.land (getDFast mt u.1 0) (getDFast mt v.1 0) ≠ 0) :
    ∀ multis : List (List Nat),
      checkMultiDisj M mt multis = true →
      (A.filter (fun u => ∃ cls ∈ multis, u.1 ∈ cls)).card ≤ multis.length
  | [], _ => by simp
  | cls :: rest, h => by
    unfold checkMultiDisj at h
    cases hcls : (isStrictSorted cls && cls.all (fun u => Bool.not (Nat.ble M u)) && checkDisjFast mt cls 0)
    · simp [hcls] at h
    · simp only [hcls] at h
      simp only [Bool.and_eq_true] at hcls
      have hpw := (checkDisjFast_spec mt cls 0 hcls.2).2
      have hsub :
          A.filter (fun u => ∃ c ∈ cls :: rest, u.1 ∈ c) ⊆
            A.filter (fun u => u.1 ∈ cls) ∪ A.filter (fun u => ∃ c ∈ rest, u.1 ∈ c) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons] at hu ⊢
        rcases hu with ⟨huA, c, rfl | hc, huc⟩
        · exact Or.inl ⟨huA, huc⟩
        · exact Or.inr ⟨huA, c, hc, huc⟩
      have hle1 : (A.filter (fun u => u.1 ∈ cls)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro u hu v hv
        by_contra huv
        simp only [Finset.mem_filter] at hu hv
        have hval_ne : u.1 ≠ v.1 := fun heq => huv (Fin.ext heq)
        have : Std.Symm (fun a b : Nat => Nat.land (getDFast mt a 0) (getDFast mt b 0) = 0) :=
          ⟨fun a b hab => by rw [nat_land_eq, Nat.and_comm, ← nat_land_eq]; exact hab⟩
        have hz : Nat.land (getDFast mt u.1 0) (getDFast mt v.1 0) = 0 :=
          List.Pairwise.forall hpw hu.2 hv.2 hval_ne
        exact hInter u hu.1 v hv.1 hz
      have hle_rest := checkMultiDisj_card_le M mt hInter rest h
      calc (A.filter (fun u => ∃ c ∈ cls :: rest, u.1 ∈ c)).card
          ≤ (A.filter (fun u => u.1 ∈ cls) ∪ A.filter (fun u => ∃ c ∈ rest, u.1 ∈ c)).card :=
            Finset.card_le_card hsub
        _ ≤ (A.filter (fun u => u.1 ∈ cls)).card + (A.filter (fun u => ∃ c ∈ rest, u.1 ∈ c)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + rest.length := Nat.add_le_add hle1 hle_rest
        _ = (cls :: rest).length := by simp [Nat.add_comm]

private theorem checkColors60_card_le {M : Nat} {mt : FastTree Nat} {cb : Nat}
    {remCand : List Nat} {multis : List (List Nat)}
    (hCandNodup : remCand.Nodup)
    (hCol : checkColors60 M mt cb remCand multis = true)
    (R : Finset (Fin M))
    (hR_sub : ∀ u ∈ R, u.1 ∈ remCand)
    (hR_inter : ∀ u ∈ R, ∀ v ∈ R, Nat.land (getDFast mt u.1 0) (getDFast mt v.1 0) ≠ 0) :
    R.card ≤ cb := by
  unfold checkColors60 at hCol
  rw [strictNatList_eq] at hCol
  let cov := mergeAllFast f8 multis
  simp only [Bool.and_eq_true] at hCol
  rcases hCol with ⟨hMulti, ⟨⟨hCovSort, hCovSub⟩, hBle⟩⟩
  have hArith : remCand.length + multis.length ≤ cb + cov.length := Nat.le_of_ble_eq_true hBle
  have hCovNodup : cov.Nodup := isStrictSorted_nodup hCovSort
  have hCovPerm : cov.Perm multis.flatten := mergeAllFast_perm f8 multis
  have hCovMem : ∀ x : Nat, x ∈ cov ↔ ∃ cls ∈ multis, x ∈ cls := by
    intro x
    rw [hCovPerm.mem_iff, List.mem_flatten]
  have hSplit : (R.filter (fun u => u.1 ∈ cov)).card + (R.filter (fun u => u.1 ∉ cov)).card = R.card := by
    have hunion : R.filter (fun u => u.1 ∈ cov) ∪ R.filter (fun u => u.1 ∉ cov) = R := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : u.1 ∈ cov <;> simp [h]
    have hdisj : Disjoint (R.filter (fun u => u.1 ∈ cov)) (R.filter (fun u => u.1 ∉ cov)) :=
      Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hR1_eq : R.filter (fun u => u.1 ∈ cov) = R.filter (fun u => ∃ cls ∈ multis, u.1 ∈ cls) := by
    ext u; simp [hCovMem]
  have hR1_le : (R.filter (fun u => u.1 ∈ cov)).card ≤ multis.length := by
    rw [hR1_eq]
    exact checkMultiDisj_card_le M mt hR_inter multis hMulti
  have hCovFinSub : cov.toFinset ⊆ remCand.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr
      (isSubsetSortedFast_subset cov remCand hCovSub x (List.mem_toFinset.mp hx))
  have hSdiffCard : (remCand.toFinset \ cov.toFinset).card + cov.length = remCand.length := by
    have hunion : (remCand.toFinset \ cov.toFinset) ∪ cov.toFinset = remCand.toFinset :=
      Finset.sdiff_union_of_subset hCovFinSub
    have hdisj : Disjoint (remCand.toFinset \ cov.toFinset) cov.toFinset :=
      Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj,
      List.toFinset_card_of_nodup hCovNodup,
      List.toFinset_card_of_nodup hCandNodup] at hcard
    exact hcard
  have hR2_le : (R.filter (fun u => u.1 ∉ cov)).card ≤ (remCand.toFinset \ cov.toFinset).card := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huR, huNotCov⟩
    exact Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (hR_sub u huR), fun hmem => huNotCov (List.mem_toFinset.mp hmem)⟩
  omega

/-! ## 6. EKR Fast Branch-and-Bound, Subgoals, Stage Chunks, and Combinatorial Bridge -/

/-- Pairwise nonzero mask intersection on `Fin M` via lookup tree `mt`. -/
def IsFastIntersecting (M : Nat) (mt : FastTree Nat) (S : Finset (Fin M)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Nat.land (getDFast mt u.1 0) (getDFast mt v.1 0) ≠ 0

/-- Finite subset of `Fin M` encoded by 60-bit chunk bitset `cs`. -/
def clqFinset (M : Nat) (cs : List Nat) : Finset (Fin M) :=
  Finset.univ.filter (fun u : Fin M => testBit60 cs u.1)

private theorem clqFinset_zeros24_setBit {M rep : Nat} (hrep : rep < M) :
    clqFinset M (setBit60 zeros24 rep) = {⟨rep, hrep⟩} := by
  ext u
  simp [clqFinset, testBit60_setBit60, testBit60_zeros24, Fin.ext_iff]

private theorem clqFinset_setBit_of_false {M v : Nat} (hv : v < M) {cs : List Nat}
    (hfalse : testBit60 cs v = false) :
    clqFinset M (setBit60 cs v) = insert ⟨v, hv⟩ (clqFinset M cs) ∧
      (clqFinset M (setBit60 cs v)).card = (clqFinset M cs).card + 1 := by
  have hins : clqFinset M (setBit60 cs v) = insert ⟨v, hv⟩ (clqFinset M cs) := by
    ext u
    simp [clqFinset, testBit60_setBit60, Fin.ext_iff]
  have hnot : (⟨v, hv⟩ : Fin M) ∉ clqFinset M cs := by
    simp [clqFinset, hfalse]
  refine ⟨hins, ?_⟩
  rw [hins]
  simp [hnot]

private theorem checkEarLeafLoop_spec (e : Nat) (cliqueChunks : List Nat) :
    ∀ (v : Nat) (ms : List Nat), checkEarLeafLoop e cliqueChunks v ms = true →
      ∀ (k : Nat) (hk : k < ms.length),
        testBit60 cliqueChunks (v + k) = testBitNat ms[k] e := by
  intro v ms
  induction ms generalizing v with
  | nil => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons m ms ih =>
    unfold checkEarLeafLoop
    rw [evalNat_eq]
    cases hbeq : Bool.beq (testBit60 cliqueChunks v) (testBitNat m e)
    · intro hf; cases hf
    · intro hrest k hk
      cases k with
      | zero =>
        simpa using (beq_iff_eq.mp hbeq)
      | succ k' =>
        have hk' : k' < ms.length := Nat.lt_of_succ_lt_succ hk
        have hadd : v + (k' + 1) = (v + 1) + k' := by omega
        rw [hadd]
        exact ih (v + 1) hrest k' hk'

/-- Combined EKR upper-bound and ear-star equality predicate on `Fin M`. -/
def EkrGoal (M : Nat) (mt : FastTree Nat) (earBits : List Nat) (target : Nat)
    (S : Finset (Fin M)) : Prop :=
  S.card ≤ target ∧
    (S.card = target → ∃ e ∈ earBits, ∀ v : Fin M,
      v ∈ S ↔ testBitNat (getDFast mt v.1 0) e = true)

private theorem ekrGoal_of_image {M : Nat} {mt : FastTree Nat} {earBits : List Nat} {target : Nat}
    {g : Fin M → Fin M} (hAuto : IsMaskAuto M mt earBits g)
    {S : Finset (Fin M)} (hGoal : EkrGoal M mt earBits target (S.image g)) :
    EkrGoal M mt earBits target S := by
  have hcard : (S.image g).card = S.card :=
    Finset.card_image_of_injective _ hAuto.bijective.injective
  refine ⟨hcard ▸ hGoal.1, fun heq => ?_⟩
  rcases hGoal.2 (hcard.trans heq) with ⟨e, he, hiff⟩
  rcases hAuto.preserves_ear e he with ⟨e', he', hbit⟩
  refine ⟨e', he', fun u => ?_⟩
  have himg_mem : g u ∈ S.image g ↔ u ∈ S := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨w, hw, hgw⟩ => hAuto.bijective.injective hgw ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
  rw [← himg_mem, hiff (g u), hbit u]

/-- Specification satisfied by verified EKR subgoal `sid`. -/
def EkrSubSpec (M : Nat) (mt : FastTree Nat) (earBits : List Nat) (target : Nat)
    (specTree : FastTree (List Nat × Nat × List Nat)) (sid : Nat) : Prop :=
  let sp := getDFast specTree sid emptySpec60
  ∀ S : Finset (Fin M), IsFastIntersecting M mt S →
    clqFinset M sp.1 ⊆ S →
    (clqFinset M sp.1).card = sp.2.1 →
    (∀ u ∈ S, u ∉ clqFinset M sp.1 → testBit60 sp.2.2 u.1 = true) →
    EkrGoal M mt earBits target S

/-- Verified prefix `0 .. numSpecs - 1` of the EKR subgoal table. -/
def EkrSubTable (M : Nat) (mt : FastTree Nat) (earBits : List Nat) (target : Nat)
    (specTree : FastTree (List Nat × Nat × List Nat)) (numSpecs : Nat) : Prop :=
  ∀ sid < numSpecs, EkrSubSpec M mt earBits target specTree sid

theorem ekrSubTable_zero (M : Nat) (mt : FastTree Nat) (earBits : List Nat) (target : Nat)
    (specTree : FastTree (List Nat × Nat × List Nat)) :
    EkrSubTable M mt earBits target specTree 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private theorem finset_eq_of_subset_and_sdiff_empty {α : Type} [DecidableEq α]
    {A B : Finset α} (hsub : A ⊆ B) (hempty : ∀ x ∈ B, x ∉ A → False) : B = A := by
  ext x
  constructor
  · intro hxB
    by_contra hxA
    exact hempty x hxB hxA
  · exact fun hxA => hsub hxA

private theorem checkBinNode60Fuel_sound (fuel M : Nat) (mt : FastTree Nat)
    (masksNat earBits : List Nat) (target : Nat)
    (specTree : FastTree (List Nat × Nat × List Nat)) (maxSubId : Nat)
    (hMt : checkTreeAt mt 0 masksNat = true) (hMLen : masksNat.length = M)
    (hSub : EkrSubTable M mt earBits target specTree maxSubId) :
    ∀ (node : FastNode) (cliqueChunks : List Nat) (cliqueLen : Nat) (cand : List Nat),
      cand.Nodup →
      checkBinNode60Fuel fuel M mt masksNat earBits target specTree maxSubId
        node cliqueChunks cliqueLen cand = true →
      ∀ S : Finset (Fin M), IsFastIntersecting M mt S →
        clqFinset M cliqueChunks ⊆ S →
        (clqFinset M cliqueChunks).card = cliqueLen →
        (∀ u ∈ S, u ∉ clqFinset M cliqueChunks → u.1 ∈ cand) →
        EkrGoal M mt earBits target S := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; cases hf
  | succ fuel' ih =>
    intro node cliqueChunks cliqueLen cand hCandNodup hNode S hInter hClqSub hClqCard hCandCov
    cases node with
    | leaf earOpt =>
      cases earOpt with
      | none =>
        simp only [checkBinNode60Fuel, Bool.and_eq_true, List.isEmpty_iff, nat_not_ble_iff_lt] at hNode
        rcases hNode with ⟨rfl, hlt⟩
        have hS_eq : S = clqFinset M cliqueChunks :=
          finset_eq_of_subset_and_sdiff_empty hClqSub fun u hu hnot =>
            List.not_mem_nil (hCandCov u hu hnot)
        have hScard : S.card < target := by rw [hS_eq, hClqCard]; exact hlt
        exact ⟨Nat.le_of_lt hScard, fun heq => absurd heq (Nat.ne_of_lt hScard)⟩
      | some e =>
        simp only [checkBinNode60Fuel, Bool.and_eq_true, List.isEmpty_iff, memNat_eq_true_iff] at hNode
        rcases hNode with ⟨⟨⟨rfl, hlen_b⟩, he_mem⟩, hLoop⟩
        have hlen_eq : cliqueLen = target := Nat.eq_of_beq_eq_true hlen_b
        have hS_eq : S = clqFinset M cliqueChunks :=
          finset_eq_of_subset_and_sdiff_empty hClqSub fun u hu hnot =>
            List.not_mem_nil (hCandCov u hu hnot)
        have hScard : S.card = target := by rw [hS_eq, hClqCard, hlen_eq]
        refine ⟨Nat.le_of_eq hScard, fun _ => ⟨e, he_mem, fun v => ?_⟩⟩
        have hmt_v : getDFast mt v.1 0 = masksNat[v.1]'(by omega) := by
          simpa using checkTreeAt_spec mt 0 masksNat hMt v.1 (by omega)
        have hear_v : testBit60 cliqueChunks v.1 = testBitNat (masksNat[v.1]'(by omega)) e := by
          simpa using checkEarLeafLoop_spec e cliqueChunks 0 masksNat hLoop v.1 (by omega)
        rw [hS_eq, hmt_v, ← hear_v]
        simp [clqFinset]
    | subgoal sid =>
      unfold checkBinNode60Fuel at hNode
      have hsp_def : getDFast specTree sid emptySpec60 = getDFast specTree sid emptySpec60 := rfl
      rcases hsp : getDFast specTree sid emptySpec60 with ⟨spClq, spLen, spCand⟩
      simp only [hsp, Bool.and_eq_true, nat_not_ble_iff_lt, listEqNat_eq_true_iff,
        List.all_eq_true] at hNode
      rcases hNode with ⟨hsid_lt, ⟨⟨_, rfl⟩, hspLen_b⟩, hcand_all⟩
      have hspLen : cliqueLen = spLen := Nat.eq_of_beq_eq_true hspLen_b
      subst hspLen
      have hSpec := hSub sid hsid_lt
      unfold EkrSubSpec at hSpec
      rw [hsp] at hSpec
      exact hSpec S hInter hClqSub hClqCard fun u hu hnot => hcand_all u.1 (hCandCov u hu hnot)
    | colorPrune cb multis =>
      simp only [checkBinNode60Fuel, Bool.and_eq_true, nat_not_ble_iff_lt] at hNode
      rcases hNode with ⟨hlt, hCol⟩
      let R := S \ clqFinset M cliqueChunks
      have hR_sub : ∀ u ∈ R, u.1 ∈ cand := fun u hu =>
        hCandCov u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2
      have hR_inter : ∀ u ∈ R, ∀ w ∈ R, Nat.land (getDFast mt u.1 0) (getDFast mt w.1 0) ≠ 0 :=
        fun u hu w hw => hInter u (Finset.mem_sdiff.mp hu).1 w (Finset.mem_sdiff.mp hw).1
      have hR_le : R.card ≤ cb := checkColors60_card_le hCandNodup hCol R hR_sub hR_inter
      have hScard_eq : R.card + (clqFinset M cliqueChunks).card = S.card := by
        have hunion : R ∪ clqFinset M cliqueChunks = S := Finset.sdiff_union_of_subset hClqSub
        have hdisj : Disjoint R (clqFinset M cliqueChunks) :=
          Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
        have hc := congrArg Finset.card hunion
        rwa [Finset.card_union_of_disjoint hdisj] at hc
      have hScard_lt : S.card < target := by omega
      exact ⟨Nat.le_of_lt hScard_lt, fun heq => absurd heq (Nat.ne_of_lt hScard_lt)⟩
    | split v onIn onOut =>
      unfold checkBinNode60Fuel at hNode
      simp only [filterStrict_eq, evalNat_eq, withForcedList_eq, Bool.and_eq_true,
        nat_not_ble_iff_lt, memNat_eq_true_iff] at hNode
      simp only [Bool.not_eq_true'] at hNode
      rcases hNode with ⟨⟨⟨hv_lt, hv_false⟩, _⟩, hIn, hOut⟩
      let vFin : Fin M := ⟨v, hv_lt⟩
      let remAfterV := cand.filter (fun u => Bool.not (Nat.beq u v))
      have hRemNodup : remAfterV.Nodup := hCandNodup.filter _
      by_cases hvS : vFin ∈ S
      · rcases clqFinset_setBit_of_false hv_lt hv_false with ⟨hNxtClq, hNxtCard⟩
        let nxtCand := remAfterV.filter (fun u =>
          Bool.not (Nat.beq (Nat.land (getDFast mt v 0) (getDFast mt u 0)) 0))
        refine ih onIn (setBit60 cliqueChunks v) (cliqueLen + 1) nxtCand (hRemNodup.filter _) hIn
          S hInter ?_ (hNxtCard.trans (congrArg (· + 1) hClqCard)) ?_
        · rw [hNxtClq]
          exact Finset.insert_subset_iff.mpr ⟨hvS, hClqSub⟩
        · intro u hu hnot
          rw [hNxtClq, Finset.mem_insert, not_or] at hnot
          have hu_cand : u.1 ∈ cand := hCandCov u hu hnot.2
          have huv_ne : u.1 ≠ v := fun heq => hnot.1 (Fin.ext heq)
          have hu_rem : u.1 ∈ remAfterV := by
            simp [remAfterV, hu_cand, nat_beq_eq_false_iff_ne.mpr huv_ne]
          have hnz : Nat.land (getDFast mt v 0) (getDFast mt u.1 0) ≠ 0 := hInter vFin hvS u hu
          simp only [nxtCand, List.mem_filter, Bool.not_eq_true', hu_rem,
            nat_beq_eq_false_iff_ne.mpr hnz, and_self]
      · refine ih onOut cliqueChunks cliqueLen remAfterV hRemNodup hOut
          S hInter hClqSub hClqCard ?_
        intro u hu hnot
        have hu_cand : u.1 ∈ cand := hCandCov u hu hnot
        have huv_ne : u.1 ≠ v := fun heq => hvS ((show u = vFin from Fin.ext heq) ▸ hu)
        simp [remAfterV, hu_cand, nat_beq_eq_false_iff_ne.mpr huv_ne]

/-- 1-step subgoal table extension lemma for EKR certificates. -/
theorem ekrSubTable_step {M : Nat} {mt : FastTree Nat} {masksNat earBits : List Nat}
    {target : Nat} {specTree : FastTree (List Nat × Nat × List Nat)} {k : Nat}
    {treeWords : List (List Nat)}
    (hMt : checkTreeAt mt 0 masksNat = true) (hMLen : masksNat.length = M)
    (hPrev : EkrSubTable M mt earBits target specTree k)
    (hCur : checkSubgoal60 M mt masksNat earBits target specTree k treeWords = true) :
    EkrSubTable M mt earBits target specTree (k + 1) := by
  intro sid hsid
  rcases Nat.lt_succ_iff_lt_or_eq.mp hsid with hlt | rfl
  · exact hPrev sid hlt
  · unfold checkSubgoal60 at hCur
    unfold EkrSubSpec
    dsimp only
    rcases hsp : getDFast specTree sid emptySpec60 with ⟨clqChunks, clqLen, candChunks⟩
    dsimp only
    simp only [hsp, chunksToList60_eq] at hCur
    cases hdec : decodeSubNode60 treeWords
    · simp [hdec] at hCur
    · rename_i root
      simp only [hdec, Bool.and_eq_true] at hCur
      intro S hInter hClqSub hClqCard hCandBits
      exact checkBinNode60Fuel_sound 45 M mt masksNat earBits target specTree sid
        hMt hMLen hPrev root clqChunks clqLen (chunksList60 M candChunks)
        (chunksList60_nodup M candChunks) hCur.2.2 S hInter hClqSub hClqCard
        fun u hu hnot => (mem_chunksList60_iff M candChunks u.1).mpr ⟨u.2, hCandBits u hu hnot⟩

/-- Forward stage-peeling invariant across `availMask` checkpoints for EKR certificates. -/
structure EkrAvailState (M : Nat) (mt rTree sTree : FastTree Nat)
    (masksNat earBits : List Nat) (target : Nat) (availMask : List Nat) : Prop where
  mt_ok : checkTreeAt mt 0 masksNat = true
  masks_len : masksNat.length = M
  exists_gens : ∃ f_rot f_refl : Fin M → Fin M,
    (∀ u : Fin M, getDFast rTree u.1 0 = (f_rot u).1) ∧
    (∀ u : Fin M, getDFast sTree u.1 0 = (f_refl u).1) ∧
    IsMaskAuto M mt earBits f_rot ∧
    IsMaskAuto M mt earBits f_refl ∧
    (∀ u : Fin M, (f_rot u).1 ∈ chunksList60 M availMask ↔ u.1 ∈ chunksList60 M availMask) ∧
    (∀ u : Fin M, (f_refl u).1 ∈ chunksList60 M availMask ↔ u.1 ∈ chunksList60 M availMask)
  peeled_goal : ∀ S : Finset (Fin M), IsFastIntersecting M mt S →
    (∃ u ∈ S, u.1 ∉ chunksList60 M availMask) →
    EkrGoal M mt earBits target S

/-- Initializes `EkrAvailState` at `availMask0` from `mt_ok`, `gen_ok`, and `avail_init_ok`. -/
theorem ekrAvail_init {M : Nat} (target : Nat) {mt rTree sTree : FastTree Nat}
    {masksNat earBits rotB rotInv reflB reflInv : List Nat} {genWords : List (List Nat)}
    {availMask0 : List Nat}
    (hMt : checkTreeAt mt 0 masksNat = true)
    (hGen : checkDihedralGenerators60 M mt rTree sTree masksNat earBits
      rotB rotInv reflB reflInv genWords = true)
    (hInit : chunksToList60 M availMask0 (fun xs => listEqNat xs (List.range M)) = true) :
    EkrAvailState M mt rTree sTree masksNat earBits target availMask0 := by
  rcases checkDihedralGenerators60_spec hMt hGen with ⟨hMLen, f_rot, f_refl, hr, hs, hAR, hAS⟩
  rw [chunksToList60_eq, listEqNat_eq_true_iff] at hInit
  refine ⟨hMt, hMLen, ⟨f_rot, f_refl, hr, hs, hAR, hAS, ?_, ?_⟩, ?_⟩
  · intro u; rw [hInit]; simp [(f_rot u).2, u.2]
  · intro u; rw [hInit]; simp [(f_refl u).2, u.2]
  · rintro S _ ⟨u, _, hnot⟩
    rw [hInit] at hnot
    exact absurd (List.mem_range.mpr u.2) hnot

private theorem checkStageChunkLoop60_sound {M : Nat} {mt rTree sTree : FastTree Nat}
    {masksNat earBits : List Nat} {target : Nat}
    {specTree : FastTree (List Nat × Nat × List Nat)} {maxSubId : Nat}
    {f_rot f_refl : Fin M → Fin M}
    (hMt : checkTreeAt mt 0 masksNat = true) (hMLen : masksNat.length = M)
    (hSub : EkrSubTable M mt earBits target specTree maxSubId)
    (hr : ∀ u : Fin M, getDFast rTree u.1 0 = (f_rot u).1)
    (hs : ∀ u : Fin M, getDFast sTree u.1 0 = (f_refl u).1)
    (hAR : IsMaskAuto M mt earBits f_rot) (hAS : IsMaskAuto M mt earBits f_refl)
    (availTarget : List Nat) :
    ∀ (stages : List FastStage) (avail : List Nat),
      avail.Nodup →
      (∀ u : Fin M, (f_rot u).1 ∈ avail ↔ u.1 ∈ avail) →
      (∀ u : Fin M, (f_refl u).1 ∈ avail ↔ u.1 ∈ avail) →
      (∀ S : Finset (Fin M), IsFastIntersecting M mt S → (∃ u ∈ S, u.1 ∉ avail) →
        EkrGoal M mt earBits target S) →
      checkStageChunkLoop60 M mt masksNat earBits target specTree maxSubId
        rTree sTree avail availTarget stages = true →
      availTarget.Nodup →
      (∀ u : Fin M, (f_rot u).1 ∈ availTarget ↔ u.1 ∈ availTarget) ∧
      (∀ u : Fin M, (f_refl u).1 ∈ availTarget ↔ u.1 ∈ availTarget) ∧
      (∀ S : Finset (Fin M), IsFastIntersecting M mt S → (∃ u ∈ S, u.1 ∉ availTarget) →
        EkrGoal M mt earBits target S)
  | [], avail, _, hAvR, hAvS, hPeeled, hLoop, _ => by
    simp only [checkStageChunkLoop60, listEqNat_eq_true_iff] at hLoop
    subst hLoop
    exact ⟨hAvR, hAvS, hPeeled⟩
  | st :: rest, avail, hAvNodup, hAvR, hAvS, hPeeled, hLoop, hTgtNodup => by
    unfold checkStageChunkLoop60 at hLoop
    simp only [evalNat_eq, withForcedList_eq, filterStrict_eq, Bool.and_eq_true] at hLoop
    rcases hLoop with ⟨hOrb, hRoot, hRest⟩
    rcases checkStageOrb_spec hr hs hAR hAS hAvR hAvS hOrb with
      ⟨hrep_lt, hMemR, hMemS, hCodes⟩
    let nextAvail := avail.filter (fun u => Bool.not (memNat u st.orbitMembers))
    have hNextMem : ∀ x : Nat, x ∈ nextAvail ↔ x ∈ avail ∧ x ∉ st.orbitMembers := by
      intro x
      simp only [nextAvail, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
        memNat_eq_true_iff]
    have hNextR : ∀ u : Fin M, (f_rot u).1 ∈ nextAvail ↔ u.1 ∈ nextAvail := by
      intro u; rw [hNextMem, hNextMem, hAvR u, hMemR u]
    have hNextS : ∀ u : Fin M, (f_refl u).1 ∈ nextAvail ↔ u.1 ∈ nextAvail := by
      intro u; rw [hNextMem, hNextMem, hAvS u, hMemS u]
    refine checkStageChunkLoop60_sound hMt hMLen hSub hr hs hAR hAS availTarget rest nextAvail
      (hAvNodup.filter _) hNextR hNextS ?_ hRest hTgtNodup
    intro S hInter ⟨u₀, hu₀S, hu₀NotNext⟩
    by_cases hAllAv : ∀ u ∈ S, u.1 ∈ avail
    · have hu₀Av : u₀.1 ∈ avail := hAllAv u₀ hu₀S
      have hu₀Orb : u₀.1 ∈ st.orbitMembers := by
        by_contra hnotOrb
        exact hu₀NotNext ((hNextMem u₀.1).mpr ⟨hu₀Av, hnotOrb⟩)
      rcases hCodes u₀ hu₀Orb with ⟨g, hAutoG, hAvG, hgRep⟩
      let S' := S.image g
      have hInter' : IsFastIntersecting M mt S' := by
        intro w₁ hw₁ w₂ hw₂
        rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
        exact (hAutoG.preserves_inter u₁ u₂).mpr (hInter u₁ hu₁ u₂ hu₂)
      let repFin : Fin M := ⟨st.rep, hrep_lt⟩
      have hrep_eq : g u₀ = repFin := Fin.ext hgRep
      have hrep_mem : repFin ∈ S' := hrep_eq ▸ Finset.mem_image_of_mem g hu₀S
      have hClqEq := clqFinset_zeros24_setBit hrep_lt
      have hClqSub : clqFinset M (setBit60 zeros24 st.rep) ⊆ S' := by
        rw [hClqEq]; exact Finset.singleton_subset_iff.mpr hrep_mem
      have hClqCard : (clqFinset M (setBit60 zeros24 st.rep)).card = 1 := by
        rw [hClqEq]; exact Finset.card_singleton repFin
      let initCand := avail.filter (fun u =>
        Bool.not (Nat.beq u st.rep) &&
        Bool.not (Nat.beq (Nat.land (getDFast mt st.rep 0) (getDFast mt u 0)) 0))
      have hGoal' : EkrGoal M mt earBits target S' :=
        checkBinNode60Fuel_sound 45 M mt masksNat earBits target specTree maxSubId
          hMt hMLen hSub st.rootTree (setBit60 zeros24 st.rep) 1 initCand
          (hAvNodup.filter _) hRoot S' hInter' hClqSub hClqCard fun w hw hnotClq => by
            rw [hClqEq, Finset.mem_singleton] at hnotClq
            rcases Finset.mem_image.mp hw with ⟨u, huS, rfl⟩
            have hwAv : (g u).1 ∈ avail := (hAvG u).mpr (hAllAv u huS)
            have hwNe : (g u).1 ≠ st.rep := fun heq => hnotClq (Fin.ext heq)
            have hwNz : Nat.land (getDFast mt st.rep 0) (getDFast mt (g u).1 0) ≠ 0 :=
              hInter' repFin hrep_mem (g u) hw
            simp only [initCand, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', hwAv,
              nat_beq_eq_false_iff_ne.mpr hwNe, nat_beq_eq_false_iff_ne.mpr hwNz, and_self]
      exact ekrGoal_of_image hAutoG hGoal'
    · push Not at hAllAv
      exact hPeeled S hInter hAllAv

/-- 1-step stage-chunk extension lemma for EKR certificates. -/
theorem ekrAvail_step {M : Nat} {mt rTree sTree : FastTree Nat} {masksNat earBits : List Nat}
    {target : Nat} {specTree : FastTree (List Nat × Nat × List Nat)} {numSpecs : Nat}
    {availIn availOut : List Nat} {stageWords : List (List Nat)}
    (hSt : EkrAvailState M mt rTree sTree masksNat earBits target availIn)
    (hSub : EkrSubTable M mt earBits target specTree numSpecs)
    (hChunk : checkStageChunk60 M mt masksNat earBits target specTree numSpecs
      rTree sTree availIn availOut stageWords = true) :
    EkrAvailState M mt rTree sTree masksNat earBits target availOut := by
  rcases hSt with ⟨hMt, hMLen, ⟨f_rot, f_refl, hr, hs, hAR, hAS, hAvR, hAvS⟩, hPeeled⟩
  unfold checkStageChunk60 at hChunk
  simp only [chunksToList60_eq, withForcedList_eq] at hChunk
  rcases checkStageChunkLoop60_sound hMt hMLen hSub hr hs hAR hAS (chunksList60 M availOut)
      (decodeStages60 stageWords) (chunksList60 M availIn) (chunksList60_nodup M availIn)
      hAvR hAvS hPeeled hChunk (chunksList60_nodup M availOut) with
    ⟨hOutR, hOutS, hOutPeeled⟩
  exact ⟨hMt, hMLen, ⟨f_rot, f_refl, hr, hs, hAR, hAS, hOutR, hOutS⟩, hOutPeeled⟩

private theorem one_le_catalan_sub_three_fast {n : ℕ} (hn4 : 4 ≤ n) (hn10 : n ≤ 10) :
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

private theorem decodeMask_triMasks_inj_fast {n : ℕ} (hlen : (chordsList n).length ≤ 64) :
    Function.Injective (fun i : Fin (triMasks n).size => decodeMask n (triMasks n)[i.1]) := by
  intro i j hij
  exact (triMasksEquiv n hlen).injective (Subtype.ext hij)

/-- Concludes both the Catalan upper bound and the ear-star equality characterization for `n`
once the stage-chunk chain reaches an empty `availEnd` mask. -/
theorem ekrAvail_finish {n M target : Nat} {mt rTree sTree : FastTree Nat}
    {masksNat earBits availEnd : List Nat}
    (hn4 : 4 ≤ n) (hn10 : n ≤ 10)
    (hMasks : masksNat = (triMasks n).toList.map UInt64.toNat)
    (hTarget : catalan (n - 3) = target)
    (hEars : checkEarBits n earBits = true)
    (hSt : EkrAvailState M mt rTree sTree masksNat earBits target availEnd)
    (hEnd : chunksToList60 M availEnd List.isEmpty = true) :
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation n T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      ℱ.card ≤ catalan (n - 3)) ∧
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation n T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      (ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ)) := by
  rcases hSt with ⟨hMt, hMLen, _, hPeeled⟩
  rw [chunksToList60_eq, List.isEmpty_iff] at hEnd
  have hn12 : n ≤ 12 := by omega
  have hlen : (chordsList n).length ≤ 64 := chordsList_len_le_64_of_le_12 hn12
  have hSizeEq : (triMasks n).size = M := by
    have hl := congrArg List.length hMasks
    rw [List.length_map, Array.length_toList] at hl
    exact hl.symm.trans hMLen
  subst hSizeEq
  have hMtVal : ∀ u : Fin (triMasks n).size,
      getDFast mt u.1 0 = ((triMasks n)[u.1]).toNat := by
    intro u
    have h0 := checkTreeAt_spec mt 0 masksNat hMt u.1 (by omega)
    simpa [hMasks] using h0
  have hPullGoal : ∀ (ℱ : Finset (Finset (ℕ × ℕ)))
      (_ : ∀ T ∈ ℱ, IsTriangulation n T)
      (_ : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty),
      let S : Finset (Fin (triMasks n).size) :=
        Finset.univ.filter (fun i => decodeMask n (triMasks n)[i.1] ∈ ℱ)
      S.card = ℱ.card ∧ EkrGoal (triMasks n).size mt earBits target S := by
    intro ℱ hℱ hint
    let S : Finset (Fin (triMasks n).size) :=
      Finset.univ.filter (fun i => decodeMask n (triMasks n)[i.1] ∈ ℱ)
    have himg : S.image (fun i => decodeMask n (triMasks n)[i.1]) = ℱ := by
      ext T
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hT
        let i := (triMasksTriangulationEquiv n hlen).symm ⟨T, hℱ T hT⟩
        have hi_eq : decodeMask n (triMasks n)[i.1] = T :=
          congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hℱ T hT⟩)
        exact ⟨i, hi_eq.symm ▸ hT, hi_eq⟩
    have hcard : S.card = ℱ.card := by
      rw [← himg, Finset.card_image_of_injective _ (decodeMask_triMasks_inj_fast hlen)]
    have hInterS : IsFastIntersecting (triMasks n).size mt S := by
      intro u hu v hv
      rw [hMtVal u, hMtVal v, ← uint64_and_ne_zero_iff_toNat_land, ← triMasks_inter_nonempty_iff hlen u v]
      exact hint _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2
    refine ⟨hcard, ?_⟩
    by_cases hSne : S.Nonempty
    · rcases hSne with ⟨u₀, hu₀⟩
      exact hPeeled S hInterS ⟨u₀, hu₀, by rw [hEnd]; exact List.not_mem_nil⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      change EkrGoal (triMasks n).size mt earBits target S
      rw [hSne]
      have h1 : 1 ≤ target := hTarget ▸ one_le_catalan_sub_three_fast hn4 hn10
      exact ⟨Nat.zero_le _, fun hz => by simp at hz; omega⟩
  refine ⟨?_, ?_⟩
  · intro ℱ hℱ hint
    rcases hPullGoal ℱ hℱ hint with ⟨hcard, hGoal⟩
    rw [← hcard, hTarget]
    exact hGoal.1
  · intro ℱ hℱ hint
    constructor
    · intro hCardEq
      rcases hPullGoal ℱ hℱ hint with ⟨hcard, hGoal⟩
      rcases hGoal.2 (by omega) with ⟨b, hb_mem, hS_iff⟩
      have hb_lt : b < (chordsList n).length := by
        unfold checkEarBits at hEars
        rw [List.all_eq_true] at hEars
        have hb := hEars b hb_mem
        simp only [Bool.and_eq_true, Nat.blt_eq] at hb
        exact hb.1
      rcases checkEarBits_spec hn12 hEars hb_mem with ⟨he_ear, _⟩
      refine ⟨(chordsList n)[b]!, he_ear, fun T => ?_⟩
      constructor
      · intro hTℱ
        have hT_tri : IsTriangulation n T := hℱ T hTℱ
        let v := (triMasksTriangulationEquiv n hlen).symm ⟨T, hT_tri⟩
        have hv_dec : decodeMask n (triMasks n)[v.1] = T :=
          congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hT_tri⟩)
        have hvS : v ∈ Finset.univ.filter (fun i : Fin (triMasks n).size => decodeMask n (triMasks n)[i.1] ∈ ℱ) := by
          simp [hv_dec, hTℱ]
        have hbit : testBitNat (getDFast mt v.1 0) b = true := (hS_iff v).mp hvS
        rw [hMtVal v, testBitNat_eq_testBit] at hbit
        have htb64 : testBit64 (triMasks n)[v.1] b = true := hbit
        have he_mem : (chordsList n)[b]! ∈ T := by
          rw [← hv_dec, chord_mem_decodeMask_iff_testBit64 n hb_lt]
          exact htb64
        exact ⟨hT_tri, he_mem⟩
      · rintro ⟨hT_tri, he_mem⟩
        let v := (triMasksTriangulationEquiv n hlen).symm ⟨T, hT_tri⟩
        have hv_dec : decodeMask n (triMasks n)[v.1] = T :=
          congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hT_tri⟩)
        have htb64 : testBit64 (triMasks n)[v.1] b = true := by
          rw [← chord_mem_decodeMask_iff_testBit64 n hb_lt, hv_dec]
          exact he_mem
        have hbit : testBitNat (getDFast mt v.1 0) b = true := by
          rw [hMtVal v, testBitNat_eq_testBit]
          exact htb64
        have hvS := (hS_iff v).mpr hbit
        have hmem : decodeMask n (triMasks n)[v.1] ∈ ℱ := (Finset.mem_filter.mp hvS).2
        rwa [hv_dec] at hmem
    · rintro ⟨e, heStar⟩
      exact isEarStar_card_eq_catalan_le_ten hn4 hn10 heStar

/-! ## 7. Hilton-Milner Fast Branch-and-Bound, Subgoals, Stage Chunks, and Bridge -/

private theorem foldAndFast_testBit_iff (mt : FastTree Nat) :
    ∀ (cand : List Nat) (acc b : Nat),
      (foldAndFast mt cand acc).testBit b = true ↔
        acc.testBit b = true ∧ ∀ u ∈ cand, (getDFast mt u 0).testBit b = true
  | [], acc, b => by simp [foldAndFast]
  | u :: us, acc, b => by
    simp only [foldAndFast, evalNat_eq, List.mem_cons, forall_eq_or_imp]
    rw [foldAndFast_testBit_iff mt us (Nat.land acc (getDFast mt u 0)) b,
      nat_land_eq, Nat.testBit_and, Bool.and_eq_true]
    exact and_assoc

/-- Non-empty mask family with no single bit set across every member. -/
def IsFastNonStar (M : Nat) (mt : FastTree Nat) (S : Finset (Fin M)) : Prop :=
  S.Nonempty ∧ ¬ ∃ b : Nat, ∀ u ∈ S, (getDFast mt u.1 0).testBit b = true

private theorem isFastNonStar_image {M : Nat} {mt : FastTree Nat} {earBits : List Nat}
    {g : Fin M → Fin M} (hAuto : IsMaskAuto M mt earBits g)
    {S : Finset (Fin M)} (hNS : IsFastNonStar M mt S) :
    IsFastNonStar M mt (S.image g) := by
  rcases hNS with ⟨⟨u₀, hu₀⟩, hno⟩
  refine ⟨⟨g u₀, Finset.mem_image_of_mem g hu₀⟩, ?_⟩
  rintro ⟨c, hc_all⟩
  have hu₀_c : (getDFast mt (g u₀).1 0).testBit c = true :=
    hc_all (g u₀) (Finset.mem_image_of_mem g hu₀)
  rcases hAuto.pullback_bit c ⟨u₀, hu₀_c⟩ with ⟨b, hb⟩
  exact hno ⟨b, fun u hu => (hb u).symm.trans (hc_all (g u) (Finset.mem_image_of_mem g hu))⟩

/-- Specification satisfied by verified Hilton-Milner subgoal `sid`. -/
def HmSubSpec (M : Nat) (mt : FastTree Nat) (hmBound : Nat)
    (specTree : FastTree (List Nat × Nat × Nat × List Nat)) (sid : Nat) : Prop :=
  let sp := getDFast specTree sid emptyHmSpec60
  ∀ S : Finset (Fin M), IsFastIntersecting M mt S → IsFastNonStar M mt S →
    clqFinset M sp.1 ⊆ S →
    (clqFinset M sp.1).card = sp.2.1 →
    (∀ b : Nat, sp.2.2.1.testBit b = true → ∀ u ∈ clqFinset M sp.1, (getDFast mt u.1 0).testBit b = true) →
    (∀ u ∈ S, u ∉ clqFinset M sp.1 → testBit60 sp.2.2.2 u.1 = true) →
    S.card ≤ hmBound

/-- Verified prefix `0 .. numSpecs - 1` of the Hilton-Milner subgoal table. -/
def HmSubTable (M : Nat) (mt : FastTree Nat) (hmBound : Nat)
    (specTree : FastTree (List Nat × Nat × Nat × List Nat)) (numSpecs : Nat) : Prop :=
  ∀ sid < numSpecs, HmSubSpec M mt hmBound specTree sid

theorem hmSubTable_zero (M : Nat) (mt : FastTree Nat) (hmBound : Nat)
    (specTree : FastTree (List Nat × Nat × Nat × List Nat)) :
    HmSubTable M mt hmBound specTree 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private theorem checkHmBinNode60Fuel_sound (fuel M : Nat) (mt : FastTree Nat) (hmBound : Nat)
    (specTree : FastTree (List Nat × Nat × Nat × List Nat)) (maxSubId : Nat)
    (hSub : HmSubTable M mt hmBound specTree maxSubId) :
    ∀ (node : HmFastNode) (cliqueChunks : List Nat) (cliqueLen interMask : Nat) (cand : List Nat),
      cand.Nodup →
      checkHmBinNode60Fuel fuel M mt hmBound specTree maxSubId
        node cliqueChunks cliqueLen interMask cand = true →
      ∀ S : Finset (Fin M), IsFastIntersecting M mt S → IsFastNonStar M mt S →
        clqFinset M cliqueChunks ⊆ S →
        (clqFinset M cliqueChunks).card = cliqueLen →
        (∀ b : Nat, interMask.testBit b = true →
          ∀ u ∈ clqFinset M cliqueChunks, (getDFast mt u.1 0).testBit b = true) →
        (∀ u ∈ S, u ∉ clqFinset M cliqueChunks → u.1 ∈ cand) →
        S.card ≤ hmBound := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ hf; cases hf
  | succ fuel' ih =>
    intro node cliqueChunks cliqueLen interMask cand hCandNodup hNode
      S hInter hNS hClqSub hClqCard hInterBits hCandCov
    cases node with
    | leaf =>
      simp only [checkHmBinNode60Fuel, Bool.and_eq_true, Bool.or_eq_true,
        List.isEmpty_iff, Bool.not_eq_true'] at hNode
      rcases hNode with ⟨rfl, hble | hnz_b⟩
      · have hS_eq : S = clqFinset M cliqueChunks :=
          finset_eq_of_subset_and_sdiff_empty hClqSub fun u hu hnot =>
            List.not_mem_nil (hCandCov u hu hnot)
        rw [hS_eq, hClqCard]
        exact Nat.le_of_ble_eq_true hble
      · have hS_eq : S = clqFinset M cliqueChunks :=
          finset_eq_of_subset_and_sdiff_empty hClqSub fun u hu hnot =>
            List.not_mem_nil (hCandCov u hu hnot)
        have hnz : interMask ≠ 0 := nat_beq_eq_false_iff_ne.mp hnz_b
        rcases exists_testBit_of_ne_zero hnz with ⟨b, hb⟩
        exact absurd ⟨b, fun u hu => hInterBits b hb u (hS_eq ▸ hu)⟩ hNS.2
    | chordPrune =>
      simp only [checkHmBinNode60Fuel, Bool.not_eq_true'] at hNode
      have hnz : foldAndFast mt cand interMask ≠ 0 := nat_beq_eq_false_iff_ne.mp hNode
      rcases exists_testBit_of_ne_zero hnz with ⟨b, hb⟩
      rcases (foldAndFast_testBit_iff mt cand interMask b).mp hb with ⟨hb_inter, hb_cand⟩
      refine absurd ⟨b, fun u hu => ?_⟩ hNS.2
      by_cases huClq : u ∈ clqFinset M cliqueChunks
      · exact hInterBits b hb_inter u huClq
      · exact hb_cand u.1 (hCandCov u hu huClq)
    | subgoal sid =>
      unfold checkHmBinNode60Fuel at hNode
      rcases hsp : getDFast specTree sid emptyHmSpec60 with ⟨spClq, spLen, spInter, spCand⟩
      simp only [hsp, Bool.and_eq_true, nat_not_ble_iff_lt, listEqNat_eq_true_iff,
        List.all_eq_true] at hNode
      rcases hNode with ⟨hsid_lt, ⟨⟨⟨_, rfl⟩, hspLen_b⟩, hspInter_b⟩, hcand_all⟩
      have hspLen : cliqueLen = spLen := Nat.eq_of_beq_eq_true hspLen_b
      have hspInter : interMask = spInter := Nat.eq_of_beq_eq_true hspInter_b
      subst hspLen; subst hspInter
      have hSpec := hSub sid hsid_lt
      unfold HmSubSpec at hSpec
      rw [hsp] at hSpec
      exact hSpec S hInter hNS hClqSub hClqCard hInterBits
        fun u hu hnot => hcand_all u.1 (hCandCov u hu hnot)
    | colorPrune cb multis =>
      simp only [checkHmBinNode60Fuel, Bool.and_eq_true] at hNode
      rcases hNode with ⟨hble, hCol⟩
      have hle_bound : cliqueLen + cb ≤ hmBound := Nat.le_of_ble_eq_true hble
      let R := S \ clqFinset M cliqueChunks
      have hR_sub : ∀ u ∈ R, u.1 ∈ cand := fun u hu =>
        hCandCov u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2
      have hR_inter : ∀ u ∈ R, ∀ w ∈ R, Nat.land (getDFast mt u.1 0) (getDFast mt w.1 0) ≠ 0 :=
        fun u hu w hw => hInter u (Finset.mem_sdiff.mp hu).1 w (Finset.mem_sdiff.mp hw).1
      have hR_le : R.card ≤ cb := checkColors60_card_le hCandNodup hCol R hR_sub hR_inter
      have hScard_eq : R.card + (clqFinset M cliqueChunks).card = S.card := by
        have hunion : R ∪ clqFinset M cliqueChunks = S := Finset.sdiff_union_of_subset hClqSub
        have hdisj : Disjoint R (clqFinset M cliqueChunks) :=
          Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
        have hc := congrArg Finset.card hunion
        rwa [Finset.card_union_of_disjoint hdisj] at hc
      omega
    | split v onIn onOut =>
      unfold checkHmBinNode60Fuel at hNode
      simp only [filterStrict_eq, evalNat_eq, withForcedList_eq, Bool.and_eq_true,
        nat_not_ble_iff_lt, memNat_eq_true_iff] at hNode
      simp only [Bool.not_eq_true'] at hNode
      rcases hNode with ⟨⟨⟨hv_lt, hv_false⟩, _⟩, hIn, hOut⟩
      let vFin : Fin M := ⟨v, hv_lt⟩
      let remAfterV := cand.filter (fun u => Bool.not (Nat.beq u v))
      have hRemNodup : remAfterV.Nodup := hCandNodup.filter _
      by_cases hvS : vFin ∈ S
      · rcases clqFinset_setBit_of_false hv_lt hv_false with ⟨hNxtClq, hNxtCard⟩
        let nxtCand := remAfterV.filter (fun u =>
          Bool.not (Nat.beq (Nat.land (getDFast mt v 0) (getDFast mt u 0)) 0))
        refine ih onIn (setBit60 cliqueChunks v) (cliqueLen + 1)
          (Nat.land interMask (getDFast mt v 0)) nxtCand (hRemNodup.filter _) hIn
          S hInter hNS ?_ (hNxtCard.trans (congrArg (· + 1) hClqCard)) ?_ ?_
        · rw [hNxtClq]
          exact Finset.insert_subset_iff.mpr ⟨hvS, hClqSub⟩
        · intro b hb u hu
          rw [nat_land_eq, Nat.testBit_and, Bool.and_eq_true] at hb
          rw [hNxtClq, Finset.mem_insert] at hu
          rcases hu with rfl | hu'
          · exact hb.2
          · exact hInterBits b hb.1 u hu'
        · intro u hu hnot
          rw [hNxtClq, Finset.mem_insert, not_or] at hnot
          have hu_cand : u.1 ∈ cand := hCandCov u hu hnot.2
          have huv_ne : u.1 ≠ v := fun heq => hnot.1 (Fin.ext heq)
          have hu_rem : u.1 ∈ remAfterV := by
            simp [remAfterV, hu_cand, nat_beq_eq_false_iff_ne.mpr huv_ne]
          have hnz : Nat.land (getDFast mt v 0) (getDFast mt u.1 0) ≠ 0 := hInter vFin hvS u hu
          simp only [nxtCand, List.mem_filter, Bool.not_eq_true', hu_rem,
            nat_beq_eq_false_iff_ne.mpr hnz, and_self]
      · refine ih onOut cliqueChunks cliqueLen interMask remAfterV hRemNodup hOut
          S hInter hNS hClqSub hClqCard hInterBits ?_
        intro u hu hnot
        have hu_cand : u.1 ∈ cand := hCandCov u hu hnot
        have huv_ne : u.1 ≠ v := fun heq => hvS ((show u = vFin from Fin.ext heq) ▸ hu)
        simp [remAfterV, hu_cand, nat_beq_eq_false_iff_ne.mpr huv_ne]

/-- 1-step subgoal table extension lemma for Hilton-Milner certificates. -/
theorem hmSubTable_step {M : Nat} {mt : FastTree Nat} {hmBound : Nat}
    {specTree : FastTree (List Nat × Nat × Nat × List Nat)} {k : Nat}
    {treeWords : List (List Nat)}
    (hPrev : HmSubTable M mt hmBound specTree k)
    (hCur : checkHmSubgoal60 M mt hmBound specTree k treeWords = true) :
    HmSubTable M mt hmBound specTree (k + 1) := by
  intro sid hsid
  rcases Nat.lt_succ_iff_lt_or_eq.mp hsid with hlt | rfl
  · exact hPrev sid hlt
  · unfold checkHmSubgoal60 at hCur
    unfold HmSubSpec
    dsimp only
    rcases hsp : getDFast specTree sid emptyHmSpec60 with ⟨clqChunks, clqLen, interMask, candChunks⟩
    dsimp only
    simp only [hsp, chunksToList60_eq] at hCur
    cases hdec : decodeHmSubNode60 treeWords
    · simp [hdec] at hCur
    · rename_i root
      simp only [hdec, Bool.and_eq_true] at hCur
      intro S hInter hNS hClqSub hClqCard hInterBits hCandBits
      exact checkHmBinNode60Fuel_sound 45 M mt hmBound specTree sid
        hPrev root clqChunks clqLen interMask (chunksList60 M candChunks)
        (chunksList60_nodup M candChunks) hCur.2.2 S hInter hNS hClqSub hClqCard hInterBits
        fun u hu hnot => (mem_chunksList60_iff M candChunks u.1).mpr ⟨u.2, hCandBits u hu hnot⟩

/-- Forward stage-peeling invariant across `availMask` checkpoints for Hilton-Milner certificates. -/
structure HmAvailState (M : Nat) (mt rTree sTree : FastTree Nat)
    (masksNat : List Nat) (hmBound : Nat) (availMask : List Nat) : Prop where
  mt_ok : checkTreeAt mt 0 masksNat = true
  masks_len : masksNat.length = M
  exists_gens : ∃ (earBits : List Nat) (f_rot f_refl : Fin M → Fin M),
    (∀ u : Fin M, getDFast rTree u.1 0 = (f_rot u).1) ∧
    (∀ u : Fin M, getDFast sTree u.1 0 = (f_refl u).1) ∧
    IsMaskAuto M mt earBits f_rot ∧
    IsMaskAuto M mt earBits f_refl ∧
    (∀ u : Fin M, (f_rot u).1 ∈ chunksList60 M availMask ↔ u.1 ∈ chunksList60 M availMask) ∧
    (∀ u : Fin M, (f_refl u).1 ∈ chunksList60 M availMask ↔ u.1 ∈ chunksList60 M availMask)
  peeled_goal : ∀ S : Finset (Fin M), IsFastIntersecting M mt S → IsFastNonStar M mt S →
    (∃ u ∈ S, u.1 ∉ chunksList60 M availMask) →
    S.card ≤ hmBound

/-- Initializes `HmAvailState` at `availMask0` from `mt_ok`, `gen_ok`, and `hmAvail_init_ok`. -/
theorem hmAvail_init {M : Nat} (hmBound : Nat) {mt rTree sTree : FastTree Nat}
    {masksNat earBits rotB rotInv reflB reflInv : List Nat} {genWords : List (List Nat)}
    {availMask0 : List Nat}
    (hMt : checkTreeAt mt 0 masksNat = true)
    (hGen : checkDihedralGenerators60 M mt rTree sTree masksNat earBits
      rotB rotInv reflB reflInv genWords = true)
    (hInit : chunksToList60 M availMask0 (fun xs => listEqNat xs (List.range M)) = true) :
    HmAvailState M mt rTree sTree masksNat hmBound availMask0 := by
  rcases checkDihedralGenerators60_spec hMt hGen with ⟨hMLen, f_rot, f_refl, hr, hs, hAR, hAS⟩
  rw [chunksToList60_eq, listEqNat_eq_true_iff] at hInit
  refine ⟨hMt, hMLen, ⟨earBits, f_rot, f_refl, hr, hs, hAR, hAS, ?_, ?_⟩, ?_⟩
  · intro u; rw [hInit]; simp [(f_rot u).2, u.2]
  · intro u; rw [hInit]; simp [(f_refl u).2, u.2]
  · rintro S _ _ ⟨u, _, hnot⟩
    rw [hInit] at hnot
    exact absurd (List.mem_range.mpr u.2) hnot

private theorem checkHmStageChunkLoop60_sound {M : Nat} {mt rTree sTree : FastTree Nat}
    {earBits : List Nat} {hmBound : Nat}
    {specTree : FastTree (List Nat × Nat × Nat × List Nat)} {maxSubId : Nat}
    {f_rot f_refl : Fin M → Fin M}
    (hSub : HmSubTable M mt hmBound specTree maxSubId)
    (hr : ∀ u : Fin M, getDFast rTree u.1 0 = (f_rot u).1)
    (hs : ∀ u : Fin M, getDFast sTree u.1 0 = (f_refl u).1)
    (hAR : IsMaskAuto M mt earBits f_rot) (hAS : IsMaskAuto M mt earBits f_refl)
    (availTarget : List Nat) :
    ∀ (stages : List HmFastStage) (avail : List Nat),
      avail.Nodup →
      (∀ u : Fin M, (f_rot u).1 ∈ avail ↔ u.1 ∈ avail) →
      (∀ u : Fin M, (f_refl u).1 ∈ avail ↔ u.1 ∈ avail) →
      (∀ S : Finset (Fin M), IsFastIntersecting M mt S → IsFastNonStar M mt S →
        (∃ u ∈ S, u.1 ∉ avail) → S.card ≤ hmBound) →
      checkHmStageChunkLoop60 M mt hmBound specTree maxSubId
        rTree sTree avail availTarget stages = true →
      availTarget.Nodup →
      (∀ u : Fin M, (f_rot u).1 ∈ availTarget ↔ u.1 ∈ availTarget) ∧
      (∀ u : Fin M, (f_refl u).1 ∈ availTarget ↔ u.1 ∈ availTarget) ∧
      (∀ S : Finset (Fin M), IsFastIntersecting M mt S → IsFastNonStar M mt S →
        (∃ u ∈ S, u.1 ∉ availTarget) → S.card ≤ hmBound)
  | [], avail, _, hAvR, hAvS, hPeeled, hLoop, _ => by
    simp only [checkHmStageChunkLoop60, listEqNat_eq_true_iff] at hLoop
    subst hLoop
    exact ⟨hAvR, hAvS, hPeeled⟩
  | st :: rest, avail, hAvNodup, hAvR, hAvS, hPeeled, hLoop, hTgtNodup => by
    unfold checkHmStageChunkLoop60 at hLoop
    simp only [evalNat_eq, withForcedList_eq, filterStrict_eq, Bool.and_eq_true] at hLoop
    rcases hLoop with ⟨hOrb, hRoot, hRest⟩
    rcases checkStageOrb_spec hr hs hAR hAS hAvR hAvS hOrb with
      ⟨hrep_lt, hMemR, hMemS, hCodes⟩
    let nextAvail := avail.filter (fun u => Bool.not (memNat u st.orbitMembers))
    have hNextMem : ∀ x : Nat, x ∈ nextAvail ↔ x ∈ avail ∧ x ∉ st.orbitMembers := by
      intro x
      simp only [nextAvail, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
        memNat_eq_true_iff]
    have hNextR : ∀ u : Fin M, (f_rot u).1 ∈ nextAvail ↔ u.1 ∈ nextAvail := by
      intro u; rw [hNextMem, hNextMem, hAvR u, hMemR u]
    have hNextS : ∀ u : Fin M, (f_refl u).1 ∈ nextAvail ↔ u.1 ∈ nextAvail := by
      intro u; rw [hNextMem, hNextMem, hAvS u, hMemS u]
    refine checkHmStageChunkLoop60_sound hSub hr hs hAR hAS availTarget rest nextAvail
      (hAvNodup.filter _) hNextR hNextS ?_ hRest hTgtNodup
    intro S hInter hNS ⟨u₀, hu₀S, hu₀NotNext⟩
    by_cases hAllAv : ∀ u ∈ S, u.1 ∈ avail
    · have hu₀Av : u₀.1 ∈ avail := hAllAv u₀ hu₀S
      have hu₀Orb : u₀.1 ∈ st.orbitMembers := by
        by_contra hnotOrb
        exact hu₀NotNext ((hNextMem u₀.1).mpr ⟨hu₀Av, hnotOrb⟩)
      rcases hCodes u₀ hu₀Orb with ⟨g, hAutoG, hAvG, hgRep⟩
      let S' := S.image g
      have hInter' : IsFastIntersecting M mt S' := by
        intro w₁ hw₁ w₂ hw₂
        rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
        exact (hAutoG.preserves_inter u₁ u₂).mpr (hInter u₁ hu₁ u₂ hu₂)
      have hNS' : IsFastNonStar M mt S' := isFastNonStar_image hAutoG hNS
      let repFin : Fin M := ⟨st.rep, hrep_lt⟩
      have hrep_eq : g u₀ = repFin := Fin.ext hgRep
      have hrep_mem : repFin ∈ S' := hrep_eq ▸ Finset.mem_image_of_mem g hu₀S
      have hClqEq := clqFinset_zeros24_setBit hrep_lt
      have hClqSub : clqFinset M (setBit60 zeros24 st.rep) ⊆ S' := by
        rw [hClqEq]; exact Finset.singleton_subset_iff.mpr hrep_mem
      have hClqCard : (clqFinset M (setBit60 zeros24 st.rep)).card = 1 := by
        rw [hClqEq]; exact Finset.card_singleton repFin
      have hInterBits : ∀ b : Nat, (getDFast mt st.rep 0).testBit b = true →
          ∀ u ∈ clqFinset M (setBit60 zeros24 st.rep), (getDFast mt u.1 0).testBit b = true := by
        intro b hb u hu
        rw [hClqEq, Finset.mem_singleton] at hu
        subst hu
        exact hb
      let initCand := avail.filter (fun u =>
        Bool.not (Nat.beq u st.rep) &&
        Bool.not (Nat.beq (Nat.land (getDFast mt st.rep 0) (getDFast mt u 0)) 0))
      have hCardLe : S'.card ≤ hmBound :=
        checkHmBinNode60Fuel_sound 45 M mt hmBound specTree maxSubId
          hSub st.rootTree (setBit60 zeros24 st.rep) 1 (getDFast mt st.rep 0) initCand
          (hAvNodup.filter _) hRoot S' hInter' hNS' hClqSub hClqCard hInterBits fun w hw hnotClq => by
            rw [hClqEq, Finset.mem_singleton] at hnotClq
            rcases Finset.mem_image.mp hw with ⟨u, huS, rfl⟩
            have hwAv : (g u).1 ∈ avail := (hAvG u).mpr (hAllAv u huS)
            have hwNe : (g u).1 ≠ st.rep := fun heq => hnotClq (Fin.ext heq)
            have hwNz : Nat.land (getDFast mt st.rep 0) (getDFast mt (g u).1 0) ≠ 0 :=
              hInter' repFin hrep_mem (g u) hw
            simp only [initCand, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', hwAv,
              nat_beq_eq_false_iff_ne.mpr hwNe, nat_beq_eq_false_iff_ne.mpr hwNz, and_self]
      rwa [Finset.card_image_of_injective _ hAutoG.bijective.injective] at hCardLe
    · push Not at hAllAv
      exact hPeeled S hInter hNS hAllAv

/-- 1-step stage-chunk extension lemma for Hilton-Milner certificates. -/
theorem hmAvail_step {M : Nat} {mt rTree sTree : FastTree Nat} {masksNat : List Nat}
    {hmBound : Nat} {specTree : FastTree (List Nat × Nat × Nat × List Nat)} {numSpecs : Nat}
    {availIn availOut : List Nat} {stageWords : List (List Nat)}
    (hSt : HmAvailState M mt rTree sTree masksNat hmBound availIn)
    (hSub : HmSubTable M mt hmBound specTree numSpecs)
    (hChunk : checkHmStageChunk60 M mt hmBound specTree numSpecs
      rTree sTree availIn availOut stageWords = true) :
    HmAvailState M mt rTree sTree masksNat hmBound availOut := by
  rcases hSt with ⟨hMt, hMLen, ⟨earBits, f_rot, f_refl, hr, hs, hAR, hAS, hAvR, hAvS⟩, hPeeled⟩
  unfold checkHmStageChunk60 at hChunk
  simp only [chunksToList60_eq, withForcedList_eq] at hChunk
  rcases checkHmStageChunkLoop60_sound hSub hr hs hAR hAS (chunksList60 M availOut)
      (decodeHmStages60 stageWords) (chunksList60 M availIn) (chunksList60_nodup M availIn)
      hAvR hAvS hPeeled hChunk (chunksList60_nodup M availOut) with
    ⟨hOutR, hOutS, hOutPeeled⟩
  exact ⟨hMt, hMLen, ⟨earBits, f_rot, f_refl, hr, hs, hAR, hAS, hOutR, hOutS⟩, hOutPeeled⟩

private theorem encodeFrom_out_false {i : ℕ} {cs : List (ℕ × ℕ)}
    (T : Finset (ℕ × ℕ)) (hlen : i + cs.length ≤ 64) {j : ℕ} (hj64 : j < 64)
    (hj : j < i ∨ i + cs.length ≤ j) :
    testBit64 (encodeFrom i cs T) j = false := by
  induction cs generalizing i with
  | nil => simp [encodeFrom]
  | cons c cs ih =>
    simp only [List.length_cons] at hlen hj
    have hi64 : i < 64 := by omega
    have hji : j ≠ i := by omega
    have hrest := @ih (i + 1) (by omega) (by omega)
    simp only [encodeFrom]
    split_ifs
    · simp [testBit64_chordBit hi64 hj64, hji, hrest]
    · exact hrest

private theorem checkNodupNat_iff_fast (xs : List ℕ) :
    checkNodupNat xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [checkNodupNat]
  | cons x rest ih => simp [checkNodupNat, List.nodup_cons, List.contains_eq_mem, ih]

private theorem nodup_map_on_fast {α β : Type*} {l : List α} {f : α → β}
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

private theorem allOnes64_getLsbD_fast (b : ℕ) (hb : b < 64) :
    (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD b = true := by
  have : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
  rw [this, BitVec.getLsbD_allOnes]
  exact decide_eq_true hb

private theorem foldl_and_getLsbD_true_fast (xs : List ℕ) (f : ℕ → UInt64) (init : UInt64)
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

/-- Concludes both the Hilton-Milner upper bound and witness attainment once the stage-chunk
chain reaches an empty `availEnd` mask and `checkHmWitness` succeeds. -/
theorem hmAvail_finish {n M hmBound : Nat} {mt rTree sTree : FastTree Nat}
    {masksNat availEnd witnessIndices : List Nat}
    (hn12 : n ≤ 12)
    (hMasks : masksNat = (triMasks n).toList.map UInt64.toNat)
    (hSt : HmAvailState M mt rTree sTree masksNat hmBound availEnd)
    (hEnd : chunksToList60 M availEnd List.isEmpty = true)
    (hWit : checkHmWitness n hmBound witnessIndices = true) :
    (∀ ℱ, IsNonTrivialIntersecting n ℱ → ℱ.card ≤ hmBound) ∧
      (∃ ℱ, IsNonTrivialIntersecting n ℱ ∧ ℱ.card = hmBound) := by
  rcases hSt with ⟨hMt, hMLen, _, hPeeled⟩
  rw [chunksToList60_eq, List.isEmpty_iff] at hEnd
  have hlen : (chordsList n).length ≤ 64 := chordsList_len_le_64_of_le_12 hn12
  have hSizeEq : (triMasks n).size = M := by
    have hl := congrArg List.length hMasks
    rw [List.length_map, Array.length_toList] at hl
    exact hl.symm.trans hMLen
  subst hSizeEq
  have hMtVal : ∀ u : Fin (triMasks n).size,
      getDFast mt u.1 0 = ((triMasks n)[u.1]).toNat := by
    intro u
    have h0 := checkTreeAt_spec mt 0 masksNat hMt u.1 (by omega)
    simpa [hMasks] using h0
  constructor
  · intro ℱ ⟨⟨hℱ, hint⟩, hneℱ, hno⟩
    let S : Finset (Fin (triMasks n).size) :=
      Finset.univ.filter (fun i => decodeMask n (triMasks n)[i.1] ∈ ℱ)
    have himg : S.image (fun i => decodeMask n (triMasks n)[i.1]) = ℱ := by
      ext T
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hT
        let i := (triMasksTriangulationEquiv n hlen).symm ⟨T, hℱ T hT⟩
        have hi_eq : decodeMask n (triMasks n)[i.1] = T :=
          congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hℱ T hT⟩)
        exact ⟨i, hi_eq.symm ▸ hT, hi_eq⟩
    have hcard : S.card = ℱ.card := by
      rw [← himg, Finset.card_image_of_injective _ (decodeMask_triMasks_inj_fast hlen)]
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact Finset.card_pos.mpr hneℱ
    have hInterS : IsFastIntersecting (triMasks n).size mt S := by
      intro u hu v hv
      rw [hMtVal u, hMtVal v, ← uint64_and_ne_zero_iff_toNat_land, ← triMasks_inter_nonempty_iff hlen u v]
      exact hint _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2
    have hNSS : IsFastNonStar (triMasks n).size mt S := by
      refine ⟨hSne, ?_⟩
      rintro ⟨b, hb_all⟩
      rcases hSne with ⟨u₀, hu₀⟩
      have hu₀_tb : ((triMasks n)[u₀.1]).toNat.testBit b = true := by
        rw [← hMtVal u₀]; exact hb_all u₀ hu₀
      have hb64 : b < 64 := by
        by_contra hge
        have hlt2 : ((triMasks n)[u₀.1]).toNat < 2 ^ 64 := ((triMasks n)[u₀.1]).toBitVec.isLt
        have hsh0 : Nat.shiftRight ((triMasks n)[u₀.1]).toNat 64 = 0 := by
          rw [nat_shiftRight_eq, Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt hlt2
        rw [testBit_false_of_shiftRight_eq_zero hsh0 (by omega)] at hu₀_tb
        cases hu₀_tb
      by_cases hb_lt : b < (chordsList n).length
      · apply hno
        refine ⟨(chordsList n)[b]!, fun T hTℱ => ?_⟩
        let v := (triMasksTriangulationEquiv n hlen).symm ⟨T, hℱ T hTℱ⟩
        have hv_dec : decodeMask n (triMasks n)[v.1] = T :=
          congrArg Subtype.val ((triMasksTriangulationEquiv n hlen).apply_symm_apply ⟨T, hℱ T hTℱ⟩)
        have hvS : v ∈ S := by simp [S, hv_dec, hTℱ]
        have hv_bit : testBit64 (triMasks n)[v.1] b = true := by
          change ((triMasks n)[v.1]).toNat.testBit b = true
          rw [← hMtVal v]; exact hb_all v hvS
        rw [← hv_dec, chord_mem_decodeMask_iff_testBit64 n hb_lt]
        exact hv_bit
      · have hu₀_bit : testBit64 (triMasks n)[u₀.1] b = true := hu₀_tb
        rw [← encodeFinset_decodeMask_triMasks hlen u₀] at hu₀_bit
        have hout :
            testBit64 (encodeFrom 0 (chordsList n) (decodeMask n (triMasks n)[u₀.1])) b = false :=
          encodeFrom_out_false _ (by simpa using hlen) hb64 (Or.inr (by omega))
        change testBit64 (encodeFrom 0 (chordsList n) (decodeMask n (triMasks n)[u₀.1])) b = true at hu₀_bit
        rw [hout] at hu₀_bit
        cases hu₀_bit
    rcases hSne with ⟨u₀, hu₀⟩
    rw [← hcard]
    exact hPeeled S hInterS hNSS ⟨u₀, hu₀, by rw [hEnd]; exact List.not_mem_nil⟩
  · unfold checkHmWitness at hWit
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hWit
    rcases hWit with ⟨⟨⟨⟨⟨hnd_raw, hlen_w⟩, hpos⟩, hbounds⟩, hpair⟩, hfold0⟩
    have hnd_idx : witnessIndices.Nodup := (checkNodupNat_iff_fast witnessIndices).mp hnd_raw
    let wList : List (Finset (ℕ × ℕ)) :=
      witnessIndices.map (fun u => decodeMask n (triMasks n)[u]!)
    let ℱ : Finset (Finset (ℕ × ℕ)) := wList.toFinset
    have hw_nodup : wList.Nodup := by
      refine nodup_map_on_fast hnd_idx (fun u hu v hv heq => ?_)
      have hu_lt : u < (triMasks n).size := hbounds u hu
      have hv_lt : v < (triMasks n).size := hbounds v hv
      rw [getElem!_pos (triMasks n) u hu_lt, getElem!_pos (triMasks n) v hv_lt] at heq
      exact congrArg Fin.val (@decodeMask_triMasks_inj_fast n hlen ⟨u, hu_lt⟩ ⟨v, hv_lt⟩ heq)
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
      rw [getElem!_pos (triMasks n) u hu_lt, getElem!_pos (triMasks n) v hv_lt] at hnz ⊢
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
      have htrue := foldl_and_getLsbD_true_fast witnessIndices (fun u => (triMasks n)[u]!)
        0xFFFFFFFFFFFFFFFF b (allOnes64_getLsbD_fast b hb64) hall_b
      rw [hfold0, show (0 : UInt64).toBitVec.getLsbD b = false from BitVec.getLsbD_zero] at htrue
      cases htrue
    exact ⟨ℱ, ⟨⟨hℱ_tri, hℱ_inter⟩, hℱ_ne, hℱ_no⟩, hcard⟩

end KalaiMeagher
