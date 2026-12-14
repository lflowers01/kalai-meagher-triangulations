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

/-!
# Mathlib-Free `60`-Bit Scalar Certificate Verifiers, Replay for `4 ≤ n ≤ 9` and `HM(7..8)`, and `LP(5..8)` Payloads

Stores the packed `60`-bit RPN certificate data and `decide +kernel` replay lemmas for EKR
(`4 ≤ n ≤ 9`) and `HM(7..8)` alongside the primal/dual `LP(5..8)` payload lists (replayed via
`decide +kernel` and `bridge_fractional_clique` in `KalaiMeagher/Certificates.lean`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace KalaiMeagher

inductive FastNode where
  | leaf (earBit? : Option Nat)
  | subgoal (subId : Nat)
  | colorPrune (colorBound : Nat) (multiClasses : List (List Nat))
  | split (v : Nat) (onIn : FastNode) (onOut : FastNode)

structure FastStage where
  rep : Nat
  orbitMembers : List Nat
  codes : List Nat
  rootTree : FastNode

inductive HmFastNode where
  | leaf
  | chordPrune
  | subgoal (subId : Nat)
  | colorPrune (colorBound : Nat) (multiClasses : List (List Nat))
  | split (v : Nat) (onIn : HmFastNode) (onOut : HmFastNode)

structure HmFastStage where
  rep : Nat
  orbitMembers : List Nat
  codes : List Nat
  rootTree : HmFastNode

inductive FastTree (a : Type) where
  | empty : FastTree a
  | node : Nat -> a -> FastTree a -> FastTree a -> FastTree a

def zeros24 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def emptySpec60 : List Nat × Nat × List Nat := ([], 0, [])
def emptyHmSpec60 : List Nat × Nat × Nat × List Nat := ([], 0, 0, [])

def evalNat {a : Type} (x : Nat) (k : Nat -> a) : a :=
  Nat.casesOn (motive := fun _ => a) (Nat.add x 1) (k 0) (fun xLit => k xLit)

def withForcedList {a b : Type} (xs : List a) (k : List a -> b) : b :=
  match xs with
  | [] => k []
  | h :: t => k (h :: t)

def revListAux {a : Type} : List a -> List a -> List a
  | [], acc => acc
  | x :: xs, acc => revListAux xs (x :: acc)

def filterRevAux (p : Nat -> Bool) : List Nat -> List Nat -> List Nat
  | [], acc => acc
  | x :: xs, acc =>
    match p x with
    | true => filterRevAux p xs (x :: acc)
    | false => filterRevAux p xs acc

def filterStrict {b : Type} (p : Nat -> Bool) (xs : List Nat) (k : List Nat -> b) : b :=
  withForcedList (revListAux (filterRevAux p xs []) []) k

def prependList {a : Type} : List a -> List a -> List a
  | [], ys => ys
  | x :: xs, ys => x :: prependList xs ys

def concatLists {a : Type} : List (List a) -> List a
  | [] => []
  | b :: bs => prependList b (concatLists bs)

def strictNatListAux : List Nat -> List Nat -> List Nat
  | [], acc => acc
  | x :: xs, acc => evalNat x fun x' => strictNatListAux xs (x' :: acc)

def strictNatList {b : Type} (xs : List Nat) (k : List Nat -> b) : b :=
  withForcedList (revListAux (strictNatListAux xs []) []) k

def memNat (u : Nat) : List Nat -> Bool
  | [] => false
  | x :: xs =>
    match Nat.beq u x with
    | true => true
    | false => memNat u xs

def listEqNat : List Nat -> List Nat -> Bool
  | [], [] => true
  | a :: as, b :: bs =>
    match Nat.beq a b with
    | true => listEqNat as bs
    | false => false
  | _, _ => false

def isStrictSorted : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    match Nat.ble b a with
    | true => false
    | false => isStrictSorted (b :: rest)

def unpackWord60 (w : Nat) (acc : List Nat) : List Nat :=
  evalNat (Nat.land w 4095) fun a0 =>
    evalNat (Nat.land (Nat.shiftRight w 12) 4095) fun a1 =>
      evalNat (Nat.land (Nat.shiftRight w 24) 4095) fun a2 =>
        evalNat (Nat.land (Nat.shiftRight w 36) 4095) fun a3 =>
          evalNat (Nat.land (Nat.shiftRight w 48) 4095) fun a4 =>
            a0 :: a1 :: a2 :: a3 :: a4 :: acc

def unpackBlk60 : List Nat -> List Nat -> List Nat
  | [], acc => acc
  | w :: ws, acc => unpackWord60 w (unpackBlk60 ws acc)

def unpack60Blocks : List (List Nat) -> List Nat
  | [] => []
  | b :: bs => unpackBlk60 b (unpack60Blocks bs)

inductive Fuel where
  | one : Fuel
  | dbl : Fuel -> Fuel

def f0 : Fuel := .one
def f4 : Fuel := .dbl (.dbl (.dbl (.dbl f0)))
def f6 : Fuel := .dbl (.dbl f4)
def f8 : Fuel := .dbl (.dbl f6)
def f11 : Fuel := .dbl (.dbl (.dbl f8))

def mergeSortedGo (x : Nat) (xs : List Nat) (mergeXs : List Nat -> List Nat) : List Nat -> List Nat
  | [] => x :: xs
  | y :: ys' =>
    match Nat.ble x y with
    | true => x :: mergeXs (y :: ys')
    | false => y :: mergeSortedGo x xs mergeXs ys'

def mergeSortedFast : List Nat -> List Nat -> List Nat
  | [], ys => ys
  | x :: xs, ys => mergeSortedGo x xs (mergeSortedFast xs) ys

def mergePairsFast : List (List Nat) -> List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeSortedFast a b :: mergePairsFast rest

def mergeAllFast : Fuel -> List (List Nat) -> List Nat
  | .one, xss => xss.foldl mergeSortedFast []
  | .dbl f, xss =>
    match xss with
    | [] => []
    | [a] => a
    | _ => mergeAllFast f (mergePairsFast xss)

def mergeSortFast (xs : List Nat) : List Nat :=
  mergeAllFast f11 (xs.map (· :: []))

def isSubsetSortedGo (a : Nat) (subAs : List Nat -> Bool) : List Nat -> Bool
  | [] => false
  | b :: bs' =>
    match Nat.beq a b with
    | true => subAs (b :: bs')
    | false =>
      match Nat.ble a b with
      | true => false
      | false => isSubsetSortedGo a subAs bs'

def isSubsetSortedFast : List Nat -> List Nat -> Bool
  | [], _ => true
  | a :: as, bs => isSubsetSortedGo a (isSubsetSortedFast as) bs

def runFuel {s : Type} (step : s -> Bool × s) : Fuel -> Bool × s -> Bool × s
  | .one, p =>
    match p with
    | (false, st) => (false, st)
    | (true, st) => step st
  | .dbl f, p =>
    match p with
    | (false, st) => (false, st)
    | (true, st) => runFuel step f (runFuel step f (true, st))

def takeSplitStep : Nat × List Nat × List Nat -> Bool × (Nat × List Nat × List Nat)
  | (0, xs, acc) => (false, (0, xs, acc))
  | (_, [], acc) => (false, (0, [], acc))
  | (k, x :: xs, acc) =>
    evalNat (k - 1) fun k' =>
      evalNat x fun x' =>
        (Bool.not (Nat.beq k' 0), (k', xs, x' :: acc))

def takeSplitN (k : Nat) (xs : List Nat) : List Nat × List Nat :=
  match Nat.beq k 0 with
  | true => ([], xs)
  | false =>
    match (runFuel takeSplitStep f11 (true, (k, xs, []))).2 with
    | (_, rem, revAcc) => (revListAux revAcc [], rem)

def readClassesStep : Nat × List Nat × List (List Nat) -> Bool × (Nat × List Nat × List (List Nat))
  | (0, xs, acc) => (false, (0, xs, acc))
  | (_, [], acc) => (false, (0, [], acc))
  | (rem, cnt :: xs, acc) =>
    evalNat (rem - 1) fun rem' =>
      match takeSplitN cnt xs with
      | (cls, xs1) =>
        withForcedList cls fun cls' =>
          (Bool.not (Nat.beq rem' 0), (rem', xs1, cls' :: acc))

def readClassesN (nm : Nat) (xs : List Nat) : List (List Nat) × List Nat :=
  match Nat.beq nm 0 with
  | true => ([], xs)
  | false =>
    match (runFuel readClassesStep f11 (true, (nm, xs, []))).2 with
    | (_, rem, revAcc) => (revListAux revAcc [], rem)

def decBinStep : (List Nat × List FastNode × List FastStage) -> Bool × (List Nat × List FastNode × List FastStage)
  | ([], stk, stg) => (false, ([], stk, stg))
  | (0 :: rest, stk, stg) => (false, (rest, stk, stg))
  | (1 :: xs, stk, stg) => (true, (xs, .leaf none :: stk, stg))
  | (2 :: e :: xs, stk, stg) =>
    evalNat e fun e' => (true, (xs, .leaf (some e') :: stk, stg))
  | (5 :: sid :: xs, stk, stg) =>
    evalNat sid fun sid' => (true, (xs, .subgoal sid' :: stk, stg))
  | (6 :: cb :: nm :: xs, stk, stg) =>
    evalNat cb fun cb' =>
      match readClassesN nm xs with
      | (multis, xs1) =>
        withForcedList multis fun multis' =>
          (true, (xs1, .colorPrune cb' multis' :: stk, stg))
  | (7 :: v :: xs, onIn :: onOut :: stk', stg) =>
    evalNat v fun v' => (true, (xs, .split v' onIn onOut :: stk', stg))
  | (4 :: rep :: no :: xs, root :: stk', stg) =>
    evalNat rep fun rep' =>
      match takeSplitN no xs with
      | (orb, xs1) =>
        match takeSplitN no xs1 with
        | (codes, xs2) =>
          withForcedList orb fun orb' =>
            withForcedList codes fun codes' =>
              (true, (xs2, stk', { rep := rep', orbitMembers := orb', codes := codes', rootTree := root } :: stg))
  | (xs, stk, stg) => (false, (xs, stk, stg))

def decHmBinStep : (List Nat × List HmFastNode × List HmFastStage) ->
    Bool × (List Nat × List HmFastNode × List HmFastStage)
  | ([], stk, stg) => (false, ([], stk, stg))
  | (0 :: rest, stk, stg) => (false, (rest, stk, stg))
  | (1 :: xs, stk, stg) => (true, (xs, .leaf :: stk, stg))
  | (2 :: xs, stk, stg) => (true, (xs, .chordPrune :: stk, stg))
  | (5 :: sid :: xs, stk, stg) =>
    evalNat sid fun sid' => (true, (xs, .subgoal sid' :: stk, stg))
  | (6 :: cb :: nm :: xs, stk, stg) =>
    evalNat cb fun cb' =>
      match readClassesN nm xs with
      | (multis, xs1) =>
        withForcedList multis fun multis' =>
          (true, (xs1, .colorPrune cb' multis' :: stk, stg))
  | (7 :: v :: xs, onIn :: onOut :: stk', stg) =>
    evalNat v fun v' => (true, (xs, .split v' onIn onOut :: stk', stg))
  | (4 :: rep :: no :: xs, root :: stk', stg) =>
    evalNat rep fun rep' =>
      match takeSplitN no xs with
      | (orb, xs1) =>
        match takeSplitN no xs1 with
        | (codes, xs2) =>
          withForcedList orb fun orb' =>
            withForcedList codes fun codes' =>
              (true, (xs2, stk', { rep := rep', orbitMembers := orb', codes := codes', rootTree := root } :: stg))
  | (xs, stk, stg) => (false, (xs, stk, stg))

def decodeStages60 (ws : List (List Nat)) : List FastStage :=
  (runFuel decBinStep f6 (true, (unpack60Blocks ws, [], []))).2.2.2

def decodeSubNode60 (ws : List (List Nat)) : Option FastNode :=
  match (runFuel decBinStep f6 (true, (unpack60Blocks ws, [], []))).2.2.1 with
  | root :: _ => some root
  | [] => none

def decodeHmStages60 (ws : List (List Nat)) : List HmFastStage :=
  (runFuel decHmBinStep f6 (true, (unpack60Blocks ws, [], []))).2.2.2

def decodeHmSubNode60 (ws : List (List Nat)) : Option HmFastNode :=
  match (runFuel decHmBinStep f6 (true, (unpack60Blocks ws, [], []))).2.2.1 with
  | root :: _ => some root
  | [] => none

def decodeTwoGenPerms60 (ws : List (List Nat)) : Nat × List Nat × List Nat :=
  match unpack60Blocks ws with
  | plen :: xs =>
    evalNat plen fun plen' =>
      match takeSplitN plen' xs with
      | (rotP, xs1) =>
        match takeSplitN plen' xs1 with
        | (reflP, _) => (plen', rotP, reflP)
  | [] => (0, [], [])

def getDFast {a : Type} (t : FastTree a) (i : Nat) (d : a) : a :=
  match t with
  | .empty => d
  | .node k v l r =>
    match Nat.beq i k with
    | true => v
    | false =>
      match Nat.ble i k with
      | true => getDFast l i d
      | false => getDFast r i d

def checkTreeAt (t : FastTree Nat) : Nat -> List Nat -> Bool
  | _, [] => true
  | i, m :: ms =>
    match Nat.beq (getDFast t i 0) m with
    | true => evalNat (i + 1) fun i' => checkTreeAt t i' ms
    | false => false

def forceNatTree : FastTree Nat -> Bool × FastTree Nat
  | .empty => (true, .empty)
  | .node idx val l r =>
    evalNat idx fun idx' =>
      evalNat val fun val' =>
        match forceNatTree l with
        | (false, _) => (false, .empty)
        | (true, l') =>
          match forceNatTree r with
          | (false, _) => (false, .empty)
          | (true, r') => (true, .node idx' val' l' r')

def strictNatTree {b : Type} (t : FastTree Nat) (k : FastTree Nat -> b) : b :=
  match forceNatTree t with
  | (false, _) => k .empty
  | (true, t') => k t'

def buildTreeF : Fuel -> List Nat -> Nat -> Nat -> FastTree Nat × List Nat
  | .one, xs, lo, cnt =>
    match Nat.beq cnt 0 with
    | true => (.empty, xs)
    | false =>
      match xs with
      | [] => (.empty, [])
      | v :: rest => evalNat v fun v' => (.node lo v' .empty .empty, rest)
  | .dbl f, xs, lo, cnt =>
    match Nat.beq cnt 0 with
    | true => (.empty, xs)
    | false =>
      evalNat (cnt / 2) fun half =>
        match buildTreeF f xs lo half with
        | (_, []) => (.empty, [])
        | (l, v :: xs2) =>
          evalNat v fun v' =>
            evalNat (lo + half) fun mid =>
              evalNat (mid + 1) fun rlo =>
                evalNat (cnt - half - 1) fun rcnt =>
                  match buildTreeF f xs2 rlo rcnt with
                  | (r, xs3) => (.node mid v' l r, xs3)

def ofListFast (xs : List Nat) : FastTree Nat :=
  evalNat xs.length fun len => (buildTreeF f11 xs 0 len).1

def testBitNat (m b : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m b) 1) 1

def orBitAt : List Nat -> Nat -> Nat -> List Nat
  | [], 0, bit =>
    evalNat (Nat.shiftLeft 1 bit) fun w' => [w']
  | [], k + 1, bit =>
    withForcedList (orBitAt [] k bit) fun tl => 0 :: tl
  | w :: ws, 0, bit =>
    evalNat (Nat.lor w (Nat.shiftLeft 1 bit)) fun w' => w' :: ws
  | w :: ws, k + 1, bit =>
    withForcedList (orBitAt ws k bit) fun tl => w :: tl

def testBitChunks : List Nat -> Nat -> Nat -> Bool
  | [], _, _ => false
  | w :: _, 0, bit => Nat.beq (Nat.land (Nat.shiftRight w bit) 1) 1
  | _ :: ws, k + 1, bit => testBitChunks ws k bit

def testBit60 (cs : List Nat) (u : Nat) : Bool :=
  evalNat (u / 60) fun q =>
    evalNat (u % 60) fun r =>
      testBitChunks cs q r

def setBit60 (cs : List Nat) (u : Nat) : List Nat :=
  evalNat (u / 60) fun q =>
    evalNat (u % 60) fun r =>
      orBitAt cs q r

def wordBitsRev : Nat -> Nat -> Nat -> List Nat -> List Nat
  | 0, _, _, acc => acc
  | k + 1, base, w, acc =>
    match Nat.beq w 0 with
    | true => acc
    | false =>
      evalNat (base + 1) fun base' =>
        evalNat (Nat.shiftRight w 1) fun w' =>
          match Nat.beq (Nat.land w 1) 1 with
          | true => wordBitsRev k base' w' (base :: acc)
          | false => wordBitsRev k base' w' acc

def chunksBitsRev (M : Nat) : Nat -> List Nat -> List Nat -> List Nat
  | _, [], acc => acc
  | base, w :: ws, acc =>
    evalNat (base + 60) fun nextBase =>
      match Nat.beq w 0 with
      | true => chunksBitsRev M nextBase ws acc
      | false =>
        withForcedList (wordBitsRev 60 base w acc) fun acc' =>
          chunksBitsRev M nextBase ws acc'

def chunksToList60 {b : Type} (M : Nat) (cs : List Nat) (k : List Nat -> b) : b :=
  filterStrict (fun u => Bool.not (Nat.ble M u)) (revListAux (chunksBitsRev M 0 cs []) []) k

def popcountWord : Nat -> Nat -> Nat -> Nat
  | 0, _, acc => acc
  | k + 1, w, acc =>
    match Nat.beq w 0 with
    | true => acc
    | false =>
      evalNat (Nat.shiftRight w 1) fun w' =>
        match Nat.beq (Nat.land w 1) 1 with
        | true => evalNat (acc + 1) fun acc' => popcountWord k w' acc'
        | false => popcountWord k w' acc

def popcountChunks : List Nat -> Nat -> Nat
  | [], acc => acc
  | w :: ws, acc =>
    evalNat (popcountWord 60 w acc) fun acc' => popcountChunks ws acc'

def chunksDisjoint60 : List Nat -> List Nat -> Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs =>
    match Nat.beq (Nat.land a b) 0 with
    | true => chunksDisjoint60 as bs
    | false => false

def allWords60 : List Nat -> Bool
  | [] => true
  | w :: ws =>
    match Nat.beq (Nat.shiftRight w 60) 0 with
    | true => allWords60 ws
    | false => false

def applyBitMap : List Nat -> Nat -> Nat -> Nat
  | [], _, acc => acc
  | bImg :: rest, m, acc =>
    match Nat.beq (Nat.land m 1) 1 with
    | true =>
      evalNat (Nat.lor acc (Nat.shiftLeft 1 bImg)) fun acc' =>
        evalNat (Nat.shiftRight m 1) fun m' =>
          applyBitMap rest m' acc'
    | false =>
      evalNat (Nat.shiftRight m 1) fun m' =>
        applyBitMap rest m' acc

def checkBitMapInv (K : Nat) (bMap bInv : List Nat) (earBits : List Nat) : Bool :=
  Nat.beq bMap.length K && Nat.beq bInv.length K && Bool.not (Nat.ble 60 K) &&
    strictNatTree (ofListFast bMap) fun bmT =>
      strictNatTree (ofListFast bInv) fun biT =>
        let rngK := List.range K
        rngK.all (fun b =>
          let img := getDFast bmT b 64
          let inv := getDFast biT b 64
          Bool.not (Nat.ble K img) && Bool.not (Nat.ble K inv) &&
            Nat.beq (getDFast biT img 64) b && Nat.beq (getDFast bmT inv 64) b) &&
        earBits.all (fun e => Bool.not (Nat.ble K e) && memNat (getDFast bmT e 64) earBits && memNat (getDFast biT e 64) earBits)

def checkPermMasksLoop (M K : Nat) (mt : FastTree Nat) (bMap : List Nat) : List Nat -> List Nat -> Bool
  | [], [] => true
  | m :: ms, pu :: pus =>
    Bool.not (Nat.ble M pu) && Nat.beq (Nat.shiftRight m K) 0 &&
      evalNat (applyBitMap bMap m 0) fun mImg =>
        match Nat.beq (getDFast mt pu 0) mImg with
        | true => checkPermMasksLoop M K mt bMap ms pus
        | false => false
  | _, _ => false

def checkSingleGen (rngM : List Nat) (M K : Nat) (mt permTree : FastTree Nat) (masksNat : List Nat)
    (earBits bMap bInv : List Nat) (permList : List Nat) : Bool :=
  checkBitMapInv K bMap bInv earBits &&
    listEqNat (mergeSortFast permList) rngM &&
    checkTreeAt permTree 0 permList &&
    checkPermMasksLoop M K mt bMap masksNat permList

def checkDihedralGenerators60 (M : Nat) (mt rTree sTree : FastTree Nat) (masksNat : List Nat)
    (earBits rotB rotInv reflB reflInv : List Nat) (genWords : List (List Nat)) : Bool :=
  strictNatList (List.range M) fun rngM =>
    Nat.beq masksNat.length M &&
      evalNat rotB.length fun K =>
        match decodeTwoGenPerms60 genWords with
        | (plen, rotP, reflP) =>
          Nat.beq plen M &&
            checkSingleGen rngM M K mt rTree masksNat earBits rotB rotInv rotP &&
            checkSingleGen rngM M K mt sTree masksNat earBits reflB reflInv reflP

def iterTree : List Unit -> FastTree Nat -> Nat -> Nat
  | [], _, cur => cur
  | _ :: rest, t, cur =>
    evalNat (getDFast t cur 0) fun nxt => iterTree rest t nxt

def makeUnitsSmall : List Unit -> Nat -> List Unit
  | _, 0 => []
  | [], _ => []
  | _ :: fs, k => () :: makeUnitsSmall fs (k - 1)

def units20 : List Unit := [(), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), (), ()]

def checkOrbCodes (rTree sTree : FastTree Nat) (rep : Nat) : List Nat -> List Nat -> Bool
  | [], [] => true
  | u :: us, c :: cs =>
    let start := match Nat.beq (Nat.land c 1) 1 with | true => getDFast sTree u 0 | false => u
    let target := iterTree (makeUnitsSmall units20 (Nat.shiftRight c 1)) rTree start
    match Nat.beq target rep with
    | true => checkOrbCodes rTree sTree rep us cs
    | false => false
  | _, _ => false

def checkStageOrb (M : Nat) (rTree sTree : FastTree Nat) (rep : Nat) (members codes : List Nat) : Bool :=
  isStrictSorted members &&
    Bool.not (Nat.ble M rep) && memNat rep members &&
    members.all (fun u =>
      Bool.not (Nat.ble M u) &&
      memNat (getDFast rTree u 0) members &&
      memNat (getDFast sTree u 0) members) &&
    checkOrbCodes rTree sTree rep members codes

def checkDisjFast (mt : FastTree Nat) : List Nat -> Nat -> Bool
  | [], _ => true
  | u :: rest, acc =>
    evalNat (getDFast mt u 0) fun mu =>
      Nat.beq (Nat.land acc mu) 0 &&
        evalNat (Nat.lor acc mu) fun acc' => checkDisjFast mt rest acc'

def checkMultiDisj (M : Nat) (mt : FastTree Nat) : List (List Nat) -> Bool
  | [] => true
  | cls :: rest =>
    match isStrictSorted cls && cls.all (fun u => Bool.not (Nat.ble M u)) && checkDisjFast mt cls 0 with
    | false => false
    | true => checkMultiDisj M mt rest

def checkColors60 (M : Nat) (mt : FastTree Nat) (cb : Nat) (remCand : List Nat) (multis : List (List Nat)) : Bool :=
  checkMultiDisj M mt multis &&
    strictNatList (mergeAllFast f8 multis) fun cov =>
      isStrictSorted cov &&
      isSubsetSortedFast cov remCand &&
      Nat.ble (remCand.length + multis.length) (cb + cov.length)

def checkEarLeafLoop (e : Nat) (cliqueChunks : List Nat) : Nat -> List Nat -> Bool
  | _, [] => true
  | v, m :: ms =>
    match Bool.beq (testBit60 cliqueChunks v) (testBitNat m e) with
    | true => evalNat (v + 1) fun v' => checkEarLeafLoop e cliqueChunks v' ms
    | false => false

def checkBinNode60Fuel : Nat -> Nat -> FastTree Nat -> List Nat -> List Nat ->
    Nat -> FastTree (List Nat × Nat × List Nat) -> Nat -> FastNode -> List Nat -> Nat -> List Nat -> Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, M, mt, masksNat, earBits, target, specTree, maxSubId, node, cliqueChunks, cliqueLen, cand =>
    match node with
    | .leaf none => cand.isEmpty && Bool.not (Nat.ble target cliqueLen)
    | .leaf (some e) =>
      cand.isEmpty && Nat.beq cliqueLen target && memNat e earBits &&
        checkEarLeafLoop e cliqueChunks 0 masksNat
    | .subgoal sid =>
      Bool.not (Nat.ble maxSubId sid) &&
        match getDFast specTree sid emptySpec60 with
        | (spCliqueChunks, spCliqueLen, spCandChunks) =>
          Nat.beq spCliqueChunks.length 24 &&
            listEqNat cliqueChunks spCliqueChunks &&
            Nat.beq cliqueLen spCliqueLen &&
            cand.all (fun u => testBit60 spCandChunks u)
    | .colorPrune cb multis =>
      Bool.not (Nat.ble target (cliqueLen + cb)) &&
        checkColors60 M mt cb cand multis
    | .split v onIn onOut =>
      Bool.not (Nat.ble M v) && Bool.not (testBit60 cliqueChunks v) && memNat v cand &&
        filterStrict (fun u => Bool.not (Nat.beq u v)) cand fun remAfterV =>
          evalNat (getDFast mt v 0) fun mv =>
            withForcedList (setBit60 cliqueChunks v) fun nextCliqueChunks =>
              evalNat (cliqueLen + 1) fun nextLen =>
                filterStrict (fun u => Bool.not (Nat.beq (Nat.land mv (getDFast mt u 0)) 0)) remAfterV fun nxtCand =>
                  checkBinNode60Fuel fuel M mt masksNat earBits target specTree maxSubId onIn nextCliqueChunks nextLen nxtCand &&
                    checkBinNode60Fuel fuel M mt masksNat earBits target specTree maxSubId onOut cliqueChunks cliqueLen remAfterV

def checkSubgoal60 (M : Nat) (mt : FastTree Nat) (masksNat : List Nat) (earBits : List Nat) (target : Nat)
    (specTree : FastTree (List Nat × Nat × List Nat)) (mySid : Nat) (treeWords : List (List Nat)) : Bool :=
  match getDFast specTree mySid emptySpec60 with
  | (cliqueChunks, cliqueLen, candChunks) =>
    Nat.beq cliqueChunks.length 24 && Nat.beq candChunks.length 24 &&
      allWords60 cliqueChunks && allWords60 candChunks &&
      chunksToList60 M cliqueChunks fun clqList =>
        Nat.beq (popcountChunks cliqueChunks 0) cliqueLen &&
        Nat.beq clqList.length cliqueLen &&
        chunksDisjoint60 cliqueChunks candChunks &&
        chunksToList60 M candChunks fun candList =>
          match decodeSubNode60 treeWords with
          | none => false
          | some root =>
            checkBinNode60Fuel 45 M mt masksNat earBits target specTree mySid root cliqueChunks cliqueLen candList

def checkStageChunkLoop60 (M : Nat) (mt : FastTree Nat) (masksNat : List Nat) (earBits : List Nat)
    (target : Nat) (specTree : FastTree (List Nat × Nat × List Nat)) (maxSubId : Nat)
    (rTree sTree : FastTree Nat) (avail : List Nat) (availTarget : List Nat) : List FastStage -> Bool
  | [] => listEqNat avail availTarget
  | st :: rest =>
    checkStageOrb M rTree sTree st.rep st.orbitMembers st.codes &&
      evalNat (getDFast mt st.rep 0) fun repMask =>
        withForcedList (setBit60 zeros24 st.rep) fun initCliqueChunks =>
          filterStrict (fun u => Bool.not (Nat.beq u st.rep) && Bool.not (Nat.beq (Nat.land repMask (getDFast mt u 0)) 0)) avail fun initCand =>
            checkBinNode60Fuel 45 M mt masksNat earBits target specTree maxSubId st.rootTree initCliqueChunks 1 initCand &&
              filterStrict (fun u => Bool.not (memNat u st.orbitMembers)) avail fun nextAvail =>
                checkStageChunkLoop60 M mt masksNat earBits target specTree maxSubId rTree sTree nextAvail availTarget rest

def checkStageChunk60 (M : Nat) (mt : FastTree Nat) (masksNat : List Nat) (earBits : List Nat)
    (target : Nat) (specTree : FastTree (List Nat × Nat × List Nat)) (numSpecs : Nat)
    (rTree sTree : FastTree Nat) (availInChunks availOutChunks : List Nat) (stageWords : List (List Nat)) : Bool :=
  chunksToList60 M availInChunks fun availIn =>
    chunksToList60 M availOutChunks fun availOut =>
      withForcedList (decodeStages60 stageWords) fun stages =>
        checkStageChunkLoop60 M mt masksNat earBits target specTree numSpecs rTree sTree availIn availOut stages

def foldAndFast (mt : FastTree Nat) : List Nat -> Nat -> Nat
  | [], acc => acc
  | u :: us, acc =>
    evalNat (Nat.land acc (getDFast mt u 0)) fun acc' => foldAndFast mt us acc'

def foldAndNonempty (mt : FastTree Nat) : List Nat -> Nat
  | [] => 0
  | u :: us => foldAndFast mt us (getDFast mt u 0)

def checkHmBinNode60Fuel : Nat -> Nat -> FastTree Nat -> Nat ->
    FastTree (List Nat × Nat × Nat × List Nat) -> Nat -> HmFastNode ->
    List Nat -> Nat -> Nat -> List Nat -> Bool
  | 0, _, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, M, mt, hmBound, specTree, maxSubId, node, cliqueChunks, cliqueLen, interMask, cand =>
    match node with
    | .leaf => cand.isEmpty && (Nat.ble cliqueLen hmBound || Bool.not (Nat.beq interMask 0))
    | .chordPrune => Bool.not (Nat.beq (foldAndFast mt cand interMask) 0)
    | .subgoal sid =>
      Bool.not (Nat.ble maxSubId sid) &&
        match getDFast specTree sid emptyHmSpec60 with
        | (spCliqueChunks, spCliqueLen, spInterMask, spCandChunks) =>
          Nat.beq spCliqueChunks.length 24 &&
            listEqNat cliqueChunks spCliqueChunks &&
            Nat.beq cliqueLen spCliqueLen &&
            Nat.beq interMask spInterMask &&
            cand.all (fun u => testBit60 spCandChunks u)
    | .colorPrune cb multis =>
      Nat.ble (cliqueLen + cb) hmBound &&
        checkColors60 M mt cb cand multis
    | .split v onIn onOut =>
      Bool.not (Nat.ble M v) && Bool.not (testBit60 cliqueChunks v) && memNat v cand &&
        filterStrict (fun u => Bool.not (Nat.beq u v)) cand fun remAfterV =>
          evalNat (getDFast mt v 0) fun mv =>
            withForcedList (setBit60 cliqueChunks v) fun nextCliqueChunks =>
              evalNat (cliqueLen + 1) fun nextLen =>
                evalNat (Nat.land interMask mv) fun nxtInter =>
                  filterStrict (fun u => Bool.not (Nat.beq (Nat.land mv (getDFast mt u 0)) 0)) remAfterV fun nxtCand =>
                    checkHmBinNode60Fuel fuel M mt hmBound specTree maxSubId onIn nextCliqueChunks nextLen nxtInter nxtCand &&
                      checkHmBinNode60Fuel fuel M mt hmBound specTree maxSubId onOut cliqueChunks cliqueLen interMask remAfterV

def checkHmSubgoal60 (M : Nat) (mt : FastTree Nat) (hmBound : Nat)
    (specTree : FastTree (List Nat × Nat × Nat × List Nat)) (mySid : Nat) (treeWords : List (List Nat)) : Bool :=
  match getDFast specTree mySid emptyHmSpec60 with
  | (cliqueChunks, cliqueLen, interMask, candChunks) =>
    Nat.beq cliqueChunks.length 24 && Nat.beq candChunks.length 24 && Bool.not (Nat.beq cliqueLen 0) &&
      allWords60 cliqueChunks && allWords60 candChunks &&
      chunksToList60 M cliqueChunks fun clqList =>
        Nat.beq (popcountChunks cliqueChunks 0) cliqueLen &&
        Nat.beq clqList.length cliqueLen &&
        Nat.beq (foldAndNonempty mt clqList) interMask &&
        chunksDisjoint60 cliqueChunks candChunks &&
        chunksToList60 M candChunks fun candList =>
          match decodeHmSubNode60 treeWords with
          | none => false
          | some root =>
            checkHmBinNode60Fuel 45 M mt hmBound specTree mySid root cliqueChunks cliqueLen interMask candList

def checkHmStageChunkLoop60 (M : Nat) (mt : FastTree Nat) (hmBound : Nat)
    (specTree : FastTree (List Nat × Nat × Nat × List Nat)) (maxSubId : Nat)
    (rTree sTree : FastTree Nat) (avail : List Nat) (availTarget : List Nat) : List HmFastStage -> Bool
  | [] => listEqNat avail availTarget
  | st :: rest =>
    checkStageOrb M rTree sTree st.rep st.orbitMembers st.codes &&
      evalNat (getDFast mt st.rep 0) fun repMask =>
        withForcedList (setBit60 zeros24 st.rep) fun initCliqueChunks =>
          filterStrict (fun u => Bool.not (Nat.beq u st.rep) && Bool.not (Nat.beq (Nat.land repMask (getDFast mt u 0)) 0)) avail fun initCand =>
            checkHmBinNode60Fuel 45 M mt hmBound specTree maxSubId st.rootTree initCliqueChunks 1 repMask initCand &&
              filterStrict (fun u => Bool.not (memNat u st.orbitMembers)) avail fun nextAvail =>
                checkHmStageChunkLoop60 M mt hmBound specTree maxSubId rTree sTree nextAvail availTarget rest

def checkHmStageChunk60 (M : Nat) (mt : FastTree Nat) (hmBound : Nat)
    (specTree : FastTree (List Nat × Nat × Nat × List Nat)) (numSpecs : Nat)
    (rTree sTree : FastTree Nat) (availInChunks availOutChunks : List Nat) (stageWords : List (List Nat)) : Bool :=
  chunksToList60 M availInChunks fun availIn =>
    chunksToList60 M availOutChunks fun availOut =>
      withForcedList (decodeHmStages60 stageWords) fun stages =>
        checkHmStageChunkLoop60 M mt hmBound specTree numSpecs rTree sTree availIn availOut stages

def masks4B0 : List Nat := [0x1, 0x2]
def masks4Lit : List Nat := concatLists [masks4B0]
def mt4Root : FastTree (Nat) := (FastTree.node 1 0x2 (FastTree.node 0 0x1 FastTree.empty FastTree.empty) FastTree.empty)
def rotT4Root : FastTree (Nat) := (FastTree.node 1 0 (FastTree.node 0 1 FastTree.empty FastTree.empty) FastTree.empty)
def reflT4Root : FastTree (Nat) := (FastTree.node 1 0 (FastTree.node 0 1 FastTree.empty FastTree.empty) FastTree.empty)
def ekrEarBits4 : List Nat := [0, 1]
def ekrTarget4 : Nat := 1
def rotBitMap4 : List Nat := [1, 0]
def rotInvBitMap4 : List Nat := [1, 0]
def reflBitMap4 : List Nat := [1, 0]
def reflInvBitMap4 : List Nat := [1, 0]
def genPerms4W : List (List Nat) := [
  [0x1000001002]
]
def subSpecT4Root : FastTree (List Nat × Nat × List Nat) := FastTree.empty
def s4ChunkW_0 : List (List Nat) := [
  [0x2001004001002, 0x2001000]
]
def avail4Mask_0 : List Nat := [
    0x3, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def avail4Mask_1 : List Nat := [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def masks5B0 : List Nat := [0x3, 0x11, 0x6, 0xc, 0x18]
def masks5Lit : List Nat := concatLists [masks5B0]
def mt5Root : FastTree (Nat) := (FastTree.node 2 0x6 (FastTree.node 1 0x11 (FastTree.node 0 0x3 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 0x18 (FastTree.node 3 0xc FastTree.empty FastTree.empty) FastTree.empty))
def rotT5Root : FastTree (Nat) := (FastTree.node 2 4 (FastTree.node 1 2 (FastTree.node 0 3 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 0 (FastTree.node 3 1 FastTree.empty FastTree.empty) FastTree.empty))
def reflT5Root : FastTree (Nat) := (FastTree.node 2 3 (FastTree.node 1 1 (FastTree.node 0 4 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 0 (FastTree.node 3 2 FastTree.empty FastTree.empty) FastTree.empty))
def ekrEarBits5 : List Nat := [0, 1, 2, 3, 4]
def ekrTarget5 : Nat := 2
def rotBitMap5 : List Nat := [2, 3, 4, 0, 1]
def rotInvBitMap5 : List Nat := [3, 4, 0, 1, 2]
def reflBitMap5 : List Nat := [4, 3, 2, 1, 0]
def reflInvBitMap5 : List Nat := [4, 3, 2, 1, 0]
def genPerms5W : List (List Nat) := [
  [0x1004002003005, 0x2003001004000, 0x0]
]
def subSpecT5Root : FastTree (List Nat × Nat × List Nat) := FastTree.empty
def s5ChunkW_0 : List (List Nat) := [
  [0x3002000000006, 0x7004002003007, 0x5004004001, 0x8004003002001, 0x6002004]
]
def avail5Mask_0 : List Nat := [
    0x1f, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def avail5Mask_1 : List Nat := [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def masks6B0 : List Nat := [
    0x7, 0x103, 0x45, 0xc1, 0x181, 0xe,
    0x10a, 0x1c, 0x54, 0x38, 0x128, 0x70,
    0xe0, 0x1a0
  ]
def masks6Lit : List Nat := concatLists [masks6B0]
def mt6Root : FastTree (Nat) := (FastTree.node 7 0x1c (FastTree.node 3 0xc1 (FastTree.node 1 0x103 (FastTree.node 0 0x7 FastTree.empty FastTree.empty) (FastTree.node 2 0x45 FastTree.empty FastTree.empty)) (FastTree.node 5 0xe (FastTree.node 4 0x181 FastTree.empty FastTree.empty) (FastTree.node 6 0x10a FastTree.empty FastTree.empty))) (FastTree.node 11 0x70 (FastTree.node 9 0x38 (FastTree.node 8 0x54 FastTree.empty FastTree.empty) (FastTree.node 10 0x128 FastTree.empty FastTree.empty)) (FastTree.node 13 0x1a0 (FastTree.node 12 0xe0 FastTree.empty FastTree.empty) FastTree.empty)))
def rotT6Root : FastTree (Nat) := (FastTree.node 7 12 (FastTree.node 3 6 (FastTree.node 1 7 (FastTree.node 0 9 FastTree.empty FastTree.empty) (FastTree.node 2 10 FastTree.empty FastTree.empty)) (FastTree.node 5 11 (FastTree.node 4 5 FastTree.empty FastTree.empty) (FastTree.node 6 8 FastTree.empty FastTree.empty))) (FastTree.node 11 4 (FastTree.node 9 3 (FastTree.node 8 13 FastTree.empty FastTree.empty) (FastTree.node 10 2 FastTree.empty FastTree.empty)) (FastTree.node 13 0 (FastTree.node 12 1 FastTree.empty FastTree.empty) FastTree.empty)))
def reflT6Root : FastTree (Nat) := (FastTree.node 7 11 (FastTree.node 3 6 (FastTree.node 1 4 (FastTree.node 0 13 FastTree.empty FastTree.empty) (FastTree.node 2 10 FastTree.empty FastTree.empty)) (FastTree.node 5 12 (FastTree.node 4 1 FastTree.empty FastTree.empty) (FastTree.node 6 3 FastTree.empty FastTree.empty))) (FastTree.node 11 7 (FastTree.node 9 8 (FastTree.node 8 9 FastTree.empty FastTree.empty) (FastTree.node 10 2 FastTree.empty FastTree.empty)) (FastTree.node 13 0 (FastTree.node 12 5 FastTree.empty FastTree.empty) FastTree.empty)))
def ekrEarBits6 : List Nat := [0, 2, 3, 5, 6, 8]
def ekrTarget6 : Nat := 5
def rotBitMap6 : List Nat := [3, 4, 5, 6, 7, 0, 8, 1, 2]
def rotInvBitMap6 : List Nat := [5, 7, 8, 0, 1, 2, 3, 4, 6]
def reflBitMap6 : List Nat := [8, 7, 5, 6, 4, 2, 3, 1, 0]
def reflInvBitMap6 : List Nat := [8, 7, 5, 6, 4, 2, 3, 1, 0]
def genPerms6W : List (List Nat) := [
  [
    0x600a00700900e, 0xd00c00800b005, 0x1004002003, 0x100600a00400d, 0x800900b00300c,
    0x5007002
  ]
]
def ekrSpec6_0 : List Nat × Nat × List Nat := ([
    0x2000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x1e5a, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def subSpecT6Root : FastTree (List Nat × Nat × List Nat) := (FastTree.node 0 ekrSpec6_0 FastTree.empty FastTree.empty)
def subTree6W_0 : List (List Nat) := [
  [
    0x3002003003006, 0x200b00400200a, 0x100200600c006, 0x100600c006002, 0x2000000006000,
    0xc00700a007005, 0x600900700b007, 0xa003002001002, 0x6000001006, 0xa007008002000,
    0x7006007004007, 0x1
  ]
]
def s6ChunkW_0 : List (List Nat) := [
  [
    0x2002002003006, 0x400b00400200a, 0x500400100600c, 0x500400c00b007, 0x5000003002001,
    0x600d004000, 0xd009008006003, 0x800200400600a, 0x0
  ]
]
def avail6Mask_0 : List Nat := [
    0x3fff, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def avail6Mask_1 : List Nat := [
    0x404, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s6ChunkW_1 : List (List Nat) := [
  [0x200200a004001, 0x200a]
]
def avail6Mask_2 : List Nat := [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def masks7B0 : List Nat := [
    0xf, 0x2007, 0x80b, 0x1803, 0x3003, 0x10d,
    0x2105, 0x309, 0xa09, 0x701, 0x2501, 0xe01,
    0x1c01, 0x3401, 0x1e, 0x2016, 0x81a, 0x1812,
    0x3012, 0x3c, 0x12c, 0x2034, 0x2124, 0x78,
    0x858, 0x168, 0x348, 0xa48, 0xf0, 0x20b0,
    0x8d0, 0x1890, 0x3090, 0x1e0, 0x21a0, 0x3c0,
    0xac0, 0x780, 0x2580, 0xe80, 0x1c80, 0x3480
  ]
def masks7Lit : List Nat := concatLists [masks7B0]
def mt7_0 : FastTree (Nat) := (FastTree.node 10 0x2501 (FastTree.node 5 0x10d (FastTree.node 2 0x80b (FastTree.node 1 0x2007 (FastTree.node 0 0xf FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 0x3003 (FastTree.node 3 0x1803 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 8 0xa09 (FastTree.node 7 0x309 (FastTree.node 6 0x2105 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 9 0x701 FastTree.empty FastTree.empty))) (FastTree.node 16 0x81a (FastTree.node 13 0x3401 (FastTree.node 12 0x1c01 (FastTree.node 11 0xe01 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 15 0x2016 (FastTree.node 14 0x1e FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 19 0x3c (FastTree.node 18 0x3012 (FastTree.node 17 0x1812 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 20 0x12c FastTree.empty FastTree.empty))))
def mt7_1 : FastTree (Nat) := (FastTree.node 32 0x3090 (FastTree.node 27 0xa48 (FastTree.node 24 0x858 (FastTree.node 23 0x78 (FastTree.node 22 0x2124 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 26 0x348 (FastTree.node 25 0x168 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 30 0x8d0 (FastTree.node 29 0x20b0 (FastTree.node 28 0xf0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 31 0x1890 FastTree.empty FastTree.empty))) (FastTree.node 37 0x780 (FastTree.node 35 0x3c0 (FastTree.node 34 0x21a0 (FastTree.node 33 0x1e0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 36 0xac0 FastTree.empty FastTree.empty)) (FastTree.node 40 0x1c80 (FastTree.node 39 0xe80 (FastTree.node 38 0x2580 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 41 0x3480 FastTree.empty FastTree.empty))))
def mt7Root : FastTree (Nat) := (FastTree.node 21 0x2034 mt7_0 mt7_1)
def rotT7_0 : FastTree (Nat) := (FastTree.node 10 16 (FastTree.node 5 30 (FastTree.node 2 29 (FastTree.node 1 23 (FastTree.node 0 28 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 19 (FastTree.node 3 21 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 8 32 (FastTree.node 7 31 (FastTree.node 6 24 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 9 17 FastTree.empty FastTree.empty))) (FastTree.node 16 34 (FastTree.node 13 14 (FastTree.node 12 15 (FastTree.node 11 18 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 15 25 (FastTree.node 14 33 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 19 35 (FastTree.node 18 20 (FastTree.node 17 22 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 20 36 FastTree.empty FastTree.empty))))
def rotT7_1 : FastTree (Nat) := (FastTree.node 32 5 (FastTree.node 27 41 (FastTree.node 24 38 (FastTree.node 23 37 (FastTree.node 22 27 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 26 40 (FastTree.node 25 39 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 30 10 (FastTree.node 29 7 (FastTree.node 28 9 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 31 6 FastTree.empty FastTree.empty))) (FastTree.node 37 3 (FastTree.node 35 12 (FastTree.node 34 8 (FastTree.node 33 11 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 36 13 FastTree.empty FastTree.empty)) (FastTree.node 40 1 (FastTree.node 39 4 (FastTree.node 38 2 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 41 0 FastTree.empty FastTree.empty))))
def rotT7Root : FastTree (Nat) := (FastTree.node 21 26 rotT7_0 rotT7_1)
def reflT7_0 : FastTree (Nat) := (FastTree.node 10 6 (FastTree.node 5 38 (FastTree.node 2 32 (FastTree.node 1 13 (FastTree.node 0 41 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 4 (FastTree.node 3 18 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 8 29 (FastTree.node 7 34 (FastTree.node 6 10 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 9 22 FastTree.empty FastTree.empty))) (FastTree.node 16 31 (FastTree.node 13 1 (FastTree.node 12 15 (FastTree.node 11 21 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 15 12 (FastTree.node 14 40 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 19 39 (FastTree.node 18 3 (FastTree.node 17 17 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 20 37 FastTree.empty FastTree.empty))))
def reflT7_1 : FastTree (Nat) := (FastTree.node 32 2 (FastTree.node 27 28 (FastTree.node 24 30 (FastTree.node 23 36 (FastTree.node 22 9 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 26 33 (FastTree.node 25 35 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 30 24 (FastTree.node 29 8 (FastTree.node 28 27 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 31 16 FastTree.empty FastTree.empty))) (FastTree.node 37 20 (FastTree.node 35 25 (FastTree.node 34 7 (FastTree.node 33 26 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 36 23 FastTree.empty FastTree.empty)) (FastTree.node 40 14 (FastTree.node 39 19 (FastTree.node 38 5 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 41 0 FastTree.empty FastTree.empty))))
def reflT7Root : FastTree (Nat) := (FastTree.node 21 11 reflT7_0 reflT7_1)
def ekrEarBits7 : List Nat := [0, 3, 4, 7, 8, 11, 13]
def ekrTarget7 : Nat := 14
def rotBitMap7 : List Nat := [4, 5, 6, 7, 8, 9, 10, 0, 11, 12, 1, 13, 2, 3]
def rotInvBitMap7 : List Nat := [7, 10, 12, 13, 0, 1, 2, 3, 4, 5, 6, 8, 9, 11]
def reflBitMap7 : List Nat := [13, 12, 10, 7, 11, 9, 6, 3, 8, 5, 2, 4, 1, 0]
def reflInvBitMap7 : List Nat := [13, 12, 10, 7, 11, 9, 6, 3, 8, 5, 2, 4, 1, 0]
def genPerms7W : List (List Nat) := [
  [
    0x1501d01701c02a, 0x2001f01801e013, 0xe00f012010011, 0x14016022019021, 0x2501b01a024023,
    0x9029028027026, 0xb00500600a007, 0x200300d00c008, 0xd029000001004, 0xa026004012020,
    0x1500601601d022, 0x1f00c02800100f, 0xb025027003011, 0x2102301e024009, 0x1001800801b01c,
    0x1701900701a002, 0xe013005014
  ]
]
def ekrSpec7_0 : List Nat × Nat × List Nat := ([
    0x20000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x1fff066be58, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec7_1 : List Nat × Nat × List Nat := ([
    0x20000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x1fff066be5a, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def subSpecT7Root : FastTree (List Nat × Nat × List Nat) := (FastTree.node 1 ekrSpec7_1 (FastTree.node 0 ekrSpec7_0 FastTree.empty FastTree.empty) FastTree.empty)
def subTree7W_0 : List (List Nat) := [
  [
    0x300300c00c006, 0x25004002023015, 0x900201e006002, 0x201f00a00201d, 0x2200c00202000b,
    0xf00202400d002, 0x2026011002021, 0x28016002027012, 0xf00200500b006, 0x2026011002025,
    0x28015002027012, 0xa00601f016002, 0x2028015002002, 0x100900601f016, 0x800601f016002,
    0x6000007006000, 0x5006000006, 0x3006000004006, 0x6000002006000, 0x6000001,
    0x7026007007002, 0x2200701f007020, 0x701e00701d007, 0x25007027007028, 0x7023007024007,
    0x1c007021
  ]
]
def subTree7W_1 : List (List Nat) := [
  [
    0x500b006000005, 0x9002016003002, 0x202000b00201d, 0x2601100202200c, 0x300200200a006,
    0x6026011002022, 0x26011002001009, 0x7006000008006, 0x6000006006000, 0x4006000005,
    0x2006000003006, 0x6000001006000, 0x700d002000000, 0x22007020007026, 0x700a00701d007,
    0x1200700d007006, 0x7016007004007, 0x100700f007015, 0x0
  ]
]
def s7ChunkW_0 : List (List Nat) := [
  [
    0x200200a00c006, 0x202500400201d, 0x1f00a002020008, 0xc00202100b002, 0x201e00d002023,
    0x27012002022010, 0x28004026018002, 0xd00b00300100e, 0x1701501401200e, 0x2802502402101a,
    0x100d00500600c, 0x200a004009007, 0x500000800b003, 0x7029004001, 0x1c01b016011009,
    0x400600800c029, 0xa002
  ]
]
def avail7Mask_0 : List Nat := [
    0x3ffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def avail7Mask_1 : List Nat := [
    0xcde30995f4, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s7ChunkW_1 : List (List Nat) := [
  [
    0x500200400c006, 0x201e00600201d, 0x1f00a002020007, 0x500200e026004, 0x1000a008007006,
    0x2001f01e01d018, 0x400100c026022, 0x200700500b008, 0x900d00600300a, 0x200600c006000,
    0x1d007002023002, 0xa002020008002, 0x202201000201f, 0x7027004026018, 0x1901300f00c004,
    0x400600c027023, 0x800200a
  ]
]
def avail7Mask_2 : List Nat := [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def masks8B0 : List Nat := [
    0x1f, 0x8000f, 0x20017, 0x60007, 0xc0007, 0x401b,
    0x8400b, 0xc013, 0x28013, 0x1c003, 0x94003, 0x38003,
    0x70003, 0xd0003, 0x41d, 0x8040d, 0x20415, 0x60405,
    0xc0405, 0xc19, 0x4819, 0x80c09, 0x84809, 0x1c11,
    0x21411, 0x5811, 0xd011, 0x29011, 0x3c01, 0x82c01,
    0x23401, 0x62401, 0xc2401, 0x7801, 0x86801, 0xf001,
    0x2b001, 0x1e001, 0x96001, 0x3a001, 0x72001, 0xd2001,
    0x3e, 0x8002e, 0x20036, 0x60026, 0xc0026, 0x403a,
    0x8402a, 0xc032
  ]
def masks8B1 : List Nat := [
    0x28032, 0x1c022, 0x94022, 0x38022, 0x70022, 0xd0022,
    0x7c, 0x45c, 0x8006c, 0x8044c, 0x20074, 0x20454,
    0x60064, 0xc0064, 0x60444, 0xc0444, 0xf8, 0x40b8,
    0x4d8, 0xc98, 0x4898, 0x800e8, 0x840a8, 0x804c8,
    0x80c88, 0x84888, 0x1f0, 0x20170, 0x41b0, 0xc130,
    0x28130, 0x5d0, 0x20550, 0xd90, 0x4990, 0x1d10,
    0x21510, 0x5910, 0xd110, 0x29110, 0x3e0, 0x802e0,
    0x20360, 0x60260, 0xc0260, 0x43a0, 0x842a0, 0xc320,
    0x28320, 0x1c220
  ]
def masks8B2 : List Nat := [
    0x94220, 0x38220, 0x70220, 0xd0220, 0x7c0, 0x806c0,
    0x20740, 0x60640, 0xc0640, 0xf80, 0x4b80, 0x80e80,
    0x84a80, 0x1f00, 0x21700, 0x5b00, 0xd300, 0x29300,
    0x3e00, 0x82e00, 0x23600, 0x62600, 0xc2600, 0x7a00,
    0x86a00, 0xf200, 0x2b200, 0x1e200, 0x96200, 0x3a200,
    0x72200, 0xd2200
  ]
def masks8Lit : List Nat := concatLists [masks8B0, masks8B1, masks8B2]
def mt8_0 : FastTree (Nat) := (FastTree.node 8 0x28013 (FastTree.node 4 0xc0007 (FastTree.node 2 0x20017 (FastTree.node 1 0x8000f (FastTree.node 0 0x1f FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 3 0x60007 FastTree.empty FastTree.empty)) (FastTree.node 6 0x8400b (FastTree.node 5 0x401b FastTree.empty FastTree.empty) (FastTree.node 7 0xc013 FastTree.empty FastTree.empty))) (FastTree.node 12 0x70003 (FastTree.node 10 0x94003 (FastTree.node 9 0x1c003 FastTree.empty FastTree.empty) (FastTree.node 11 0x38003 FastTree.empty FastTree.empty)) (FastTree.node 14 0x41d (FastTree.node 13 0xd0003 FastTree.empty FastTree.empty) (FastTree.node 15 0x8040d FastTree.empty FastTree.empty))))
def mt8_1 : FastTree (Nat) := (FastTree.node 25 0x5811 (FastTree.node 21 0x80c09 (FastTree.node 19 0xc19 (FastTree.node 18 0xc0405 (FastTree.node 17 0x60405 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 20 0x4819 FastTree.empty FastTree.empty)) (FastTree.node 23 0x1c11 (FastTree.node 22 0x84809 FastTree.empty FastTree.empty) (FastTree.node 24 0x21411 FastTree.empty FastTree.empty))) (FastTree.node 29 0x82c01 (FastTree.node 27 0x29011 (FastTree.node 26 0xd011 FastTree.empty FastTree.empty) (FastTree.node 28 0x3c01 FastTree.empty FastTree.empty)) (FastTree.node 31 0x62401 (FastTree.node 30 0x23401 FastTree.empty FastTree.empty) (FastTree.node 32 0xc2401 FastTree.empty FastTree.empty))))
def mt8_2 : FastTree (Nat) := (FastTree.node 42 0x3e (FastTree.node 38 0x96001 (FastTree.node 36 0x2b001 (FastTree.node 35 0xf001 (FastTree.node 34 0x86801 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 37 0x1e001 FastTree.empty FastTree.empty)) (FastTree.node 40 0x72001 (FastTree.node 39 0x3a001 FastTree.empty FastTree.empty) (FastTree.node 41 0xd2001 FastTree.empty FastTree.empty))) (FastTree.node 46 0xc0026 (FastTree.node 44 0x20036 (FastTree.node 43 0x8002e FastTree.empty FastTree.empty) (FastTree.node 45 0x60026 FastTree.empty FastTree.empty)) (FastTree.node 48 0x8402a (FastTree.node 47 0x403a FastTree.empty FastTree.empty) (FastTree.node 49 0xc032 FastTree.empty FastTree.empty))))
def mt8_3 : FastTree (Nat) := (FastTree.node 58 0x8006c (FastTree.node 54 0x70022 (FastTree.node 52 0x94022 (FastTree.node 51 0x1c022 FastTree.empty FastTree.empty) (FastTree.node 53 0x38022 FastTree.empty FastTree.empty)) (FastTree.node 56 0x7c (FastTree.node 55 0xd0022 FastTree.empty FastTree.empty) (FastTree.node 57 0x45c FastTree.empty FastTree.empty))) (FastTree.node 62 0x60064 (FastTree.node 60 0x20074 (FastTree.node 59 0x8044c FastTree.empty FastTree.empty) (FastTree.node 61 0x20454 FastTree.empty FastTree.empty)) (FastTree.node 64 0x60444 (FastTree.node 63 0xc0064 FastTree.empty FastTree.empty) (FastTree.node 65 0xc0444 FastTree.empty FastTree.empty))))
def mt8_4 : FastTree (Nat) := (FastTree.node 75 0x84888 (FastTree.node 71 0x800e8 (FastTree.node 69 0xc98 (FastTree.node 68 0x4d8 (FastTree.node 67 0x40b8 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 70 0x4898 FastTree.empty FastTree.empty)) (FastTree.node 73 0x804c8 (FastTree.node 72 0x840a8 FastTree.empty FastTree.empty) (FastTree.node 74 0x80c88 FastTree.empty FastTree.empty))) (FastTree.node 79 0xc130 (FastTree.node 77 0x20170 (FastTree.node 76 0x1f0 FastTree.empty FastTree.empty) (FastTree.node 78 0x41b0 FastTree.empty FastTree.empty)) (FastTree.node 81 0x5d0 (FastTree.node 80 0x28130 FastTree.empty FastTree.empty) (FastTree.node 82 0x20550 FastTree.empty FastTree.empty))))
def mt8_5 : FastTree (Nat) := (FastTree.node 91 0x802e0 (FastTree.node 87 0x5910 (FastTree.node 85 0x1d10 (FastTree.node 84 0x4990 FastTree.empty FastTree.empty) (FastTree.node 86 0x21510 FastTree.empty FastTree.empty)) (FastTree.node 89 0x29110 (FastTree.node 88 0xd110 FastTree.empty FastTree.empty) (FastTree.node 90 0x3e0 FastTree.empty FastTree.empty))) (FastTree.node 95 0x43a0 (FastTree.node 93 0x60260 (FastTree.node 92 0x20360 FastTree.empty FastTree.empty) (FastTree.node 94 0xc0260 FastTree.empty FastTree.empty)) (FastTree.node 97 0xc320 (FastTree.node 96 0x842a0 FastTree.empty FastTree.empty) (FastTree.node 98 0x28320 FastTree.empty FastTree.empty))))
def mt8_6 : FastTree (Nat) := (FastTree.node 108 0xc0640 (FastTree.node 104 0x7c0 (FastTree.node 102 0x70220 (FastTree.node 101 0x38220 (FastTree.node 100 0x94220 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 103 0xd0220 FastTree.empty FastTree.empty)) (FastTree.node 106 0x20740 (FastTree.node 105 0x806c0 FastTree.empty FastTree.empty) (FastTree.node 107 0x60640 FastTree.empty FastTree.empty))) (FastTree.node 112 0x84a80 (FastTree.node 110 0x4b80 (FastTree.node 109 0xf80 FastTree.empty FastTree.empty) (FastTree.node 111 0x80e80 FastTree.empty FastTree.empty)) (FastTree.node 114 0x21700 (FastTree.node 113 0x1f00 FastTree.empty FastTree.empty) (FastTree.node 115 0x5b00 FastTree.empty FastTree.empty))))
def mt8_7 : FastTree (Nat) := (FastTree.node 124 0x86a00 (FastTree.node 120 0x23600 (FastTree.node 118 0x3e00 (FastTree.node 117 0x29300 FastTree.empty FastTree.empty) (FastTree.node 119 0x82e00 FastTree.empty FastTree.empty)) (FastTree.node 122 0xc2600 (FastTree.node 121 0x62600 FastTree.empty FastTree.empty) (FastTree.node 123 0x7a00 FastTree.empty FastTree.empty))) (FastTree.node 128 0x96200 (FastTree.node 126 0x2b200 (FastTree.node 125 0xf200 FastTree.empty FastTree.empty) (FastTree.node 127 0x1e200 FastTree.empty FastTree.empty)) (FastTree.node 130 0x72200 (FastTree.node 129 0x3a200 FastTree.empty FastTree.empty) (FastTree.node 131 0xd2200 FastTree.empty FastTree.empty))))
def mt8Root : FastTree (Nat) := (FastTree.node 66 0xf8 (FastTree.node 33 0x7801 (FastTree.node 16 0x20415 mt8_0 mt8_1) (FastTree.node 50 0x28032 mt8_2 mt8_3)) (FastTree.node 99 0x1c220 (FastTree.node 83 0xd90 mt8_4 mt8_5) (FastTree.node 116 0xd300 mt8_6 mt8_7)))
def rotT8_0 : FastTree (Nat) := (FastTree.node 8 94 (FastTree.node 4 66 (FastTree.node 2 91 (FastTree.node 1 76 (FastTree.node 0 90 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 3 71 FastTree.empty FastTree.empty)) (FastTree.node 6 77 (FastTree.node 5 92 FastTree.empty FastTree.empty) (FastTree.node 7 93 FastTree.empty FastTree.empty))) (FastTree.node 12 58 (FastTree.node 10 60 (FastTree.node 9 62 FastTree.empty FastTree.empty) (FastTree.node 11 63 FastTree.empty FastTree.empty)) (FastTree.node 14 95 (FastTree.node 13 56 FastTree.empty FastTree.empty) (FastTree.node 15 78 FastTree.empty FastTree.empty))))
def rotT8_1 : FastTree (Nat) := (FastTree.node 25 101 (FastTree.node 21 79 (FastTree.node 19 97 (FastTree.node 18 67 (FastTree.node 17 72 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 20 98 FastTree.empty FastTree.empty)) (FastTree.node 23 99 (FastTree.node 22 80 FastTree.empty FastTree.empty) (FastTree.node 24 100 FastTree.empty FastTree.empty))) (FastTree.node 29 49 (FastTree.node 27 103 (FastTree.node 26 102 FastTree.empty FastTree.empty) (FastTree.node 28 51 FastTree.empty FastTree.empty)) (FastTree.node 31 48 (FastTree.node 30 52 FastTree.empty FastTree.empty) (FastTree.node 32 47 FastTree.empty FastTree.empty))))
def rotT8_2 : FastTree (Nat) := (FastTree.node 42 104 (FastTree.node 38 44 (FastTree.node 36 55 (FastTree.node 35 54 (FastTree.node 34 50 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 37 45 FastTree.empty FastTree.empty)) (FastTree.node 40 43 (FastTree.node 39 46 FastTree.empty FastTree.empty) (FastTree.node 41 42 FastTree.empty FastTree.empty))) (FastTree.node 46 68 (FastTree.node 44 105 (FastTree.node 43 81 FastTree.empty FastTree.empty) (FastTree.node 45 73 FastTree.empty FastTree.empty)) (FastTree.node 48 82 (FastTree.node 47 106 FastTree.empty FastTree.empty) (FastTree.node 49 107 FastTree.empty FastTree.empty))))
def rotT8_3 : FastTree (Nat) := (FastTree.node 58 83 (FastTree.node 54 59 (FastTree.node 52 61 (FastTree.node 51 64 FastTree.empty FastTree.empty) (FastTree.node 53 65 FastTree.empty FastTree.empty)) (FastTree.node 56 109 (FastTree.node 55 57 FastTree.empty FastTree.empty) (FastTree.node 57 110 FastTree.empty FastTree.empty))) (FastTree.node 62 74 (FastTree.node 60 111 (FastTree.node 59 84 FastTree.empty FastTree.empty) (FastTree.node 61 112 FastTree.empty FastTree.empty)) (FastTree.node 64 75 (FastTree.node 63 69 FastTree.empty FastTree.empty) (FastTree.node 65 70 FastTree.empty FastTree.empty))))
def rotT8_4 : FastTree (Nat) := (FastTree.node 75 89 (FastTree.node 71 85 (FastTree.node 69 116 (FastTree.node 68 115 (FastTree.node 67 114 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 70 117 FastTree.empty FastTree.empty)) (FastTree.node 73 87 (FastTree.node 72 86 FastTree.empty FastTree.empty) (FastTree.node 74 88 FastTree.empty FastTree.empty))) (FastTree.node 79 121 (FastTree.node 77 119 (FastTree.node 76 118 FastTree.empty FastTree.empty) (FastTree.node 78 120 FastTree.empty FastTree.empty)) (FastTree.node 81 123 (FastTree.node 80 122 FastTree.empty FastTree.empty) (FastTree.node 82 124 FastTree.empty FastTree.empty))))
def rotT8_5 : FastTree (Nat) := (FastTree.node 91 23 (FastTree.node 87 129 (FastTree.node 85 127 (FastTree.node 84 126 FastTree.empty FastTree.empty) (FastTree.node 86 128 FastTree.empty FastTree.empty)) (FastTree.node 89 131 (FastTree.node 88 130 FastTree.empty FastTree.empty) (FastTree.node 90 28 FastTree.empty FastTree.empty))) (FastTree.node 95 30 (FastTree.node 93 21 (FastTree.node 92 29 FastTree.empty FastTree.empty) (FastTree.node 94 19 FastTree.empty FastTree.empty)) (FastTree.node 97 31 (FastTree.node 96 24 FastTree.empty FastTree.empty) (FastTree.node 98 32 FastTree.empty FastTree.empty))))
def rotT8_6 : FastTree (Nat) := (FastTree.node 108 20 (FastTree.node 104 33 (FastTree.node 102 15 (FastTree.node 101 18 (FastTree.node 100 16 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 103 14 FastTree.empty FastTree.empty)) (FastTree.node 106 34 (FastTree.node 105 25 FastTree.empty FastTree.empty) (FastTree.node 107 22 FastTree.empty FastTree.empty))) (FastTree.node 112 27 (FastTree.node 110 36 (FastTree.node 109 35 FastTree.empty FastTree.empty) (FastTree.node 111 26 FastTree.empty FastTree.empty)) (FastTree.node 114 38 (FastTree.node 113 37 FastTree.empty FastTree.empty) (FastTree.node 115 39 FastTree.empty FastTree.empty))))
def rotT8_7 : FastTree (Nat) := (FastTree.node 124 8 (FastTree.node 120 10 (FastTree.node 118 9 (FastTree.node 117 41 FastTree.empty FastTree.empty) (FastTree.node 119 7 FastTree.empty FastTree.empty)) (FastTree.node 122 5 (FastTree.node 121 6 FastTree.empty FastTree.empty) (FastTree.node 123 11 FastTree.empty FastTree.empty))) (FastTree.node 128 2 (FastTree.node 126 13 (FastTree.node 125 12 FastTree.empty FastTree.empty) (FastTree.node 127 3 FastTree.empty FastTree.empty)) (FastTree.node 130 1 (FastTree.node 129 4 FastTree.empty FastTree.empty) (FastTree.node 131 0 FastTree.empty FastTree.empty))))
def rotT8Root : FastTree (Nat) := (FastTree.node 66 113 (FastTree.node 33 53 (FastTree.node 16 96 rotT8_0 rotT8_1) (FastTree.node 50 108 rotT8_2 rotT8_3)) (FastTree.node 99 17 (FastTree.node 83 125 rotT8_4 rotT8_5) (FastTree.node 116 40 rotT8_6 rotT8_7)))
def reflT8_0 : FastTree (Nat) := (FastTree.node 8 94 (FastTree.node 4 13 (FastTree.node 2 103 (FastTree.node 1 41 (FastTree.node 0 131 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 3 55 FastTree.empty FastTree.empty)) (FastTree.node 6 32 (FastTree.node 5 122 FastTree.empty FastTree.empty) (FastTree.node 7 108 FastTree.empty FastTree.empty))) (FastTree.node 12 46 (FastTree.node 10 18 (FastTree.node 9 65 FastTree.empty FastTree.empty) (FastTree.node 11 63 FastTree.empty FastTree.empty)) (FastTree.node 14 128 (FastTree.node 13 4 FastTree.empty FastTree.empty) (FastTree.node 15 38 FastTree.empty FastTree.empty))))
def reflT8_1 : FastTree (Nat) := (FastTree.node 25 111 (FastTree.node 21 34 (FastTree.node 19 124 (FastTree.node 18 10 (FastTree.node 17 52 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 20 119 FastTree.empty FastTree.empty)) (FastTree.node 23 112 (FastTree.node 22 29 FastTree.empty FastTree.empty) (FastTree.node 24 96 FastTree.empty FastTree.empty))) (FastTree.node 29 22 (FastTree.node 27 91 (FastTree.node 26 105 FastTree.empty FastTree.empty) (FastTree.node 28 75 FastTree.empty FastTree.empty)) (FastTree.node 31 48 (FastTree.node 30 72 FastTree.empty FastTree.empty) (FastTree.node 32 6 FastTree.empty FastTree.empty))))
def reflT8_2 : FastTree (Nat) := (FastTree.node 42 130 (FastTree.node 38 15 (FastTree.node 36 71 (FastTree.node 35 73 (FastTree.node 34 21 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 37 59 FastTree.empty FastTree.empty)) (FastTree.node 40 43 (FastTree.node 39 58 FastTree.empty FastTree.empty) (FastTree.node 41 1 FastTree.empty FastTree.empty))) (FastTree.node 46 12 (FastTree.node 44 102 (FastTree.node 43 40 FastTree.empty FastTree.empty) (FastTree.node 45 54 FastTree.empty FastTree.empty)) (FastTree.node 48 31 (FastTree.node 47 121 FastTree.empty FastTree.empty) (FastTree.node 49 107 FastTree.empty FastTree.empty))))
def reflT8_3 : FastTree (Nat) := (FastTree.node 58 39 (FastTree.node 54 45 (FastTree.node 52 17 (FastTree.node 51 64 FastTree.empty FastTree.empty) (FastTree.node 53 62 FastTree.empty FastTree.empty)) (FastTree.node 56 129 (FastTree.node 55 3 FastTree.empty FastTree.empty) (FastTree.node 57 127 FastTree.empty FastTree.empty))) (FastTree.node 62 53 (FastTree.node 60 101 (FastTree.node 59 37 FastTree.empty FastTree.empty) (FastTree.node 61 99 FastTree.empty FastTree.empty)) (FastTree.node 64 51 (FastTree.node 63 11 FastTree.empty FastTree.empty) (FastTree.node 65 9 FastTree.empty FastTree.empty))))
def reflT8_4 : FastTree (Nat) := (FastTree.node 75 28 (FastTree.node 71 36 (FastTree.node 69 123 (FastTree.node 68 125 (FastTree.node 67 120 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 70 118 FastTree.empty FastTree.empty)) (FastTree.node 73 35 (FastTree.node 72 30 FastTree.empty FastTree.empty) (FastTree.node 74 33 FastTree.empty FastTree.empty))) (FastTree.node 79 106 (FastTree.node 77 98 (FastTree.node 76 117 FastTree.empty FastTree.empty) (FastTree.node 78 114 FastTree.empty FastTree.empty)) (FastTree.node 81 116 (FastTree.node 80 92 FastTree.empty FastTree.empty) (FastTree.node 82 97 FastTree.empty FastTree.empty))))
def reflT8_5 : FastTree (Nat) := (FastTree.node 91 27 (FastTree.node 87 109 (FastTree.node 85 110 (FastTree.node 84 113 FastTree.empty FastTree.empty) (FastTree.node 86 95 FastTree.empty FastTree.empty)) (FastTree.node 89 90 (FastTree.node 88 104 FastTree.empty FastTree.empty) (FastTree.node 90 89 FastTree.empty FastTree.empty))) (FastTree.node 95 86 (FastTree.node 93 50 (FastTree.node 92 80 FastTree.empty FastTree.empty) (FastTree.node 94 8 FastTree.empty FastTree.empty)) (FastTree.node 97 82 (FastTree.node 96 24 FastTree.empty FastTree.empty) (FastTree.node 98 77 FastTree.empty FastTree.empty))))
def reflT8_6 : FastTree (Nat) := (FastTree.node 108 7 (FastTree.node 104 88 (FastTree.node 102 44 (FastTree.node 101 60 (FastTree.node 100 16 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 103 2 FastTree.empty FastTree.empty)) (FastTree.node 106 79 (FastTree.node 105 26 FastTree.empty FastTree.empty) (FastTree.node 107 49 FastTree.empty FastTree.empty))) (FastTree.node 112 23 (FastTree.node 110 85 (FastTree.node 109 87 FastTree.empty FastTree.empty) (FastTree.node 111 25 FastTree.empty FastTree.empty)) (FastTree.node 114 78 (FastTree.node 113 84 FastTree.empty FastTree.empty) (FastTree.node 115 83 FastTree.empty FastTree.empty))))
def reflT8_7 : FastTree (Nat) := (FastTree.node 124 19 (FastTree.node 120 67 (FastTree.node 118 70 (FastTree.node 117 76 FastTree.empty FastTree.empty) (FastTree.node 119 20 FastTree.empty FastTree.empty)) (FastTree.node 122 5 (FastTree.node 121 47 FastTree.empty FastTree.empty) (FastTree.node 123 69 FastTree.empty FastTree.empty))) (FastTree.node 128 14 (FastTree.node 126 66 (FastTree.node 125 68 FastTree.empty FastTree.empty) (FastTree.node 127 57 FastTree.empty FastTree.empty)) (FastTree.node 130 42 (FastTree.node 129 56 FastTree.empty FastTree.empty) (FastTree.node 131 0 FastTree.empty FastTree.empty))))
def reflT8Root : FastTree (Nat) := (FastTree.node 66 126 (FastTree.node 33 74 (FastTree.node 16 100 reflT8_0 reflT8_1) (FastTree.node 50 93 reflT8_2 reflT8_3)) (FastTree.node 99 61 (FastTree.node 83 115 reflT8_4 reflT8_5) (FastTree.node 116 81 reflT8_6 reflT8_7)))
def ekrEarBits8 : List Nat := [0, 4, 5, 9, 10, 14, 17, 19]
def ekrTarget8 : Nat := 42
def rotBitMap8 : List Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 14, 15, 16, 1, 17, 18, 2, 19, 3, 4]
def rotInvBitMap8 : List Nat := [9, 13, 16, 18, 19, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17]
def reflBitMap8 : List Nat := [19, 18, 16, 13, 9, 17, 15, 12, 8, 4, 14, 11, 7, 3, 10, 6, 2, 5, 1, 0]
def reflInvBitMap8 : List Nat := [19, 18, 16, 13, 9, 17, 15, 12, 8, 4, 14, 11, 7, 3, 10, 6, 2, 5, 1, 0]
def genPerms8W : List (List Nat) := [
  [
    0x4705b04c05a084, 0x5e05d04d05c042, 0x3803a03f03c03e, 0x4304806004e05f, 0x6305004f062061,
    0x33067066065064, 0x3502f030034031, 0x2c02d037036032, 0x5106802a02b02e, 0x5206a044049069,
    0x4103d04006c06b, 0x5306e06d03903b, 0x4504a07006f054, 0x7307207104604b, 0x57056055075074,
    0x78077076059058, 0x7d07c07b07a079, 0x8208108007f07e, 0x1501d01701c083, 0x2001f01801e013,
    0xe00f012010011, 0x14016022019021, 0x2501b01a024023, 0x9029028027026, 0xb00500600a007,
    0x200300d00c008, 0x29083000001004, 0x2007a00d037067, 0x3f01204105e06c, 0x6402608000402e,
    0x2207707c00a034, 0x6906f06007001d, 0x3004801604b05b, 0x4704901504a006, 0x102b03a00f03b,
    0xc036066028082, 0x4005d06b01f079, 0x8100302d03e011, 0x6306502502707f, 0x7e00903300b035
  ],
  [
    0x2407607b07d078, 0x7501c02102301e, 0x7405c06a072062, 0x5f06e071073061, 0x1b05905a06806d,
    0x18056008032050, 0x3c01003d04d052, 0x4f01a05800202c, 0x19055057007031, 0x5105304e054017,
    0x2f04301404604c, 0x42044013045005, 0x2a03800e039
  ]
]
def ekrSpec8_0 : List Nat × Nat × List Nat := ([
    0xc904a000004a412, 0xf828, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 21, [
    0x1000520600040, 0x819291480000000, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec8_1 : List Nat × Nat × List Nat := ([
    0xc904a400004a412, 0xf828, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 22, [
    0x1000520600040, 0x819291480000000, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec8_2 : List Nat × Nat × List Nat := ([
    0x0, 0x7ee3008c0000000, 0xee8, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 21, [
    0x0, 0x801cff700000000, 0x117, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec8_3 : List Nat × Nat × List Nat := ([
    0x0, 0x7fe3008c0000000, 0xee8, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 22, [
    0x0, 0x801cff700000000, 0x117, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec8_4 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x4f96bfff066be58, 0xfffffff8000383c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec8_5 : List Nat × Nat × List Nat := ([
    0x0, 0x40000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, [
    0x4f9680000000000, 0xfffffff8000383c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec8_6 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x4f96bfff066be5a, 0xfffffffc000f83c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec8_7 : List Nat × Nat × List Nat := ([
    0x800000000000000, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, [
    0x4916a45f066a45a, 0xc7bf917c000f83c, 0x117, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def subSpecT8_0 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 4 ekrSpec8_4 (FastTree.node 2 ekrSpec8_2 (FastTree.node 1 ekrSpec8_1 (FastTree.node 0 ekrSpec8_0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 3 ekrSpec8_3 FastTree.empty FastTree.empty)) (FastTree.node 6 ekrSpec8_6 (FastTree.node 5 ekrSpec8_5 FastTree.empty FastTree.empty) (FastTree.node 7 ekrSpec8_7 FastTree.empty FastTree.empty)))
def subSpecT8Root : FastTree (List Nat × Nat × List Nat) := subSpecT8_0
def subTree8W_0 : List (List Nat) := [
  [0x14006]
]
def subTree8W_1 : List (List Nat) := [
  [
    0x12006000013006, 0x6000011006000, 0xf006000010, 0xd00600000e006, 0x600000c006000,
    0xa00600000b, 0x8006000009006, 0x6000007006000, 0x5006000006, 0x3006000004006,
    0x6000002006000, 0x6000001, 0x7064007013002, 0x7c00707a007060, 0x706c007077007,
    0x2200702000705e, 0x701600701d007, 0x6007030007015, 0x7067007080007, 0x6900706f007070,
    0x5b007
  ]
]
def subTree8W_2 : List (List Nat) := [
  [0x14006]
]
def subTree8W_3 : List (List Nat) := [
  [
    0x12006000013006, 0x6000011006000, 0xf006000010, 0xd00600000e006, 0x600000c006000,
    0xa00600000b, 0x8006000009006, 0x6000007006000, 0x5006000006, 0x3006000004006,
    0x6000002006000, 0x6000001, 0x7064007009002, 0x7900707a007060, 0x707700707c007,
    0x5e00706b00706c, 0x706200705d007, 0x5c00706a007061, 0x7078007080007, 0x65007066007067,
    0x63007
  ]
]
def subTree8W_4 : List (List Nat) := [
  [
    0x3002028028006, 0x207400400206e, 0x4700900305c006, 0x307e00a002071, 0xc00207304900b,
    0x207b00d00205b, 0x7c01100206600f, 0x15002065012002, 0x2079016002061, 0x5d01d00206301c,
    0x1f00206001e002, 0x3062020002064, 0x2200206902d021, 0x6f03e02300306b, 0x25002067024002,
    0x207202600205e, 0x7002800206c027, 0x2b00205f029002, 0x207502e002068, 0x7603300206a030,
    0x35002078034002, 0x207703600207a, 0x6d03a00207d037, 0x4000207f03f002, 0x2081041002080,
    0x82048
  ]
]
def subTree8W_5 : List (List Nat) := [
  [
    0x2b002011027006, 0x207002d00207e, 0x7903000208102e, 0x34002077033002, 0x207a03500206b,
    0x7803700207c036, 0x3e00207f03a002, 0x207203f002080, 0x62041002064040, 0x48002082047002,
    0x606104900206a, 0x8203a002008026, 0x3f00207c03e002, 0x2064040002078, 0x72047002062041,
    0x49002079048002, 0x2005025006061, 0x62041002064040, 0x48002078047002, 0x6061049002079,
    0x78047002003024, 0x49002079048002, 0x2001023006062, 0x22006062049, 0x20006000021006,
    0x600001f006000, 0x1d00600001e, 0x1b00600001c006, 0x600001a006000, 0x18006000019,
    0x16006000017006, 0x5000015006000, 0x70007003005002, 0x706900706f007, 0x5f00707200705b,
    0x7081007082007, 0x7d00707e00707f, 0x707600707b007, 0x73007074007075, 0x706e007071007
  ],
  [0x6800706d]
]
def subTree8W_6 : List (List Nat) := [
  [
    0x7005005004005, 0x201402700605a, 0x41009002080003, 0xc00204800b002, 0x207c011002070,
    0x5b01c00202d016, 0x1e00203e01d002, 0x206401f002060, 0x69021002033020, 0x23002040022002,
    0x206702400206f, 0x6c02700205e025, 0x35002030028002, 0x707703600207a, 0x2014027006001,
    0x77009002071006, 0xf00207300d002, 0x207f01200207d, 0x5a01600205f015, 0x1d00206401c002,
    0x2061020002063, 0x68022002067021, 0x2500205e023002, 0x206d02600206c, 0x76030002074029,
    0x3700207a033002, 0x706e04100207b, 0x201402700604b, 0x7100a002078006, 0xf00206800d002,
    0x207c011002073, 0x7901600207b012, 0x1d00205e01c002, 0x206001e00205a, 0x5f02000206401f,
    0x2200206c021002, 0x207202600206b, 0x6a03000206e029, 0x37002076034002, 0x708004000206d
  ],
  [0x4a]
]
def subTree8W_7 : List (List Nat) := [
  [
    0x3002014027006, 0x207800600206f, 0x7c01100207100a, 0x1600205a015002, 0x205e01c002079,
    0x6001e00205d01d, 0x2000206401f002, 0x206b02200205c, 0x6d029002072026, 0x3000207002d002,
    0x207603400206a, 0x7703e002068037, 0x26006080040002, 0x2080003002008, 0x5e01c00207c011,
    0x1e00202d01d002, 0x206401f002060, 0x7703e002040022, 0x3002005025006, 0x2064011002080,
    0x7c03e00207702d, 0x24006060040002, 0x2080003002005, 0x7702d002064011, 0x4000207c03e002,
    0x2003023006060, 0x7c03e00207702d, 0x22006064040002, 0x207c03e002002, 0x1021006064040,
    0x20006064040002, 0x600001f006000, 0x1d00600001e, 0x1b00600001c006, 0x600001a006000,
    0x18006000019, 0x16006000017006, 0x5000015006000, 0x26007001005000, 0x700a007034007
  ],
  [
    0xf007048007012, 0x7037007029007, 0x3f00704100700d, 0x700400702e007, 0x4900704a00704b,
    0x703a007047007, 0x100702b
  ]
]
def s8ChunkW_0 : List (List Nat) := [
  [
    0x2002026028006, 0x6305600400305b, 0x900305e008002, 0x5c00a00207704d, 0xc00207100b002,
    0x5f03d00d003076, 0x11002060010002, 0x2065012002080, 0x7001b002064018, 0x1e00205d01d002,
    0x206101f002067, 0x32021003062020, 0x206b02200206c, 0x6e024002066023, 0x206f03c025003,
    0x7302700206a026, 0x29002074028002, 0x206902c002072, 0x7e02e00206802d, 0x35002079034002,
    0x207d03600207b, 0x6d03e002078037, 0x4100207f03f002, 0x207a050002081, 0x1008200407c052,
    0x2a029021009001, 0x4a04604103e035, 0x7607506805804c, 0xf00500800e082, 0xb009006007001,
    0xd00300200c004, 0x500600500000a, 0x8300403b007007, 0x4003301c000008, 0xe08305a05904b,
    0x200400600800a, 0xc
  ]
]
def avail8Mask_0 : List Nat := [
    0xfffffffffffffff, 0xfffffffffffffff, 0xfff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def avail8Mask_1 : List Nat := [
    0xfd7f9fdeffffdfc, 0x9ffefff8ffe3bcb, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s8ChunkW_1 : List (List Nat) := [
  [
    0x5002018028006, 0x205c006002067, 0x6000800205e007, 0xc00305b00b002, 0x3701400307704f,
    0x2079016002078, 0x6601a002065019, 0x1d00208001b002, 0x206101e00205d, 0x6202000206401f,
    0x2400206b022002, 0x2072026002069, 0x2f028003070027, 0x206a03000206f, 0x7c03200206c031,
    0x7f00407a050002, 0x39037024003008, 0x607f06e055047, 0x2004001007005, 0x22028006000003,
    0x700205b002002, 0x205e00800205c, 0x6d00b00207e00a, 0xd00307100c002, 0x6001000205f03d,
    0x18002080011002, 0x206601a002064, 0x5d01d00207001b, 0x1f00206701e002, 0x2062020002061,
    0x2c02300306b022, 0x306e024002069, 0x2600206f03c025, 0x2073027002072, 0x7f02d002074028,
    0x3200206a031002, 0x207803400206c, 0x7d03700207b036, 0x4f00207704d002, 0x207a050002079
  ],
  [
    0x6305600207c052, 0xd004010081004, 0x3803602d025023, 0x5705404904203b, 0xe08107e07106d,
    0x700600800500f, 0xb00400c009001, 0xd00a003002, 0x0
  ]
]
def avail8Mask_2 : List Nat := [
    0x417d9c5efffdde4, 0x9d9efff84fe138b, 0x13f, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s8ChunkW_2 : List (List Nat) := [
  [
    0x5002019028006, 0x205c006002067, 0x8001300206c007, 0x1500205e014002, 0x2079016002061,
    0x6401800205b017, 0x1a002065019002, 0x207001b002066, 0x6301e00205d01d, 0x2000206001f002,
    0x206b022002062, 0x6f028002072026, 0x3000207802f002, 0x207703100206a, 0x7a04f002045034,
    0x7b00407c056002, 0x3f02b02800b008, 0xe07b074051045, 0x200a00c004006, 0x1a028006000008,
    0x6002066005002, 0x207800700205c, 0x5f00b00205e008, 0x16002067014002, 0x2063017002079,
    0x65019002064018, 0x1b00206901a002, 0x205d01d002070, 0x6001f00206101e, 0x22002062020002,
    0x207202600206b, 0x2f02800305b027, 0x206a03000206f, 0x7c03200206c031, 0x5000207704f002,
    0x408005600207a, 0x2e02700c00807d, 0x7d07305304403a, 0x1004007005006, 0x3002
  ]
]
def avail8Mask_3 : List Nat := [
    0x179045efffc5e4, 0x859efff845e1083, 0x117, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s8ChunkW_3 : List (List Nat) := [
  [
    0x8002012028006, 0x206001000205e, 0x66013002065012, 0x1800205c015002, 0x2069019002064,
    0x5d01d00207901a, 0x2000206101f002, 0x206b022002062, 0x6c03200206a026, 0x4d00206f03c002,
    0x207a050002077, 0x1007800407c052, 0x1a01901200f00a, 0x4e04303c02c026, 0x7206f069066065,
    0xb00f00400e078, 0x100c007005008, 0xa00900600d002, 0x14028006000003, 0x6002067005002,
    0x206c00700205c, 0x6501200206600f, 0x1500205e014002, 0x2079016002061, 0x6f01a002069019,
    0x1e00205d01d002, 0x206401f002060, 0x6b022002062020, 0x2f002072026002, 0x206a030002078,
    0x7a04f002077031, 0xe002010080004, 0x3401e01b017011, 0x5f05b05604803d, 0xe080070067063,
    0x500d00a006001, 0xc002004009007, 0xb00f008003, 0x0
  ]
]
def avail8Mask_4 : List Nat := [
    0x78005a17901e0, 0x801c177005a0000, 0x16, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s8ChunkW_4 : List (List Nat) := [
  [
    0x8002009028006, 0x206001000205e, 0x6101f002064018, 0x22002062020002, 0x206c03200205d,
    0x7c05200207704d, 0x7006010079004, 0x2f022020015014, 0x6205d04f04d032, 0xe07907706c06a,
    0x500f00400b008, 0x600200c007001, 0xa00900300d, 0x1000200b028006, 0x205e013002060,
    0x7901600205c015, 0x1d002064018002, 0x206101f00205d, 0x6b022002062020, 0x5200206a030002,
    0x500807a00407c, 0x5c05003101d016, 0xa00400e07a06b, 0x600c002008, 0x0
  ]
]
def avail8Mask_5 : List Nat := [
    0x1000081090100, 0x13400400000, 0x10, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s8ChunkW_5 : List (List Nat) := [
  [
    0x64004000028006, 0x64060018010004, 0x6000004002006, 0x60013002002028, 0x7c00406401f002,
    0x3001f013008008, 0xe07c06105e052, 0xc00200400600a, 0x8
  ]
]
def avail8Mask_6 : List Nat := [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def masks9B0 : List Nat := [
    0x3f, 0x400001f, 0x100002f, 0x300000f, 0x600000f, 0x200037,
    0x4200017, 0x600027, 0x1400027, 0xe00007, 0x4a00007, 0x1c00007,
    0x3800007, 0x6800007, 0x2003b, 0x402001b, 0x102002b, 0x302000b,
    0x602000b, 0x60033, 0x240033, 0x4060013, 0x4240013, 0xe0023,
    0x10a0023, 0x2c0023, 0x680023, 0x1480023, 0x1e0003, 0x4160003,
    0x11a0003, 0x3120003, 0x6120003, 0x3c0003, 0x4340003, 0x780003,
    0x1580003, 0xf00003, 0x4b00003, 0x1d00003, 0x3900003, 0x6900003,
    0x103d, 0x400101d, 0x100102d, 0x300100d, 0x600100d, 0x201035,
    0x4201015, 0x601025
  ]
def masks9B1 : List Nat := [
    0x1401025, 0xe01005, 0x4a01005, 0x1c01005, 0x3801005, 0x6801005,
    0x3039, 0x22039, 0x4003019, 0x4022019, 0x1003029, 0x1022029,
    0x3003009, 0x6003009, 0x3022009, 0x6022009, 0x7031, 0x205031,
    0x26031, 0x64031, 0x244031, 0x4007011, 0x4205011, 0x4026011,
    0x4064011, 0x4244011, 0xf021, 0x100b021, 0x20d021, 0x609021,
    0x1409021, 0x2e021, 0x102a021, 0x6c021, 0x24c021, 0xe8021,
    0x10a8021, 0x2c8021, 0x688021, 0x1488021, 0x1f001, 0x4017001,
    0x101b001, 0x3013001, 0x6013001, 0x21d001, 0x4215001, 0x619001,
    0x1419001, 0xe11001
  ]
def masks9B2 : List Nat := [
    0x4a11001, 0x1c11001, 0x3811001, 0x6811001, 0x3e001, 0x4036001,
    0x103a001, 0x3032001, 0x6032001, 0x7c001, 0x25c001, 0x4074001,
    0x4254001, 0xf8001, 0x10b8001, 0x2d8001, 0x698001, 0x1498001,
    0x1f0001, 0x4170001, 0x11b0001, 0x3130001, 0x6130001, 0x3d0001,
    0x4350001, 0x790001, 0x1590001, 0xf10001, 0x4b10001, 0x1d10001,
    0x3910001, 0x6910001, 0x7e, 0x400005e, 0x100006e, 0x300004e,
    0x600004e, 0x200076, 0x4200056, 0x600066, 0x1400066, 0xe00046,
    0x4a00046, 0x1c00046, 0x3800046, 0x6800046, 0x2007a, 0x402005a,
    0x102006a, 0x302004a
  ]
def masks9B3 : List Nat := [
    0x602004a, 0x60072, 0x240072, 0x4060052, 0x4240052, 0xe0062,
    0x10a0062, 0x2c0062, 0x680062, 0x1480062, 0x1e0042, 0x4160042,
    0x11a0042, 0x3120042, 0x6120042, 0x3c0042, 0x4340042, 0x780042,
    0x1580042, 0xf00042, 0x4b00042, 0x1d00042, 0x3900042, 0x6900042,
    0xfc, 0x10bc, 0x40000dc, 0x400109c, 0x10000ec, 0x10010ac,
    0x30000cc, 0x60000cc, 0x300108c, 0x600108c, 0x2000f4, 0x2010b4,
    0x42000d4, 0x4201094, 0x6000e4, 0x14000e4, 0x6010a4, 0x14010a4,
    0xe000c4, 0x4a000c4, 0x1c000c4, 0x38000c4, 0x68000c4, 0xe01084,
    0x4a01084, 0x1c01084
  ]
def masks9B4 : List Nat := [
    0x3801084, 0x6801084, 0x1f8, 0x20178, 0x11b8, 0x3138,
    0x22138, 0x40001d8, 0x4020158, 0x4001198, 0x4003118, 0x4022118,
    0x10001e8, 0x1020168, 0x10011a8, 0x1003128, 0x1022128, 0x30001c8,
    0x60001c8, 0x3020148, 0x6020148, 0x3001188, 0x6001188, 0x3003108,
    0x6003108, 0x3022108, 0x6022108, 0x3f0, 0x2002f0, 0x20370,
    0x60270, 0x240270, 0x13b0, 0x2012b0, 0x3330, 0x22330,
    0x7230, 0x205230, 0x26230, 0x64230, 0x244230, 0x40003d0,
    0x42002d0, 0x4020350, 0x4060250, 0x4240250, 0x4001390, 0x4201290,
    0x4003310, 0x4022310
  ]
def masks9B5 : List Nat := [
    0x4007210, 0x4205210, 0x4026210, 0x4064210, 0x4244210, 0x7e0,
    0x10005e0, 0x2006e0, 0x6004e0, 0x14004e0, 0x20760, 0x1020560,
    0x60660, 0x240660, 0xe0460, 0x10a0460, 0x2c0460, 0x680460,
    0x1480460, 0x17a0, 0x10015a0, 0x2016a0, 0x6014a0, 0x14014a0,
    0x3720, 0x22720, 0x1003520, 0x1022520, 0x7620, 0x205620,
    0x26620, 0x64620, 0x244620, 0xf420, 0x100b420, 0x20d420,
    0x609420, 0x1409420, 0x2e420, 0x102a420, 0x6c420, 0x24c420,
    0xe8420, 0x10a8420, 0x2c8420, 0x688420, 0x1488420, 0xfc0,
    0x4000bc0, 0x1000dc0
  ]
def masks9B6 : List Nat := [
    0x30009c0, 0x60009c0, 0x200ec0, 0x4200ac0, 0x600cc0, 0x1400cc0,
    0xe008c0, 0x4a008c0, 0x1c008c0, 0x38008c0, 0x68008c0, 0x20f40,
    0x4020b40, 0x1020d40, 0x3020940, 0x6020940, 0x60e40, 0x240e40,
    0x4060a40, 0x4240a40, 0xe0c40, 0x10a0c40, 0x2c0c40, 0x680c40,
    0x1480c40, 0x1e0840, 0x4160840, 0x11a0840, 0x3120840, 0x6120840,
    0x3c0840, 0x4340840, 0x780840, 0x1580840, 0xf00840, 0x4b00840,
    0x1d00840, 0x3900840, 0x6900840, 0x1f80, 0x4001b80, 0x1001d80,
    0x3001980, 0x6001980, 0x201e80, 0x4201a80, 0x601c80, 0x1401c80,
    0xe01880, 0x4a01880
  ]
def masks9B7 : List Nat := [
    0x1c01880, 0x3801880, 0x6801880, 0x3f00, 0x22f00, 0x4003b00,
    0x4022b00, 0x1003d00, 0x1022d00, 0x3003900, 0x6003900, 0x3022900,
    0x6022900, 0x7e00, 0x205e00, 0x26e00, 0x64e00, 0x244e00,
    0x4007a00, 0x4205a00, 0x4026a00, 0x4064a00, 0x4244a00, 0xfc00,
    0x100bc00, 0x20dc00, 0x609c00, 0x1409c00, 0x2ec00, 0x102ac00,
    0x6cc00, 0x24cc00, 0xe8c00, 0x10a8c00, 0x2c8c00, 0x688c00,
    0x1488c00, 0x1f800, 0x4017800, 0x101b800, 0x3013800, 0x6013800,
    0x21d800, 0x4215800, 0x619800, 0x1419800, 0xe11800, 0x4a11800,
    0x1c11800, 0x3811800
  ]
def masks9B8 : List Nat := [
    0x6811800, 0x3e800, 0x4036800, 0x103a800, 0x3032800, 0x6032800,
    0x7c800, 0x25c800, 0x4074800, 0x4254800, 0xf8800, 0x10b8800,
    0x2d8800, 0x698800, 0x1498800, 0x1f0800, 0x4170800, 0x11b0800,
    0x3130800, 0x6130800, 0x3d0800, 0x4350800, 0x790800, 0x1590800,
    0xf10800, 0x4b10800, 0x1d10800, 0x3910800, 0x6910800
  ]
def masks9Lit : List Nat := concatLists [masks9B0, masks9B1, masks9B2, masks9B3, masks9B4, masks9B5, masks9B6, masks9B7, masks9B8]
def mt9_0 : FastTree (Nat) := (FastTree.node 13 0x6800007 (FastTree.node 6 0x4200017 (FastTree.node 3 0x300000f (FastTree.node 1 0x400001f (FastTree.node 0 0x3f FastTree.empty FastTree.empty) (FastTree.node 2 0x100002f FastTree.empty FastTree.empty)) (FastTree.node 5 0x200037 (FastTree.node 4 0x600000f FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 10 0x4a00007 (FastTree.node 8 0x1400027 (FastTree.node 7 0x600027 FastTree.empty FastTree.empty) (FastTree.node 9 0xe00007 FastTree.empty FastTree.empty)) (FastTree.node 12 0x3800007 (FastTree.node 11 0x1c00007 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 20 0x240033 (FastTree.node 17 0x302000b (FastTree.node 15 0x402001b (FastTree.node 14 0x2003b FastTree.empty FastTree.empty) (FastTree.node 16 0x102002b FastTree.empty FastTree.empty)) (FastTree.node 19 0x60033 (FastTree.node 18 0x602000b FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 23 0xe0023 (FastTree.node 22 0x4240013 (FastTree.node 21 0x4060013 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 25 0x2c0023 (FastTree.node 24 0x10a0023 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_1 : FastTree (Nat) := (FastTree.node 40 0x3900003 (FastTree.node 33 0x3c0003 (FastTree.node 30 0x11a0003 (FastTree.node 28 0x1e0003 (FastTree.node 27 0x1480023 FastTree.empty FastTree.empty) (FastTree.node 29 0x4160003 FastTree.empty FastTree.empty)) (FastTree.node 32 0x6120003 (FastTree.node 31 0x3120003 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 37 0xf00003 (FastTree.node 35 0x780003 (FastTree.node 34 0x4340003 FastTree.empty FastTree.empty) (FastTree.node 36 0x1580003 FastTree.empty FastTree.empty)) (FastTree.node 39 0x1d00003 (FastTree.node 38 0x4b00003 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 47 0x201035 (FastTree.node 44 0x100102d (FastTree.node 42 0x103d (FastTree.node 41 0x6900003 FastTree.empty FastTree.empty) (FastTree.node 43 0x400101d FastTree.empty FastTree.empty)) (FastTree.node 46 0x600100d (FastTree.node 45 0x300100d FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 50 0x1401025 (FastTree.node 49 0x601025 (FastTree.node 48 0x4201015 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 52 0x4a01005 (FastTree.node 51 0xe01005 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_2 : FastTree (Nat) := (FastTree.node 67 0x205031 (FastTree.node 60 0x1003029 (FastTree.node 57 0x22039 (FastTree.node 55 0x6801005 (FastTree.node 54 0x3801005 FastTree.empty FastTree.empty) (FastTree.node 56 0x3039 FastTree.empty FastTree.empty)) (FastTree.node 59 0x4022019 (FastTree.node 58 0x4003019 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 64 0x3022009 (FastTree.node 62 0x3003009 (FastTree.node 61 0x1022029 FastTree.empty FastTree.empty) (FastTree.node 63 0x6003009 FastTree.empty FastTree.empty)) (FastTree.node 66 0x7031 (FastTree.node 65 0x6022009 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 74 0x4064011 (FastTree.node 71 0x4007011 (FastTree.node 69 0x64031 (FastTree.node 68 0x26031 FastTree.empty FastTree.empty) (FastTree.node 70 0x244031 FastTree.empty FastTree.empty)) (FastTree.node 73 0x4026011 (FastTree.node 72 0x4205011 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 77 0x100b021 (FastTree.node 76 0xf021 (FastTree.node 75 0x4244011 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 79 0x609021 (FastTree.node 78 0x20d021 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_3 : FastTree (Nat) := (FastTree.node 94 0x6013001 (FastTree.node 87 0x2c8021 (FastTree.node 84 0x24c021 (FastTree.node 82 0x102a021 (FastTree.node 81 0x2e021 FastTree.empty FastTree.empty) (FastTree.node 83 0x6c021 FastTree.empty FastTree.empty)) (FastTree.node 86 0x10a8021 (FastTree.node 85 0xe8021 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 91 0x4017001 (FastTree.node 89 0x1488021 (FastTree.node 88 0x688021 FastTree.empty FastTree.empty) (FastTree.node 90 0x1f001 FastTree.empty FastTree.empty)) (FastTree.node 93 0x3013001 (FastTree.node 92 0x101b001 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 101 0x1c11001 (FastTree.node 98 0x1419001 (FastTree.node 96 0x4215001 (FastTree.node 95 0x21d001 FastTree.empty FastTree.empty) (FastTree.node 97 0x619001 FastTree.empty FastTree.empty)) (FastTree.node 100 0x4a11001 (FastTree.node 99 0xe11001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 104 0x3e001 (FastTree.node 103 0x6811001 (FastTree.node 102 0x3811001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 106 0x103a001 (FastTree.node 105 0x4036001 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_4 : FastTree (Nat) := (FastTree.node 121 0x3130001 (FastTree.node 114 0x10b8001 (FastTree.node 111 0x4074001 (FastTree.node 109 0x7c001 (FastTree.node 108 0x6032001 FastTree.empty FastTree.empty) (FastTree.node 110 0x25c001 FastTree.empty FastTree.empty)) (FastTree.node 113 0xf8001 (FastTree.node 112 0x4254001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 118 0x1f0001 (FastTree.node 116 0x698001 (FastTree.node 115 0x2d8001 FastTree.empty FastTree.empty) (FastTree.node 117 0x1498001 FastTree.empty FastTree.empty)) (FastTree.node 120 0x11b0001 (FastTree.node 119 0x4170001 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 128 0x4b10001 (FastTree.node 125 0x790001 (FastTree.node 123 0x3d0001 (FastTree.node 122 0x6130001 FastTree.empty FastTree.empty) (FastTree.node 124 0x4350001 FastTree.empty FastTree.empty)) (FastTree.node 127 0xf10001 (FastTree.node 126 0x1590001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 131 0x6910001 (FastTree.node 130 0x3910001 (FastTree.node 129 0x1d10001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 133 0x400005e (FastTree.node 132 0x7e FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_5 : FastTree (Nat) := (FastTree.node 148 0x102006a (FastTree.node 141 0xe00046 (FastTree.node 138 0x4200056 (FastTree.node 136 0x600004e (FastTree.node 135 0x300004e FastTree.empty FastTree.empty) (FastTree.node 137 0x200076 FastTree.empty FastTree.empty)) (FastTree.node 140 0x1400066 (FastTree.node 139 0x600066 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 145 0x6800046 (FastTree.node 143 0x1c00046 (FastTree.node 142 0x4a00046 FastTree.empty FastTree.empty) (FastTree.node 144 0x3800046 FastTree.empty FastTree.empty)) (FastTree.node 147 0x402005a (FastTree.node 146 0x2007a FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 155 0xe0062 (FastTree.node 152 0x240072 (FastTree.node 150 0x602004a (FastTree.node 149 0x302004a FastTree.empty FastTree.empty) (FastTree.node 151 0x60072 FastTree.empty FastTree.empty)) (FastTree.node 154 0x4240052 (FastTree.node 153 0x4060052 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 158 0x680062 (FastTree.node 157 0x2c0062 (FastTree.node 156 0x10a0062 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 160 0x1e0042 (FastTree.node 159 0x1480062 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_6 : FastTree (Nat) := (FastTree.node 175 0x10bc (FastTree.node 168 0x1580042 (FastTree.node 165 0x3c0042 (FastTree.node 163 0x3120042 (FastTree.node 162 0x11a0042 FastTree.empty FastTree.empty) (FastTree.node 164 0x6120042 FastTree.empty FastTree.empty)) (FastTree.node 167 0x780042 (FastTree.node 166 0x4340042 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 172 0x3900042 (FastTree.node 170 0x4b00042 (FastTree.node 169 0xf00042 FastTree.empty FastTree.empty) (FastTree.node 171 0x1d00042 FastTree.empty FastTree.empty)) (FastTree.node 174 0xfc (FastTree.node 173 0x6900042 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 182 0x300108c (FastTree.node 179 0x10010ac (FastTree.node 177 0x400109c (FastTree.node 176 0x40000dc FastTree.empty FastTree.empty) (FastTree.node 178 0x10000ec FastTree.empty FastTree.empty)) (FastTree.node 181 0x60000cc (FastTree.node 180 0x30000cc FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 185 0x2010b4 (FastTree.node 184 0x2000f4 (FastTree.node 183 0x600108c FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 187 0x4201094 (FastTree.node 186 0x42000d4 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_7 : FastTree (Nat) := (FastTree.node 201 0x6801084 (FastTree.node 195 0x38000c4 (FastTree.node 192 0xe000c4 (FastTree.node 190 0x6010a4 (FastTree.node 189 0x14000e4 FastTree.empty FastTree.empty) (FastTree.node 191 0x14010a4 FastTree.empty FastTree.empty)) (FastTree.node 194 0x1c000c4 (FastTree.node 193 0x4a000c4 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 198 0x4a01084 (FastTree.node 197 0xe01084 (FastTree.node 196 0x68000c4 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 200 0x3801084 (FastTree.node 199 0x1c01084 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 208 0x4020158 (FastTree.node 205 0x3138 (FastTree.node 203 0x20178 (FastTree.node 202 0x1f8 FastTree.empty FastTree.empty) (FastTree.node 204 0x11b8 FastTree.empty FastTree.empty)) (FastTree.node 207 0x40001d8 (FastTree.node 206 0x22138 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 211 0x4022118 (FastTree.node 210 0x4003118 (FastTree.node 209 0x4001198 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 213 0x1020168 (FastTree.node 212 0x10001e8 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_8 : FastTree (Nat) := (FastTree.node 228 0x2002f0 (FastTree.node 221 0x3001188 (FastTree.node 218 0x60001c8 (FastTree.node 216 0x1022128 (FastTree.node 215 0x1003128 FastTree.empty FastTree.empty) (FastTree.node 217 0x30001c8 FastTree.empty FastTree.empty)) (FastTree.node 220 0x6020148 (FastTree.node 219 0x3020148 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 225 0x3022108 (FastTree.node 223 0x3003108 (FastTree.node 222 0x6001188 FastTree.empty FastTree.empty) (FastTree.node 224 0x6003108 FastTree.empty FastTree.empty)) (FastTree.node 227 0x3f0 (FastTree.node 226 0x6022108 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 235 0x22330 (FastTree.node 232 0x13b0 (FastTree.node 230 0x60270 (FastTree.node 229 0x20370 FastTree.empty FastTree.empty) (FastTree.node 231 0x240270 FastTree.empty FastTree.empty)) (FastTree.node 234 0x3330 (FastTree.node 233 0x2012b0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 238 0x26230 (FastTree.node 237 0x205230 (FastTree.node 236 0x7230 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 240 0x244230 (FastTree.node 239 0x64230 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_9 : FastTree (Nat) := (FastTree.node 255 0x7e0 (FastTree.node 248 0x4003310 (FastTree.node 245 0x4240250 (FastTree.node 243 0x4020350 (FastTree.node 242 0x42002d0 FastTree.empty FastTree.empty) (FastTree.node 244 0x4060250 FastTree.empty FastTree.empty)) (FastTree.node 247 0x4201290 (FastTree.node 246 0x4001390 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 252 0x4026210 (FastTree.node 250 0x4007210 (FastTree.node 249 0x4022310 FastTree.empty FastTree.empty) (FastTree.node 251 0x4205210 FastTree.empty FastTree.empty)) (FastTree.node 254 0x4244210 (FastTree.node 253 0x4064210 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 262 0x60660 (FastTree.node 259 0x14004e0 (FastTree.node 257 0x2006e0 (FastTree.node 256 0x10005e0 FastTree.empty FastTree.empty) (FastTree.node 258 0x6004e0 FastTree.empty FastTree.empty)) (FastTree.node 261 0x1020560 (FastTree.node 260 0x20760 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 265 0x10a0460 (FastTree.node 264 0xe0460 (FastTree.node 263 0x240660 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 267 0x680460 (FastTree.node 266 0x2c0460 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_10 : FastTree (Nat) := (FastTree.node 282 0x244620 (FastTree.node 275 0x22720 (FastTree.node 272 0x6014a0 (FastTree.node 270 0x10015a0 (FastTree.node 269 0x17a0 FastTree.empty FastTree.empty) (FastTree.node 271 0x2016a0 FastTree.empty FastTree.empty)) (FastTree.node 274 0x3720 (FastTree.node 273 0x14014a0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 279 0x205620 (FastTree.node 277 0x1022520 (FastTree.node 276 0x1003520 FastTree.empty FastTree.empty) (FastTree.node 278 0x7620 FastTree.empty FastTree.empty)) (FastTree.node 281 0x64620 (FastTree.node 280 0x26620 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 289 0x102a420 (FastTree.node 286 0x609420 (FastTree.node 284 0x100b420 (FastTree.node 283 0xf420 FastTree.empty FastTree.empty) (FastTree.node 285 0x20d420 FastTree.empty FastTree.empty)) (FastTree.node 288 0x2e420 (FastTree.node 287 0x1409420 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 292 0xe8420 (FastTree.node 291 0x24c420 (FastTree.node 290 0x6c420 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 294 0x2c8420 (FastTree.node 293 0x10a8420 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_11 : FastTree (Nat) := (FastTree.node 309 0x38008c0 (FastTree.node 302 0x200ec0 (FastTree.node 299 0x1000dc0 (FastTree.node 297 0xfc0 (FastTree.node 296 0x1488420 FastTree.empty FastTree.empty) (FastTree.node 298 0x4000bc0 FastTree.empty FastTree.empty)) (FastTree.node 301 0x60009c0 (FastTree.node 300 0x30009c0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 306 0xe008c0 (FastTree.node 304 0x600cc0 (FastTree.node 303 0x4200ac0 FastTree.empty FastTree.empty) (FastTree.node 305 0x1400cc0 FastTree.empty FastTree.empty)) (FastTree.node 308 0x1c008c0 (FastTree.node 307 0x4a008c0 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 316 0x60e40 (FastTree.node 313 0x1020d40 (FastTree.node 311 0x20f40 (FastTree.node 310 0x68008c0 FastTree.empty FastTree.empty) (FastTree.node 312 0x4020b40 FastTree.empty FastTree.empty)) (FastTree.node 315 0x6020940 (FastTree.node 314 0x3020940 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 319 0x4240a40 (FastTree.node 318 0x4060a40 (FastTree.node 317 0x240e40 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 321 0x10a0c40 (FastTree.node 320 0xe0c40 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_12 : FastTree (Nat) := (FastTree.node 336 0x1d00840 (FastTree.node 329 0x6120840 (FastTree.node 326 0x4160840 (FastTree.node 324 0x1480c40 (FastTree.node 323 0x680c40 FastTree.empty FastTree.empty) (FastTree.node 325 0x1e0840 FastTree.empty FastTree.empty)) (FastTree.node 328 0x3120840 (FastTree.node 327 0x11a0840 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 333 0x1580840 (FastTree.node 331 0x4340840 (FastTree.node 330 0x3c0840 FastTree.empty FastTree.empty) (FastTree.node 332 0x780840 FastTree.empty FastTree.empty)) (FastTree.node 335 0x4b00840 (FastTree.node 334 0xf00840 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 343 0x6001980 (FastTree.node 340 0x4001b80 (FastTree.node 338 0x6900840 (FastTree.node 337 0x3900840 FastTree.empty FastTree.empty) (FastTree.node 339 0x1f80 FastTree.empty FastTree.empty)) (FastTree.node 342 0x3001980 (FastTree.node 341 0x1001d80 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 346 0x601c80 (FastTree.node 345 0x4201a80 (FastTree.node 344 0x201e80 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 348 0xe01880 (FastTree.node 347 0x1401c80 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_13 : FastTree (Nat) := (FastTree.node 363 0x7e00 (FastTree.node 356 0x4022b00 (FastTree.node 353 0x3f00 (FastTree.node 351 0x3801880 (FastTree.node 350 0x1c01880 FastTree.empty FastTree.empty) (FastTree.node 352 0x6801880 FastTree.empty FastTree.empty)) (FastTree.node 355 0x4003b00 (FastTree.node 354 0x22f00 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 360 0x6003900 (FastTree.node 358 0x1022d00 (FastTree.node 357 0x1003d00 FastTree.empty FastTree.empty) (FastTree.node 359 0x3003900 FastTree.empty FastTree.empty)) (FastTree.node 362 0x6022900 (FastTree.node 361 0x3022900 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 370 0x4026a00 (FastTree.node 367 0x244e00 (FastTree.node 365 0x26e00 (FastTree.node 364 0x205e00 FastTree.empty FastTree.empty) (FastTree.node 366 0x64e00 FastTree.empty FastTree.empty)) (FastTree.node 369 0x4205a00 (FastTree.node 368 0x4007a00 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 373 0xfc00 (FastTree.node 372 0x4244a00 (FastTree.node 371 0x4064a00 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 375 0x20dc00 (FastTree.node 374 0x100bc00 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_14 : FastTree (Nat) := (FastTree.node 390 0x3013800 (FastTree.node 383 0x10a8c00 (FastTree.node 380 0x6cc00 (FastTree.node 378 0x2ec00 (FastTree.node 377 0x1409c00 FastTree.empty FastTree.empty) (FastTree.node 379 0x102ac00 FastTree.empty FastTree.empty)) (FastTree.node 382 0xe8c00 (FastTree.node 381 0x24cc00 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 387 0x1f800 (FastTree.node 385 0x688c00 (FastTree.node 384 0x2c8c00 FastTree.empty FastTree.empty) (FastTree.node 386 0x1488c00 FastTree.empty FastTree.empty)) (FastTree.node 389 0x101b800 (FastTree.node 388 0x4017800 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 397 0x4a11800 (FastTree.node 394 0x619800 (FastTree.node 392 0x21d800 (FastTree.node 391 0x6013800 FastTree.empty FastTree.empty) (FastTree.node 393 0x4215800 FastTree.empty FastTree.empty)) (FastTree.node 396 0xe11800 (FastTree.node 395 0x1419800 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 400 0x6811800 (FastTree.node 399 0x3811800 (FastTree.node 398 0x1c11800 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 402 0x4036800 (FastTree.node 401 0x3e800 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_15 : FastTree (Nat) := (FastTree.node 416 0x4170800 (FastTree.node 410 0xf8800 (FastTree.node 407 0x25c800 (FastTree.node 405 0x6032800 (FastTree.node 404 0x3032800 FastTree.empty FastTree.empty) (FastTree.node 406 0x7c800 FastTree.empty FastTree.empty)) (FastTree.node 409 0x4254800 (FastTree.node 408 0x4074800 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 413 0x698800 (FastTree.node 412 0x2d8800 (FastTree.node 411 0x10b8800 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 415 0x1f0800 (FastTree.node 414 0x1498800 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 423 0x1590800 (FastTree.node 420 0x3d0800 (FastTree.node 418 0x3130800 (FastTree.node 417 0x11b0800 FastTree.empty FastTree.empty) (FastTree.node 419 0x6130800 FastTree.empty FastTree.empty)) (FastTree.node 422 0x790800 (FastTree.node 421 0x4350800 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 426 0x1d10800 (FastTree.node 425 0x4b10800 (FastTree.node 424 0xf10800 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 428 0x6910800 (FastTree.node 427 0x3910800 FastTree.empty FastTree.empty) FastTree.empty))))
def mt9_16 : FastTree (Nat) := (FastTree.node 214 0x10011a8 (FastTree.node 107 0x3032001 (FastTree.node 53 0x1c01005 (FastTree.node 26 0x680023 mt9_0 mt9_1) (FastTree.node 80 0x1409021 mt9_2 mt9_3)) (FastTree.node 161 0x4160042 (FastTree.node 134 0x100006e mt9_4 mt9_5) (FastTree.node 188 0x6000e4 mt9_6 mt9_7))) (FastTree.node 322 0x2c0c40 (FastTree.node 268 0x1480460 (FastTree.node 241 0x40003d0 mt9_8 mt9_9) (FastTree.node 295 0x688420 mt9_10 mt9_11)) (FastTree.node 376 0x609c00 (FastTree.node 349 0x4a01880 mt9_12 mt9_13) (FastTree.node 403 0x103a800 mt9_14 mt9_15))))
def mt9Root : FastTree (Nat) := mt9_16
def rotT9_0 : FastTree (Nat) := (FastTree.node 13 202 (FastTree.node 6 256 (FastTree.node 3 241 (FastTree.node 1 255 (FastTree.node 0 297 FastTree.empty FastTree.empty) (FastTree.node 2 298 FastTree.empty FastTree.empty)) (FastTree.node 5 299 (FastTree.node 4 227 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 10 212 (FastTree.node 8 301 (FastTree.node 7 300 FastTree.empty FastTree.empty) (FastTree.node 9 217 FastTree.empty FastTree.empty)) (FastTree.node 12 207 (FastTree.node 11 218 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 20 305 (FastTree.node 17 242 (FastTree.node 15 257 (FastTree.node 14 302 FastTree.empty FastTree.empty) (FastTree.node 16 303 FastTree.empty FastTree.empty)) (FastTree.node 19 304 (FastTree.node 18 228 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 23 306 (FastTree.node 22 259 (FastTree.node 21 258 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 25 308 (FastTree.node 24 307 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_1 : FastTree (Nat) := (FastTree.node 40 176 (FastTree.node 33 194 (FastTree.node 30 193 (FastTree.node 28 192 (FastTree.node 27 310 FastTree.empty FastTree.empty) (FastTree.node 29 188 FastTree.empty FastTree.empty)) (FastTree.node 32 184 (FastTree.node 31 186 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 37 180 (FastTree.node 35 195 (FastTree.node 34 189 FastTree.empty FastTree.empty) (FastTree.node 36 196 FastTree.empty FastTree.empty)) (FastTree.node 39 181 (FastTree.node 38 178 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 47 313 (FastTree.node 44 312 (FastTree.node 42 311 (FastTree.node 41 174 FastTree.empty FastTree.empty) (FastTree.node 43 260 FastTree.empty FastTree.empty)) (FastTree.node 46 229 (FastTree.node 45 243 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 50 315 (FastTree.node 49 314 (FastTree.node 48 261 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 52 213 (FastTree.node 51 219 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_2 : FastTree (Nat) := (FastTree.node 67 321 (FastTree.node 60 318 (FastTree.node 57 317 (FastTree.node 55 203 (FastTree.node 54 208 FastTree.empty FastTree.empty) (FastTree.node 56 316 FastTree.empty FastTree.empty)) (FastTree.node 59 263 (FastTree.node 58 262 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 64 245 (FastTree.node 62 244 (FastTree.node 61 319 FastTree.empty FastTree.empty) (FastTree.node 63 230 FastTree.empty FastTree.empty)) (FastTree.node 66 320 (FastTree.node 65 231 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 74 267 (FastTree.node 71 264 (FastTree.node 69 323 (FastTree.node 68 322 FastTree.empty FastTree.empty) (FastTree.node 70 324 FastTree.empty FastTree.empty)) (FastTree.node 73 266 (FastTree.node 72 265 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 77 326 (FastTree.node 76 325 (FastTree.node 75 268 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 79 328 (FastTree.node 78 327 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_3 : FastTree (Nat) := (FastTree.node 94 151 (FastTree.node 87 336 (FastTree.node 84 333 (FastTree.node 82 331 (FastTree.node 81 330 FastTree.empty FastTree.empty) (FastTree.node 83 332 FastTree.empty FastTree.empty)) (FastTree.node 86 335 (FastTree.node 85 334 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 91 155 (FastTree.node 89 338 (FastTree.node 88 337 FastTree.empty FastTree.empty) (FastTree.node 90 160 FastTree.empty FastTree.empty)) (FastTree.node 93 153 (FastTree.node 92 161 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 101 150 (FastTree.node 98 164 (FastTree.node 96 156 (FastTree.node 95 162 FastTree.empty FastTree.empty) (FastTree.node 97 163 FastTree.empty FastTree.empty)) (FastTree.node 100 148 (FastTree.node 99 149 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 104 165 (FastTree.node 103 146 (FastTree.node 102 147 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 106 166 (FastTree.node 105 157 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_4 : FastTree (Nat) := (FastTree.node 121 138 (FastTree.node 114 170 (FastTree.node 111 158 (FastTree.node 109 167 (FastTree.node 108 152 FastTree.empty FastTree.empty) (FastTree.node 110 168 FastTree.empty FastTree.empty)) (FastTree.node 113 169 (FastTree.node 112 159 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 118 141 (FastTree.node 116 172 (FastTree.node 115 171 FastTree.empty FastTree.empty) (FastTree.node 117 173 FastTree.empty FastTree.empty)) (FastTree.node 120 142 (FastTree.node 119 139 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 128 134 (FastTree.node 125 144 (FastTree.node 123 143 (FastTree.node 122 137 FastTree.empty FastTree.empty) (FastTree.node 124 140 FastTree.empty FastTree.empty)) (FastTree.node 127 135 (FastTree.node 126 145 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 131 132 (FastTree.node 130 133 (FastTree.node 129 136 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 133 269 (FastTree.node 132 339 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_5 : FastTree (Nat) := (FastTree.node 148 345 (FastTree.node 141 221 (FastTree.node 138 270 (FastTree.node 136 232 (FastTree.node 135 246 FastTree.empty FastTree.empty) (FastTree.node 137 341 FastTree.empty FastTree.empty)) (FastTree.node 140 343 (FastTree.node 139 342 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 145 204 (FastTree.node 143 222 (FastTree.node 142 214 FastTree.empty FastTree.empty) (FastTree.node 144 209 FastTree.empty FastTree.empty)) (FastTree.node 147 271 (FastTree.node 146 344 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 155 348 (FastTree.node 152 347 (FastTree.node 150 233 (FastTree.node 149 247 FastTree.empty FastTree.empty) (FastTree.node 151 346 FastTree.empty FastTree.empty)) (FastTree.node 154 273 (FastTree.node 153 272 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 158 351 (FastTree.node 157 350 (FastTree.node 156 349 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 160 197 (FastTree.node 159 352 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_6 : FastTree (Nat) := (FastTree.node 175 354 (FastTree.node 168 201 (FastTree.node 165 199 (FastTree.node 163 187 (FastTree.node 162 198 FastTree.empty FastTree.empty) (FastTree.node 164 185 FastTree.empty FastTree.empty)) (FastTree.node 167 200 (FastTree.node 166 191 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 172 177 (FastTree.node 170 179 (FastTree.node 169 182 FastTree.empty FastTree.empty) (FastTree.node 171 183 FastTree.empty FastTree.empty)) (FastTree.node 174 353 (FastTree.node 173 175 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 182 249 (FastTree.node 179 356 (FastTree.node 177 275 (FastTree.node 176 274 FastTree.empty FastTree.empty) (FastTree.node 178 355 FastTree.empty FastTree.empty)) (FastTree.node 181 234 (FastTree.node 180 248 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 185 358 (FastTree.node 184 357 (FastTree.node 183 235 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 187 277 (FastTree.node 186 276 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_7 : FastTree (Nat) := (FastTree.node 201 206 (FastTree.node 195 210 (FastTree.node 192 223 (FastTree.node 190 361 (FastTree.node 189 360 FastTree.empty FastTree.empty) (FastTree.node 191 362 FastTree.empty FastTree.empty)) (FastTree.node 194 224 (FastTree.node 193 215 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 198 216 (FastTree.node 197 225 (FastTree.node 196 205 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 200 211 (FastTree.node 199 226 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 208 279 (FastTree.node 205 366 (FastTree.node 203 364 (FastTree.node 202 363 FastTree.empty FastTree.empty) (FastTree.node 204 365 FastTree.empty FastTree.empty)) (FastTree.node 207 278 (FastTree.node 206 367 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 211 282 (FastTree.node 210 281 (FastTree.node 209 280 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 213 369 (FastTree.node 212 368 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_8 : FastTree (Nat) := (FastTree.node 228 374 (FastTree.node 221 252 (FastTree.node 218 236 (FastTree.node 216 372 (FastTree.node 215 371 FastTree.empty FastTree.empty) (FastTree.node 217 250 FastTree.empty FastTree.empty)) (FastTree.node 220 237 (FastTree.node 219 251 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 225 254 (FastTree.node 223 253 (FastTree.node 222 238 FastTree.empty FastTree.empty) (FastTree.node 224 239 FastTree.empty FastTree.empty)) (FastTree.node 227 373 (FastTree.node 226 240 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 235 381 (FastTree.node 232 378 (FastTree.node 230 376 (FastTree.node 229 375 FastTree.empty FastTree.empty) (FastTree.node 231 377 FastTree.empty FastTree.empty)) (FastTree.node 234 380 (FastTree.node 233 379 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 238 384 (FastTree.node 237 383 (FastTree.node 236 382 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 240 386 (FastTree.node 239 385 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_9 : FastTree (Nat) := (FastTree.node 255 387 (FastTree.node 248 290 (FastTree.node 245 287 (FastTree.node 243 285 (FastTree.node 242 284 FastTree.empty FastTree.empty) (FastTree.node 244 286 FastTree.empty FastTree.empty)) (FastTree.node 247 289 (FastTree.node 246 288 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 252 294 (FastTree.node 250 292 (FastTree.node 249 291 FastTree.empty FastTree.empty) (FastTree.node 251 293 FastTree.empty FastTree.empty)) (FastTree.node 254 296 (FastTree.node 253 295 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 262 394 (FastTree.node 259 391 (FastTree.node 257 389 (FastTree.node 256 388 FastTree.empty FastTree.empty) (FastTree.node 258 390 FastTree.empty FastTree.empty)) (FastTree.node 261 393 (FastTree.node 260 392 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 265 397 (FastTree.node 264 396 (FastTree.node 263 395 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 267 399 (FastTree.node 266 398 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_10 : FastTree (Nat) := (FastTree.node 282 414 (FastTree.node 275 407 (FastTree.node 272 404 (FastTree.node 270 402 (FastTree.node 269 401 FastTree.empty FastTree.empty) (FastTree.node 271 403 FastTree.empty FastTree.empty)) (FastTree.node 274 406 (FastTree.node 273 405 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 279 411 (FastTree.node 277 409 (FastTree.node 276 408 FastTree.empty FastTree.empty) (FastTree.node 278 410 FastTree.empty FastTree.empty)) (FastTree.node 281 413 (FastTree.node 280 412 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 289 421 (FastTree.node 286 418 (FastTree.node 284 416 (FastTree.node 283 415 FastTree.empty FastTree.empty) (FastTree.node 285 417 FastTree.empty FastTree.empty)) (FastTree.node 288 420 (FastTree.node 287 419 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 292 424 (FastTree.node 291 423 (FastTree.node 290 422 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 294 426 (FastTree.node 293 425 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_11 : FastTree (Nat) := (FastTree.node 309 58 (FastTree.node 302 92 (FastTree.node 299 91 (FastTree.node 297 90 (FastTree.node 296 428 FastTree.empty FastTree.empty) (FastTree.node 298 76 FastTree.empty FastTree.empty)) (FastTree.node 301 66 (FastTree.node 300 71 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 306 62 (FastTree.node 304 93 (FastTree.node 303 77 FastTree.empty FastTree.empty) (FastTree.node 305 94 FastTree.empty FastTree.empty)) (FastTree.node 308 63 (FastTree.node 307 60 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 316 97 (FastTree.node 313 96 (FastTree.node 311 95 (FastTree.node 310 56 FastTree.empty FastTree.empty) (FastTree.node 312 78 FastTree.empty FastTree.empty)) (FastTree.node 315 67 (FastTree.node 314 72 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 319 80 (FastTree.node 318 79 (FastTree.node 317 98 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 321 100 (FastTree.node 320 99 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_12 : FastTree (Nat) := (FastTree.node 336 46 (FastTree.node 329 47 (FastTree.node 326 49 (FastTree.node 324 103 (FastTree.node 323 102 FastTree.empty FastTree.empty) (FastTree.node 325 51 FastTree.empty FastTree.empty)) (FastTree.node 328 48 (FastTree.node 327 52 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 333 55 (FastTree.node 331 50 (FastTree.node 330 53 FastTree.empty FastTree.empty) (FastTree.node 332 54 FastTree.empty FastTree.empty)) (FastTree.node 335 44 (FastTree.node 334 45 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 343 68 (FastTree.node 340 81 (FastTree.node 338 42 (FastTree.node 337 43 FastTree.empty FastTree.empty) (FastTree.node 339 104 FastTree.empty FastTree.empty)) (FastTree.node 342 73 (FastTree.node 341 105 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 346 107 (FastTree.node 345 82 (FastTree.node 344 106 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 348 64 (FastTree.node 347 108 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_13 : FastTree (Nat) := (FastTree.node 363 113 (FastTree.node 356 84 (FastTree.node 353 109 (FastTree.node 351 59 (FastTree.node 350 65 FastTree.empty FastTree.empty) (FastTree.node 352 57 FastTree.empty FastTree.empty)) (FastTree.node 355 83 (FastTree.node 354 110 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 360 69 (FastTree.node 358 112 (FastTree.node 357 111 FastTree.empty FastTree.empty) (FastTree.node 359 74 FastTree.empty FastTree.empty)) (FastTree.node 362 70 (FastTree.node 361 75 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 370 87 (FastTree.node 367 117 (FastTree.node 365 115 (FastTree.node 364 114 FastTree.empty FastTree.empty) (FastTree.node 366 116 FastTree.empty FastTree.empty)) (FastTree.node 369 86 (FastTree.node 368 85 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 373 118 (FastTree.node 372 89 (FastTree.node 371 88 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 375 120 (FastTree.node 374 119 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_14 : FastTree (Nat) := (FastTree.node 390 21 (FastTree.node 383 128 (FastTree.node 380 125 (FastTree.node 378 123 (FastTree.node 377 122 FastTree.empty FastTree.empty) (FastTree.node 379 124 FastTree.empty FastTree.empty)) (FastTree.node 382 127 (FastTree.node 381 126 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 387 28 (FastTree.node 385 130 (FastTree.node 384 129 FastTree.empty FastTree.empty) (FastTree.node 386 131 FastTree.empty FastTree.empty)) (FastTree.node 389 29 (FastTree.node 388 23 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 397 16 (FastTree.node 394 31 (FastTree.node 392 30 (FastTree.node 391 19 FastTree.empty FastTree.empty) (FastTree.node 393 24 FastTree.empty FastTree.empty)) (FastTree.node 396 17 (FastTree.node 395 32 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 400 14 (FastTree.node 399 15 (FastTree.node 398 18 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 402 25 (FastTree.node 401 33 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_15 : FastTree (Nat) := (FastTree.node 416 7 (FastTree.node 410 37 (FastTree.node 407 36 (FastTree.node 405 20 (FastTree.node 404 22 FastTree.empty FastTree.empty) (FastTree.node 406 35 FastTree.empty FastTree.empty)) (FastTree.node 409 27 (FastTree.node 408 26 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 413 40 (FastTree.node 412 39 (FastTree.node 411 38 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 415 9 (FastTree.node 414 41 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 423 13 (FastTree.node 420 11 (FastTree.node 418 6 (FastTree.node 417 10 FastTree.empty FastTree.empty) (FastTree.node 419 5 FastTree.empty FastTree.empty)) (FastTree.node 422 12 (FastTree.node 421 8 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 426 4 (FastTree.node 425 2 (FastTree.node 424 3 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 428 0 (FastTree.node 427 1 FastTree.empty FastTree.empty) FastTree.empty))))
def rotT9_16 : FastTree (Nat) := (FastTree.node 214 370 (FastTree.node 107 154 (FastTree.node 53 220 (FastTree.node 26 309 rotT9_0 rotT9_1) (FastTree.node 80 329 rotT9_2 rotT9_3)) (FastTree.node 161 190 (FastTree.node 134 340 rotT9_4 rotT9_5) (FastTree.node 188 359 rotT9_6 rotT9_7))) (FastTree.node 322 101 (FastTree.node 268 400 (FastTree.node 241 283 rotT9_8 rotT9_9) (FastTree.node 295 427 rotT9_10 rotT9_11)) (FastTree.node 376 121 (FastTree.node 349 61 rotT9_12 rotT9_13) (FastTree.node 403 34 rotT9_14 rotT9_15))))
def rotT9Root : FastTree (Nat) := rotT9_16
def reflT9_0 : FastTree (Nat) := (FastTree.node 13 13 (FastTree.node 6 103 (FastTree.node 3 173 (FastTree.node 1 131 (FastTree.node 0 428 FastTree.empty FastTree.empty) (FastTree.node 2 338 FastTree.empty FastTree.empty)) (FastTree.node 5 400 (FastTree.node 4 41 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 10 55 (FastTree.node 8 310 (FastTree.node 7 352 FastTree.empty FastTree.empty) (FastTree.node 9 201 FastTree.empty FastTree.empty)) (FastTree.node 12 145 (FastTree.node 11 196 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 20 391 (FastTree.node 17 164 (FastTree.node 15 122 (FastTree.node 14 419 FastTree.empty FastTree.empty) (FastTree.node 16 329 FastTree.empty FastTree.empty)) (FastTree.node 19 405 (FastTree.node 18 32 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 23 362 (FastTree.node 22 94 (FastTree.node 21 108 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 25 360 (FastTree.node 24 315 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_1 : FastTree (Nat) := (FastTree.node 40 136 (FastTree.node 33 224 (FastTree.node 30 220 (FastTree.node 28 226 (FastTree.node 27 301 FastTree.empty FastTree.empty) (FastTree.node 29 65 FastTree.empty FastTree.empty)) (FastTree.node 32 18 (FastTree.node 31 150 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 37 183 (FastTree.node 35 222 (FastTree.node 34 63 FastTree.empty FastTree.empty) (FastTree.node 36 218 FastTree.empty FastTree.empty)) (FastTree.node 39 181 (FastTree.node 38 46 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 47 397 (FastTree.node 44 335 (FastTree.node 42 425 (FastTree.node 41 4 FastTree.empty FastTree.empty) (FastTree.node 43 128 FastTree.empty FastTree.empty)) (FastTree.node 46 38 (FastTree.node 45 170 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 50 307 (FastTree.node 49 349 (FastTree.node 48 100 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 52 52 (FastTree.node 51 198 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_2 : FastTree (Nat) := (FastTree.node 67 393 (FastTree.node 60 331 (FastTree.node 57 416 (FastTree.node 55 10 (FastTree.node 54 142 FastTree.empty FastTree.empty) (FastTree.node 56 421 FastTree.empty FastTree.empty)) (FastTree.node 59 119 (FastTree.node 58 124 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 64 161 (FastTree.node 62 166 (FastTree.node 61 326 FastTree.empty FastTree.empty) (FastTree.node 63 34 FastTree.empty FastTree.empty)) (FastTree.node 66 409 (FastTree.node 65 29 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 74 105 (FastTree.node 71 112 (FastTree.node 69 402 (FastTree.node 68 408 FastTree.empty FastTree.empty) (FastTree.node 70 388 FastTree.empty FastTree.empty)) (FastTree.node 73 111 (FastTree.node 72 96 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 77 319 (FastTree.node 76 372 (FastTree.node 75 91 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 79 345 (FastTree.node 78 369 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_3 : FastTree (Nat) := (FastTree.node 94 22 (FastTree.node 87 355 (FastTree.node 84 368 (FastTree.node 82 318 (FastTree.node 81 371 FastTree.empty FastTree.empty) (FastTree.node 83 370 FastTree.empty FastTree.empty)) (FastTree.node 86 312 (FastTree.node 85 356 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 91 75 (FastTree.node 89 298 (FastTree.node 88 340 FastTree.empty FastTree.empty) (FastTree.node 90 254 FastTree.empty FastTree.empty)) (FastTree.node 93 154 (FastTree.node 92 245 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 101 186 (FastTree.node 98 242 (FastTree.node 96 72 (FastTree.node 95 251 FastTree.empty FastTree.empty) (FastTree.node 97 247 FastTree.empty FastTree.empty)) (FastTree.node 100 48 (FastTree.node 99 187 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 104 253 (FastTree.node 103 6 (FastTree.node 102 138 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 106 244 (FastTree.node 105 74 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_4 : FastTree (Nat) := (FastTree.node 121 147 (FastTree.node 114 243 (FastTree.node 111 73 (FastTree.node 109 252 (FastTree.node 108 21 FastTree.empty FastTree.empty) (FastTree.node 110 250 FastTree.empty FastTree.empty)) (FastTree.node 113 249 (FastTree.node 112 71 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 118 211 (FastTree.node 116 246 (FastTree.node 115 248 FastTree.empty FastTree.empty) (FastTree.node 117 241 FastTree.empty FastTree.empty)) (FastTree.node 120 208 (FastTree.node 119 59 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 128 43 (FastTree.node 125 209 (FastTree.node 123 210 (FastTree.node 122 15 FastTree.empty FastTree.empty) (FastTree.node 124 58 FastTree.empty FastTree.empty)) (FastTree.node 127 177 (FastTree.node 126 207 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 131 1 (FastTree.node 130 133 (FastTree.node 129 176 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 133 130 (FastTree.node 132 427 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_5 : FastTree (Nat) := (FastTree.node 148 328 (FastTree.node 141 200 (FastTree.node 138 102 (FastTree.node 136 40 (FastTree.node 135 172 FastTree.empty FastTree.empty) (FastTree.node 137 399 FastTree.empty FastTree.empty)) (FastTree.node 140 309 (FastTree.node 139 351 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 145 12 (FastTree.node 143 195 (FastTree.node 142 54 FastTree.empty FastTree.empty) (FastTree.node 144 144 FastTree.empty FastTree.empty)) (FastTree.node 147 121 (FastTree.node 146 418 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 155 361 (FastTree.node 152 390 (FastTree.node 150 31 (FastTree.node 149 163 FastTree.empty FastTree.empty) (FastTree.node 151 404 FastTree.empty FastTree.empty)) (FastTree.node 154 93 (FastTree.node 153 107 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 158 342 (FastTree.node 157 359 (FastTree.node 156 314 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 160 225 (FastTree.node 159 300 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_6 : FastTree (Nat) := (FastTree.node 175 424 (FastTree.node 168 217 (FastTree.node 165 223 (FastTree.node 163 149 (FastTree.node 162 219 FastTree.empty FastTree.empty) (FastTree.node 164 17 FastTree.empty FastTree.empty)) (FastTree.node 167 221 (FastTree.node 166 62 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 172 135 (FastTree.node 170 45 (FastTree.node 169 182 FastTree.empty FastTree.empty) (FastTree.node 171 180 FastTree.empty FastTree.empty)) (FastTree.node 174 426 (FastTree.node 173 3 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 182 169 (FastTree.node 179 334 (FastTree.node 177 127 (FastTree.node 176 129 FastTree.empty FastTree.empty) (FastTree.node 178 336 FastTree.empty FastTree.empty)) (FastTree.node 181 39 (FastTree.node 180 171 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 185 396 (FastTree.node 184 398 (FastTree.node 183 37 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 187 99 (FastTree.node 186 101 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_7 : FastTree (Nat) := (FastTree.node 201 9 (FastTree.node 195 143 (FastTree.node 192 199 (FastTree.node 190 348 (FastTree.node 189 308 FastTree.empty FastTree.empty) (FastTree.node 191 306 FastTree.empty FastTree.empty)) (FastTree.node 194 194 (FastTree.node 193 53 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 198 51 (FastTree.node 197 197 (FastTree.node 196 11 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 200 141 (FastTree.node 199 192 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 208 120 (FastTree.node 205 420 (FastTree.node 203 417 (FastTree.node 202 423 FastTree.empty FastTree.empty) (FastTree.node 204 422 FastTree.empty FastTree.empty)) (FastTree.node 207 126 (FastTree.node 206 415 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 211 118 (FastTree.node 210 123 (FastTree.node 209 125 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 213 327 (FastTree.node 212 333 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_8 : FastTree (Nat) := (FastTree.node 228 395 (FastTree.node 221 167 (FastTree.node 218 36 (FastTree.node 216 325 (FastTree.node 215 330 FastTree.empty FastTree.empty) (FastTree.node 217 168 FastTree.empty FastTree.empty)) (FastTree.node 220 30 (FastTree.node 219 162 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 225 160 (FastTree.node 223 165 (FastTree.node 222 35 FastTree.empty FastTree.empty) (FastTree.node 224 33 FastTree.empty FastTree.empty)) (FastTree.node 227 414 (FastTree.node 226 28 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 235 410 (FastTree.node 232 413 (FastTree.node 230 403 (FastTree.node 229 411 FastTree.empty FastTree.empty) (FastTree.node 231 389 FastTree.empty FastTree.empty)) (FastTree.node 234 412 (FastTree.node 233 394 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 238 406 (FastTree.node 237 392 (FastTree.node 236 407 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 240 387 (FastTree.node 239 401 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_9 : FastTree (Nat) := (FastTree.node 255 386 (FastTree.node 248 115 (FastTree.node 245 92 (FastTree.node 243 114 (FastTree.node 242 98 FastTree.empty FastTree.empty) (FastTree.node 244 106 FastTree.empty FastTree.empty)) (FastTree.node 247 97 (FastTree.node 246 116 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 252 109 (FastTree.node 250 110 (FastTree.node 249 113 FastTree.empty FastTree.empty) (FastTree.node 251 95 FastTree.empty FastTree.empty)) (FastTree.node 254 90 (FastTree.node 253 104 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 262 379 (FastTree.node 259 305 (FastTree.node 257 377 (FastTree.node 256 324 FastTree.empty FastTree.empty) (FastTree.node 258 347 FastTree.empty FastTree.empty)) (FastTree.node 261 321 (FastTree.node 260 383 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 265 313 (FastTree.node 264 358 (FastTree.node 263 374 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 267 341 (FastTree.node 266 357 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_10 : FastTree (Nat) := (FastTree.node 282 373 (FastTree.node 275 382 (FastTree.node 272 346 (FastTree.node 270 323 (FastTree.node 269 385 FastTree.empty FastTree.empty) (FastTree.node 271 376 FastTree.empty FastTree.empty)) (FastTree.node 274 384 (FastTree.node 273 304 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 279 375 (FastTree.node 277 320 (FastTree.node 276 322 FastTree.empty FastTree.empty) (FastTree.node 278 381 FastTree.empty FastTree.empty)) (FastTree.node 281 378 (FastTree.node 280 380 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 289 316 (FastTree.node 286 344 (FastTree.node 284 317 (FastTree.node 283 367 FastTree.empty FastTree.empty) (FastTree.node 285 364 FastTree.empty FastTree.empty)) (FastTree.node 288 366 (FastTree.node 287 302 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 292 354 (FastTree.node 291 363 (FastTree.node 290 365 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 294 353 (FastTree.node 293 311 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_11 : FastTree (Nat) := (FastTree.node 309 140 (FastTree.node 302 287 (FastTree.node 299 268 (FastTree.node 297 296 (FastTree.node 296 297 FastTree.empty FastTree.empty) (FastTree.node 298 89 FastTree.empty FastTree.empty)) (FastTree.node 301 27 (FastTree.node 300 159 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 306 191 (FastTree.node 304 273 (FastTree.node 303 80 FastTree.empty FastTree.empty) (FastTree.node 305 259 FastTree.empty FastTree.empty)) (FastTree.node 308 189 (FastTree.node 307 50 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 316 289 (FastTree.node 313 265 (FastTree.node 311 293 (FastTree.node 310 8 FastTree.empty FastTree.empty) (FastTree.node 312 86 FastTree.empty FastTree.empty)) (FastTree.node 315 24 (FastTree.node 314 156 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 319 77 (FastTree.node 318 82 (FastTree.node 317 284 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 321 261 (FastTree.node 320 277 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_12 : FastTree (Nat) := (FastTree.node 336 178 (FastTree.node 329 16 (FastTree.node 326 61 (FastTree.node 324 256 (FastTree.node 323 270 FastTree.empty FastTree.empty) (FastTree.node 325 216 FastTree.empty FastTree.empty)) (FastTree.node 328 148 (FastTree.node 327 213 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 333 212 (FastTree.node 331 60 (FastTree.node 330 215 FastTree.empty FastTree.empty) (FastTree.node 332 214 FastTree.empty FastTree.empty)) (FastTree.node 335 44 (FastTree.node 334 179 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 343 26 (FastTree.node 340 88 (FastTree.node 338 2 (FastTree.node 337 134 FastTree.empty FastTree.empty) (FastTree.node 339 295 FastTree.empty FastTree.empty)) (FastTree.node 342 158 (FastTree.node 341 267 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 346 272 (FastTree.node 345 79 (FastTree.node 344 286 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 348 190 (FastTree.node 347 258 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_13 : FastTree (Nat) := (FastTree.node 363 291 (FastTree.node 356 85 (FastTree.node 353 294 (FastTree.node 351 139 (FastTree.node 350 188 FastTree.empty FastTree.empty) (FastTree.node 352 7 FastTree.empty FastTree.empty)) (FastTree.node 355 87 (FastTree.node 354 292 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 360 25 (FastTree.node 358 264 (FastTree.node 357 266 FastTree.empty FastTree.empty) (FastTree.node 359 157 FastTree.empty FastTree.empty)) (FastTree.node 362 23 (FastTree.node 361 155 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 370 83 (FastTree.node 367 283 (FastTree.node 365 290 (FastTree.node 364 285 FastTree.empty FastTree.empty) (FastTree.node 366 288 FastTree.empty FastTree.empty)) (FastTree.node 369 78 (FastTree.node 368 84 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 373 282 (FastTree.node 372 76 (FastTree.node 371 81 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 375 279 (FastTree.node 374 263 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_14 : FastTree (Nat) := (FastTree.node 390 152 (FastTree.node 383 260 (FastTree.node 380 280 (FastTree.node 378 281 (FastTree.node 377 257 FastTree.empty FastTree.empty) (FastTree.node 379 262 FastTree.empty FastTree.empty)) (FastTree.node 382 275 (FastTree.node 381 278 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 387 240 (FastTree.node 385 269 (FastTree.node 384 274 FastTree.empty FastTree.empty) (FastTree.node 386 255 FastTree.empty FastTree.empty)) (FastTree.node 389 231 (FastTree.node 388 70 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 397 47 (FastTree.node 394 233 (FastTree.node 392 237 (FastTree.node 391 20 FastTree.empty FastTree.empty) (FastTree.node 393 67 FastTree.empty FastTree.empty)) (FastTree.node 396 185 (FastTree.node 395 228 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 400 5 (FastTree.node 399 137 (FastTree.node 398 184 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 402 69 (FastTree.node 401 239 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_15 : FastTree (Nat) := (FastTree.node 416 57 (FastTree.node 410 235 (FastTree.node 407 236 (FastTree.node 405 19 (FastTree.node 404 151 FastTree.empty FastTree.empty) (FastTree.node 406 238 FastTree.empty FastTree.empty)) (FastTree.node 409 66 (FastTree.node 408 68 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 413 232 (FastTree.node 412 234 (FastTree.node 411 229 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 415 206 (FastTree.node 414 227 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 423 202 (FastTree.node 420 205 (FastTree.node 418 146 (FastTree.node 417 203 FastTree.empty FastTree.empty) (FastTree.node 419 14 FastTree.empty FastTree.empty)) (FastTree.node 422 204 (FastTree.node 421 56 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 426 174 (FastTree.node 425 42 (FastTree.node 424 175 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 428 0 (FastTree.node 427 132 FastTree.empty FastTree.empty) FastTree.empty))))
def reflT9_16 : FastTree (Nat) := (FastTree.node 214 332 (FastTree.node 107 153 (FastTree.node 53 193 (FastTree.node 26 343 reflT9_0 reflT9_1) (FastTree.node 80 303 reflT9_2 reflT9_3)) (FastTree.node 161 64 (FastTree.node 134 337 reflT9_4 reflT9_5) (FastTree.node 188 350 reflT9_6 reflT9_7))) (FastTree.node 322 276 (FastTree.node 268 299 (FastTree.node 241 117 reflT9_8 reflT9_9) (FastTree.node 295 339 reflT9_10 reflT9_11)) (FastTree.node 376 271 (FastTree.node 349 49 reflT9_12 reflT9_13) (FastTree.node 403 230 reflT9_14 reflT9_15))))
def reflT9Root : FastTree (Nat) := reflT9_16
def ekrEarBits9 : List Nat := [0, 5, 6, 11, 12, 17, 21, 24, 26]
def ekrTarget9 : Nat := 132
def rotBitMap9 : List Nat := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 17, 18, 19, 20, 1, 21, 22, 23, 2, 24, 25, 3, 26, 4, 5]
def rotInvBitMap9 : List Nat := [11, 16, 20, 23, 25, 26, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24]
def reflBitMap9 : List Nat := [26, 25, 23, 20, 16, 11, 24, 22, 19, 15, 10, 5, 21, 18, 14, 9, 4, 17, 13, 8, 3, 12, 7, 2, 6, 1, 0]
def reflInvBitMap9 : List Nat := [26, 25, 23, 20, 16, 11, 24, 22, 19, 15, 10, 5, 21, 18, 14, 9, 4, 17, 13, 8, 3, 12, 7, 2, 6, 1, 0]
def genPerms9W : List (List Nat) := [
  [
    0xf112a0ff1291ad, 0x12d12c10012b0e3, 0xca0cf0da0d40d9, 0xe40f212f10112e, 0x132103102131130,
    0xc0136135134133, 0xc20b80ba0c10bc, 0xb20b40c40c30bd, 0x1041370ae0b00b5, 0x1051390e50f3138,
    0xdc0d50db13b13a, 0x10613d13c0cb0d0, 0xe60f413f13e107, 0x1421411400e70f5, 0x10a109108144143,
    0x14714614510c10b, 0x14c14b14a149148, 0x15115014f14e14d, 0x990a109b0a0152, 0xa40a309c0a2097,
    0x92093096094095, 0x9809a0a609d0a5, 0xa909f09e0a80a7, 0x8d0ad0ac0ab0aa, 0x8f08908a08e08b,
    0x8608709109008c, 0x10d153084085088, 0x10e1550e80f6154, 0xde0d60dd157156, 0x15910f1580cc0d1,
    0x11015b15a0e90f7, 0x15f15e15d15c111, 0xbb0c60be0c5160, 0xc90c80bf0c70b9, 0xaf0b10b70b30b6,
    0x163113112162161, 0xeb0f90ea0f8164, 0x167115114166165, 0xd70df16a169168, 0xd80e10cd0d20e0
  ],
  [
    0x16c16b0ce0d30e2, 0x11711616f16e16d, 0x17117011a119118, 0xec0fa174173172, 0xfd0ee0fc0ed0fb,
    0x1761750f00fe0ef, 0x17b17a179178177, 0x18017f17e17d17c, 0x11d11c11b182181, 0x12212112011f11e,
    0x127126125124123, 0x186185184183128, 0x18b18a189188187, 0x19018f18e18d18c, 0x195194193192191,
    0x19a199198197196, 0x19f19e19d19c19b, 0x1a41a31a21a11a0, 0x1a91a81a71a61a5, 0x4c05a1ac1ab1aa,
    0x4d05c04204705b, 0x3f03c03e05e05d, 0x6004e05f03803a, 0x4f062061043048, 0x66065064063050,
    0x30034031033067, 0x3703603203502f, 0x2a02b02e02c02d, 0x44049069051068, 0x4006c06b05206a,
    0x6d03903b04103d, 0x7006f05405306e, 0x7104604b04504a, 0x55075074073072, 0x76059058057056,
    0x7b07a079078077, 0x8007f07e07d07c, 0x1701c083082081, 0x1801e01301501d, 0x1201001102001f
  ],
  [
    0x2201902100e00f, 0x1a024023014016, 0x2802702602501b, 0x600a007009029, 0xd00c00800b005,
    0x1004002003, 0x290ad1520831ac, 0xc9136160067190, 0x1a300d0910c4037, 0x1950200a414907a,
    0x13b16a05e06c187, 0x410e212d157168, 0x3f0e00120960dc, 0xb502e0b70da0de, 0x14f0801a9004088,
    0x15d06418d0260aa, 0x8e0c10340c6133, 0x7707c1a01a500a, 0xa10220a614614b, 0x19219818919901d,
    0x6906f060070184, 0x15917113f17405b, 0x17017213e17312f, 0x12a154163138164, 0x1609a0f504b0fe,
    0xbb0f20f70480fb, 0xfd00608a0ba030, 0xfc0150990f404a, 0xf30f90470490fa, 0x3b0d30f10f60f8,
    0x3a0d200f0930d0, 0xb002b0b10cf0d1, 0x1510821ab001085, 0x15f06618f0280ac, 0x900c30360c8135,
    0xa31480791a200c, 0x5d06b18619401f, 0x12c15616713a169, 0x110950db0400e1, 0xb60d90dd03e0df
  ],
  [
    0x1aa0030870b402d, 0x14e15007f0811a8, 0x18e0250a90270ab, 0x13415e06306518c, 0xc20350c713215c,
    0xc00330c500b08f, 0x1a61a11a700908d, 0x7d07807e19f1a4, 0x14c14714d07607b, 0xa20240a814514a,
    0x210a50230a701e, 0x19b18b19e01c0a0, 0x19c18a19d185193, 0x19119618819719a, 0x6a072062075183,
    0x7107306107405c, 0x5a06806d05f06e, 0x13115b179144182, 0x16617617b14117f, 0x18112b155165139,
    0x18013015a178143, 0x17717d14014217e, 0x13d16f17517a17c, 0x13c16e12e15816c, 0x16113716216b16d,
    0x10c059128129153, 0x11105011f01b09f, 0x8c0bd0320bf103, 0x9c109056125008, 0x4d05211c121018,
    0x10010e114105115, 0x100940d503d0d8, 0xb30d40d603c0d7, 0x1270020860b202c, 0x11e01a09e10b058,
    0x310be10211004f, 0x12412600708b0bc, 0x9d10810a055057, 0x11d12301709b019, 0x4e05411b120122
  ],
  [
    0x10711a04c051053, 0x10611910110f117, 0x112104113116118, 0xe70460f00ff10d, 0xe90430ed014098,
    0x890b802f0b90e4, 0x970e60450ef005, 0x420440ec0ee013, 0xe30e80ea0e50eb, 0xe0920cb0390ce,
    0xaf0ca0cc0380cd, 0x840ae02a
  ]
]
def ekrSpec9_0 : List Nat × Nat × List Nat := ([
    0xc804a452064a452, 0x81928048000e828, 0x32452064a452914, 0x5540f82520ca, 0x400000000007ffe, 0x190094000000402,
    0x903050090001d05, 0x122, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 111, [
    0x11000000000000, 0x11000001000, 0x0, 0x0, 0x0, 0x22008a40c9088,
    0x2200000200, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_1 : List Nat × Nat × List Nat := ([
    0xc804a452064a452, 0x81928048000e828, 0x32452064a452914, 0x5540f82520ca, 0x400000000007ffe, 0x190094000000402,
    0x903250090001d05, 0x122, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 112, [
    0x11000000000000, 0x11000001000, 0x0, 0x0, 0x0, 0x22008a40c9088,
    0x2200000200, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_2 : List Nat × Nat × List Nat := ([
    0xc804a452004a452, 0x81828008000e828, 0x32452004a452914, 0x5540f82520ca, 0x400000000007ffe, 0x180014000000002,
    0x1d00, 0x120, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 91, [
    0x11000000600000, 0x1011400001000, 0x600000000, 0x0, 0x0, 0x122008a40c9488,
    0x903252290000205, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_3 : List Nat × Nat × List Nat := ([
    0xc804a452004a452, 0x81828008000e828, 0x32452004a452914, 0x5540f82520ca, 0x400000000007ffe, 0x180094000000002,
    0x1d00, 0x120, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 92, [
    0x11000000600000, 0x1011400001000, 0x600000000, 0x0, 0x0, 0x122008a40c9488,
    0x903252290000205, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_4 : List Nat × Nat × List Nat := ([
    0xc804a400000a452, 0xe800, 0x32400000a452900, 0x5540f82520ca, 0x400000000007fde, 0x180014000000000,
    0x1d00, 0x120, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 71, [
    0x11000520640000, 0x819291480001028, 0x520640000014, 0x0, 0x0, 0x122808a40c948a,
    0x903252290000205, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_5 : List Nat × Nat × List Nat := ([
    0xc804a400000a452, 0xe800, 0x32400000a452900, 0x5540f82520ca, 0x400000000007ffe, 0x180014000000000,
    0x1d00, 0x120, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 72, [
    0x11000520640000, 0x819291480001028, 0x520640000014, 0x0, 0x0, 0x122808a40c948a,
    0x903252290000205, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_6 : List Nat × Nat × List Nat := ([
    0x804a4000002412, 0x0, 0x324000002412900, 0x5540f825200a, 0x400000000007f4a, 0x180010000000000,
    0x100, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 51, [
    0xc11000520648040, 0x81929148000f828, 0x520648040014, 0xc0, 0xb4, 0x122848a40c948a,
    0x903252290001a05, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_7 : List Nat × Nat × List Nat := ([
    0x804a4000002412, 0x0, 0x324000002412900, 0x5540f825200a, 0x400000000007f4a, 0x180010000000000,
    0x500, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 52, [
    0xc11000520648040, 0x81929148000f828, 0x520648040014, 0xc0, 0xb4, 0x122848a40c948a,
    0x903252290001a05, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_8 : List Nat × Nat × List Nat := ([
    0x20000002012, 0x0, 0x320000002012000, 0x5440e821000a, 0x7742, 0x0,
    0x0, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 31, [
    0xc91484520648440, 0x81929148000f828, 0x4520648440114, 0x100100420c0, 0x4000000000008bc, 0x1922948a40c948a,
    0x903252290001f05, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_9 : List Nat × Nat × List Nat := ([
    0x20000002012, 0x0, 0x320000002012800, 0x5440e821000a, 0x7742, 0x0,
    0x0, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 32, [
    0xc91484520648440, 0x81929148000f828, 0x4520648440114, 0x100100420c0, 0x4000000000008bc, 0x1922948a40c948a,
    0x903252290001f05, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_10 : List Nat × Nat × List Nat := ([
    0x2, 0x0, 0x300000000002000, 0xe8000000, 0x42, 0x0,
    0x0, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 11, [
    0xc914a452064a450, 0x81929148000f828, 0x2452064a450914, 0x7fe0102520cf, 0x400000000007ebc, 0x1922948a40c948a,
    0x903252290001f05, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_11 : List Nat × Nat × List Nat := ([
    0x2, 0x0, 0x300000000002000, 0xe8000000, 0x142, 0x0,
    0x0, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 12, [
    0xc914a452064a450, 0x81929148000f828, 0x2452064a450914, 0x7fe0102520ce, 0x400000000007ebc, 0x1922948a40c948a,
    0x903252290001f05, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_12 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0xe00000000000000, 0xffddff743d30f77,
    0xfffdfddfffffdff, 0x1ff, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 111, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x22008bc2cf088,
    0x2200000200, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_13 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0xe00000000000000, 0xffddff743d30f77,
    0xfffffddfffffdff, 0x1ff, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 112, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x22008bc2cf088,
    0x2200000200, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_14 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0xe00000000000000, 0xffd1ff743d30f47,
    0x2fcca052ffffdff, 0x1fd, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 91, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2e008bc2cf0b8,
    0xd0335f2d0000200, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_15 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0xe00000000000000, 0xffd1ff743d30f47,
    0x2fcca0d2ffffdff, 0x1fd, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 92, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2e008bc2cf0b8,
    0xd0335f2d0000200, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_16 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0xe00000000000000, 0x7e013f743d30804,
    0x2fcc2010ffdfdf8, 0x1fd, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 71, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x81fec08bc2cf7fb,
    0xd033dfef0000207, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_17 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0xe00000000000000, 0x7e013f743d30804,
    0x2fcc2010ffffdf8, 0x1fd, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 72, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x81fec08bc2cf7fb,
    0xd033dfef0000207, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_18 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x600000000000000, 0x1e001b742000800,
    0xf4c2000ff4bdf8, 0x1dd, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 51, [
    0x0, 0x0, 0x0, 0x0, 0x800000000000000, 0xe1ffe08bdfff7ff,
    0xf0b3dfff00b4207, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_19 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x600000000000000, 0x1e001f742000800,
    0xf4c2000ff4bdf8, 0x1dd, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 52, [
    0x0, 0x0, 0x0, 0x0, 0x800000000000000, 0xe1ffe08bdfff7ff,
    0xf0b3dfff00b4207, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_20 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x200000000000000, 0x60008000000000,
    0xf4c2000f7420e8, 0x15d, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 31, [
    0x0, 0x0, 0x0, 0x0, 0xc00000000000000, 0xf9fff7fffffffff,
    0xf0b3dfff08bdf17, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_21 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x200000000000000, 0x60008000000000,
    0xf4c2000f7420e8, 0x1dd, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 32, [
    0x0, 0x0, 0x0, 0x0, 0xc00000000000000, 0xf9fff7fffffffff,
    0xf0b3dfff08bdf17, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_22 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x200000000000000, 0x60008000000000,
    0x420e8, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 11, [
    0x0, 0x0, 0x0, 0x0, 0xc00000000004f00, 0xf9fff7fffffffff,
    0xfffffffffebdf17, 0xff, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_23 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x200000000000000, 0x60008000000000,
    0x1420e8, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 12, [
    0x0, 0x0, 0x0, 0x0, 0xc00000000004e00, 0xf9fff7fffffffff,
    0xfffffffffebdf17, 0xff, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_24 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0xcf96bfff066be5a, 0xfffffffc000f83c, 0x33fff066be5afff, 0x7fe0783ff0cf, 0xe00000000007ffc, 0xfffffffffffffff,
    0xfffffffffffffff, 0xff, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_25 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x100, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0xcf96bfff066be5a, 0xfffffffc000f83c, 0x33fff066be5afff, 0x7fe0f83ff0cf, 0xe00000000007ffe, 0xfffffffffffffff,
    0xfffffffffffffff, 0xff, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_26 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x80, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0xfc73fff9073f1c, 0xfffffffa452003f, 0xc3ffe9073f1cfff, 0x5fff003dfa0f, 0xc22903252290000, 0xfffffffffffffff,
    0xfffffffffffffff, 0x7f, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_27 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x40, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0xfe33ffed033f8c, 0xfffefffb45a0017, 0xc3fded033f8c7ff, 0x2bf0035ef05, 0xc22d0335a2d0000, 0xfffff7fffffffff,
    0xffffffff3ffffff, 0x3f, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_28 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x10, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0xff81ffee503fe0, 0xbfdefffb91c9480, 0x3f5ee503de07ff, 0x22900000025eff0, 0xc08e0839c8e08a4, 0xfdfff7fffffffff,
    0xfbffffff3ffdfff, 0x2f, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_29 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x8, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x6e31ffef831984, 0x9f9efffbe5a0017, 0xc1e5ef83198c7ff, 0x9f0000cf05, 0xc22d0335f2d0000, 0xf9fff7fffffffff,
    0xf3ffffff3ffdf7f, 0x27, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_30 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x4, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x3f81ffefd00de0, 0x9d9efffbf1c9480, 0x1c5efd00de07ff, 0x229000000046ff0, 0xc20e0839f8e08a4, 0xf9fff7fffffffff,
    0xf3ffffff3ffdf77, 0x23, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_31 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x1, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x1b81dfeff804e0, 0x959efffbf8cd680, 0x145eff804e07bf, 0xa2d0000000425f0, 0xc2062819fc608b4, 0xf9fff7fffffffff,
    0xf3bfffff3dfdf57, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_32 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x20000000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x3f80ce4fd005e0, 0x859efffbfff9480, 0x444fd00de073f, 0x229000000046ff0, 0xc22f0839f8e08a4, 0xf9fff7fffffffff,
    0xf1b7ffff39fdf17, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_33 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x10000000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x1b80466ff804e0, 0x859efffbfffd680, 0x446ff804e0537, 0xa2d0000000425f0, 0xc22f0819fc608b4, 0xf9fff7fffffffff,
    0xf0b3ffff29bdf17, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_34 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x20000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0xf000001e1afc000, 0x859efffbfffffff, 0x1e1afc000517, 0xa06119a10800000, 0xc22f0b003700818, 0xf9fff7fffffffff,
    0xf0b3dfff28bdf17, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def ekrSpec9_35 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x20, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0xcfbc845e67484e0, 0x859efff990cfca8, 0x45e67484e0117, 0x2290100100425f0, 0xc0060818c8608bc, 0xf9fff7fffffffff,
    0xf0b3dfff08bdf17, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def subSpecT9_0 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 4 ekrSpec9_4 (FastTree.node 2 ekrSpec9_2 (FastTree.node 1 ekrSpec9_1 (FastTree.node 0 ekrSpec9_0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 3 ekrSpec9_3 FastTree.empty FastTree.empty)) (FastTree.node 7 ekrSpec9_7 (FastTree.node 6 ekrSpec9_6 (FastTree.node 5 ekrSpec9_5 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 8 ekrSpec9_8 FastTree.empty FastTree.empty)))
def subSpecT9_1 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 14 ekrSpec9_14 (FastTree.node 12 ekrSpec9_12 (FastTree.node 11 ekrSpec9_11 (FastTree.node 10 ekrSpec9_10 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 13 ekrSpec9_13 FastTree.empty FastTree.empty)) (FastTree.node 16 ekrSpec9_16 (FastTree.node 15 ekrSpec9_15 FastTree.empty FastTree.empty) (FastTree.node 17 ekrSpec9_17 FastTree.empty FastTree.empty)))
def subSpecT9_2 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 23 ekrSpec9_23 (FastTree.node 21 ekrSpec9_21 (FastTree.node 20 ekrSpec9_20 (FastTree.node 19 ekrSpec9_19 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 22 ekrSpec9_22 FastTree.empty FastTree.empty)) (FastTree.node 25 ekrSpec9_25 (FastTree.node 24 ekrSpec9_24 FastTree.empty FastTree.empty) (FastTree.node 26 ekrSpec9_26 FastTree.empty FastTree.empty)))
def subSpecT9_3 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 32 ekrSpec9_32 (FastTree.node 30 ekrSpec9_30 (FastTree.node 29 ekrSpec9_29 (FastTree.node 28 ekrSpec9_28 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 31 ekrSpec9_31 FastTree.empty FastTree.empty)) (FastTree.node 34 ekrSpec9_34 (FastTree.node 33 ekrSpec9_33 FastTree.empty FastTree.empty) (FastTree.node 35 ekrSpec9_35 FastTree.empty FastTree.empty)))
def subSpecT9Root : FastTree (List Nat × Nat × List Nat) := (FastTree.node 18 ekrSpec9_18 (FastTree.node 9 ekrSpec9_9 subSpecT9_0 subSpecT9_1) (FastTree.node 27 ekrSpec9_27 subSpecT9_2 subSpecT9_3))
def subTree9W_0 : List (List Nat) := [
  [0x14006]
]
def subTree9W_1 : List (List Nat) := [
  [
    0x12006000013006, 0x6000011006000, 0xf006000010, 0xd00600000e006, 0x600000c006000,
    0xa00600000b, 0x8006000009006, 0x6000007006000, 0x5006000006, 0x3006000004006,
    0x6000002006000, 0x6000001, 0x718d00701a002, 0x14b007149007189, 0x715d007146007,
    0x13f00713b007133, 0x715900713e007, 0x6000706400712f, 0x7030007048007, 0x13800717100714f,
    0x34007
  ]
]
def subTree9W_2 : List (List Nat) := [
  [0x28006]
]
def subTree9W_3 : List (List Nat) := [
  [
    0x26006000027006, 0x6000025006000, 0x23006000024, 0x21006000022006, 0x6000020006000,
    0x1e00600001f, 0x1c00600001d006, 0x600001b006000, 0x1900600001a, 0x17006000018006,
    0x6000016006000, 0x5000005000015, 0x187007195007001, 0x705e00706c007, 0x1600709900709a,
    0x71a3007015007, 0x1900071a00071a5, 0x7198007199007, 0x160007184007192, 0x716a007136007,
    0x168
  ]
]
def subTree9W_4 : List (List Nat) := [
  [0x3c006]
]
def subTree9W_5 : List (List Nat) := [
  [
    0x3a00600003b006, 0x6000039006000, 0x37006000038, 0x35006000036006, 0x6000034006000,
    0x32006000033, 0x30006000031006, 0x600002f006000, 0x2d00600002e, 0x2b00600002c006,
    0x600002a006000, 0x5002005000029, 0x12d007157007003, 0x707c00707a007, 0x70007067007077,
    0x706900706f007, 0xa60070a400705b, 0x70200070a1007, 0x4100701d007022, 0x709600703f007,
    0x12
  ]
]
def subTree9W_6 : List (List Nat) := [
  [0x50006]
]
def subTree9W_7 : List (List Nat) := [
  [
    0x4e00600004f006, 0x600004d006000, 0x4b00600004c, 0x4900600004a006, 0x6000048006000,
    0x46006000047, 0x44006000045006, 0x6000043006000, 0x41006000042, 0x3f006000040006,
    0x600003e006000, 0x500400500003d, 0xf40070f5007005, 0x70f20070f7007, 0x4900704a00704b,
    0x70bb007047007, 0x600708a0070ba, 0x703a00703b007, 0x1a900700f007093, 0x7174007152007,
    0x173
  ]
]
def subTree9W_8 : List (List Nat) := [
  [0x64006]
]
def subTree9W_9 : List (List Nat) := [
  [
    0x62006000063006, 0x6000061006000, 0x5f006000060, 0x5d00600005e006, 0x600005c006000,
    0x5a00600005b, 0x58006000059006, 0x6000057006000, 0x55006000056, 0x53006000054006,
    0x6000052006000, 0x5006005000051, 0x170007172007007, 0x7163007164007, 0x8000712a007154,
    0x70260070aa007, 0x370070c10070c6, 0x700a00708e007, 0xfb00702e0070dc, 0x70d00070f3007,
    0x2b
  ]
]
def subTree9W_10 : List (List Nat) := [
  [0x60002007078006, 0x20d90640020b4, 0x18d0db00213f0b6, 0xdf0021460dd002, 0x1890e100214b]
]
def subTree9W_11 : List (List Nat) := [
  [
    0x64002006077006, 0x213f0b60020d9, 0x1460dd00218d0db, 0xe100214b0df002, 0x2005076006189,
    0x18d0db0020d9064, 0xdf0021460dd002, 0x61890e100214b, 0x1460dd002003075, 0xe100214b0df002,
    0x200207400618d, 0x18d0e100214b0df, 0xe1002001073006, 0x600007200618d, 0x70006000071,
    0x6e00600006f006, 0x600006d006000, 0x6b00600006c, 0x6900600006a006, 0x6000068006000,
    0x66006000067, 0x8005000065006, 0x7083007009005, 0xc90070290070ad, 0x70910070c4007,
    0xe00070e200700d, 0x70da0070de007, 0x880070b50070b7, 0x70fe007004007, 0xfa0070fc0070fd,
    0xf9007
  ]
]
def subTree9W_12 : List (List Nat) := [
  [0x14006]
]
def subTree9W_13 : List (List Nat) := [
  [
    0x12006000013006, 0x6000011006000, 0xf006000010, 0xd00600000e006, 0x600000c006000,
    0xa00600000b, 0x8006000009006, 0x6000007006000, 0x5006000006, 0x3006000004006,
    0x6000002006000, 0x6000001, 0x718d00700b002, 0x148007149007189, 0x714600714b007,
    0x13b00713300715d, 0x713f00713a007, 0x12f00715900713e, 0x7139007141007, 0x17100714700714f,
    0x138007
  ]
]
def subTree9W_14 : List (List Nat) := [
  [0x28006]
]
def subTree9W_15 : List (List Nat) := [
  [
    0x26006000027006, 0x6000025006000, 0x23006000024, 0x21006000022006, 0x6000020006000,
    0x1e00600001f, 0x1c00600001d006, 0x600001b006000, 0x1900600001a, 0x17006000018006,
    0x6000016006000, 0x500c005000015, 0x19400719500700d, 0x7186007187007, 0x13100715a00715b,
    0x71a3007130007, 0x1a00071a50071a2, 0x718f007190007, 0x19900718c00718e, 0x7192007198007,
    0x184
  ]
]
def subTree9W_16 : List (List Nat) := [
  [0x3c006]
]
def subTree9W_17 : List (List Nat) := [
  [
    0x3a00600003b006, 0x6000039006000, 0x37006000038, 0x35006000036006, 0x6000034006000,
    0x32006000033, 0x30006000031006, 0x600002f006000, 0x2d00600002e, 0x2b00600002c006,
    0x600002a006000, 0x500e005000029, 0x18a00718b00700f, 0x7185007193007, 0x15e00715f007160,
    0x713600715c007, 0x132007134007135, 0x716900716a007, 0x157007167007168, 0x712d007156007,
    0x12c
  ]
]
def subTree9W_18 : List (List Nat) := [
  [0x50006]
]
def subTree9W_19 : List (List Nat) := [
  [
    0x4e00600004f006, 0x600004d006000, 0x4b00600004c, 0x4900600004a006, 0x6000048006000,
    0x46006000047, 0x44006000045006, 0x6000043006000, 0x41006000042, 0x3f006000040006,
    0x600003e006000, 0x501000500003d, 0x178007179007011, 0x717600717b007, 0x142007143007144,
    0x7166007140007, 0x12b007155007165, 0x713c00713d007, 0x1a900712e007158, 0x719b0071a1007,
    0x188
  ]
]
def subTree9W_20 : List (List Nat) := [
  [0x64006]
]
def subTree9W_21 : List (List Nat) := [
  [
    0x62006000063006, 0x6000061006000, 0x5f006000060, 0x5d00600005e006, 0x600005c006000,
    0x5a00600005b, 0x58006000059006, 0x6000057006000, 0x55006000056, 0x53006000054006,
    0x6000052006000, 0x5012005000051, 0x151007152007013, 0x714e007150007, 0x14a00714c00714d,
    0x7174007145007, 0x170007172007173, 0x7163007164007, 0x17f00712a007154, 0x716c007177007,
    0x137
  ]
]
def subTree9W_22 : List (List Nat) := [
  [0xf8002005078006, 0x215b0f9002147, 0x1480fb0021410fa, 0x13a0fe002]
]
def subTree9W_23 : List (List Nat) := [
  [
    0xf9002004077006, 0x21410fa00215b, 0x13a0fe0021480fb, 0xfa002003076006, 0x21480fb002141,
    0x107500613a0fe, 0x740061480fe002, 0x61480fe002001, 0x1480fe002001073, 0x71006000072006,
    0x6000070006000, 0x6e00600006f, 0x6c00600006d006, 0x600006b006000, 0x6900600006a,
    0x67006000068006, 0x6000066006000, 0x5014005000065, 0x1aa0071ab007015, 0x71a70071a8007,
    0x19f0071a40071a6, 0x719d00719e007, 0x19700719a00719c, 0x7191007196007, 0x181007182007183,
    0x717e007180007, 0x17d
  ]
]
def subTree9W_24P0 : List (List Nat) := [
  [
    0x3002082082006, 0x217500400216f, 0xf600900312b006, 0x1450df00a00317c, 0x316c0d000b003,
    0xd0021770f300c, 0x212e00f00219c, 0x1780120021a5011, 0x1600215a015002, 0x1830d901c0031a2,
    0x218a0c301d003, 0x18901f00219001e, 0x2100318b020002, 0x1930220021910da, 0x2400212a023002,
    0x1730dd025003154, 0x31370b6026003, 0x280021880dc027, 0x219d029002174, 0xa902d00314e02b,
    0x215002e002198, 0x1a3033002139030, 0x35003147034002, 0x1a00360021950a5, 0x3a00214d037002,
    0x13d0c703b00313c, 0x3f00213803e002, 0x214f040002144, 0x142047002179041, 0x49003141048002,
    0x12c04a0021430c8, 0x5a00215604b002, 0x213205b00214a, 0x14605d00212f05c, 0x5f00313105e002,
    0x13a06000216a0a8, 0x6200213e061002, 0x213b063002133, 0x149065002148064, 0x6700313f066002
  ],
  [
    0xc906800317b0a7, 0x213406900214c, 0x14b06b00215906a, 0x6d00315b06c002, 0x8f06e00315508a,
    0x15c08706f003164, 0x71003135070002, 0x1360720021650ba, 0x2170090073003, 0x93075003152074,
    0x1760f2076003158, 0x7800215e077002, 0x215d079002160, 0xc207b00313007a, 0x215f07c002172,
    0x15707e00212d07d, 0x21670f407f003, 0x16808100217f080, 0x21400f7082003, 0x153085002182083,
    0x8d00317a088002, 0x19f08e00217e0fa, 0x950021a4091002, 0x2185096002171, 0x19409a002186099,
    0xa10021630a0002, 0x21870a200218c, 0x18e0a400218d0a3, 0xaa00218f0a6002, 0x21840ab00219b,
    0x19e0ad0021920ac, 0xb10021610b0002, 0x17d0f90b4003162, 0xb70021800b5002, 0x31660bb002181,
    0xc10021960f80c0, 0x21a60c40021a7, 0x1a10c600219a0c5, 0xd100216b0cf002, 0x216e0d200216d
  ],
  [
    0x1970de0021990db, 0xe10021a80e0002, 0x21aa0e20021a9, 0x1510fb0021690f5, 0x810061ab0fe002,
    0x2155085002047, 0x165088002158087, 0x8d00218508a002, 0x215608e002168, 0x19909000216a08f,
    0x9300217b091002, 0x218909500218a, 0x18609900218e096, 0xa000219409a002, 0x215a0a1002184,
    0x18d0a300215d0a2, 0xa500215b0a4002, 0x218f0a6002192, 0x1900a80021980a7, 0xaa0021870a9002,
    0x21950ab002169, 0x1790ad0021710ac, 0xb100217f0b0002, 0x21880b400219b, 0x14f0b60021660b5,
    0xba0021430b7002, 0x213a0bb002193, 0x1670c10021a00c0, 0xc30021a30c2002, 0x21780c40021a5,
    0x1410c60021460c5, 0xc80021490c7002, 0x21470c900214b, 0x15c0d00021a10cf, 0xd200213c0d1002,
    0x21a90d900213d, 0x1590db0021760da, 0xdd00215e0dc002, 0x21440de00213e, 0x1300e000213f0df
  ],
  [
    0xe20021330e1002, 0x218b0f2002131, 0x18c0f400215f0f3, 0xf60021a20f5002, 0x21480f7002140,
    0x1320f90021420f8, 0xfb0021340fa002, 0x61350fe002139, 0x1670b000202b080, 0xb40021690b1002,
    0x21850b50021a0, 0x17b0b700213e0b6, 0xbb00218f0ba002, 0x21950c000213a, 0x1710c200218b0c1,
    0xc40021890c3002, 0x21460c500218a, 0x1490c70021410c6, 0xc900214b0c8002, 0x21790cf002147,
    0x1430d100218e0d0, 0xd90021320d2002, 0x218c0da0021a5, 0x15b0dc00218d0db, 0xde00213f0dd002,
    0x21330df002193, 0x15d0e10021300e0, 0xf20021310e2002, 0x215a0f30021a2, 0x1940f50021860f4,
    0xf70021440f6002, 0x21340f8002148, 0x1350fa00215e0f9, 0xfe0021390fb002, 0x202207f00615f,
    0x13e0b60021690b1, 0xbb00217b0b7002, 0x21460c500213a, 0x1490c70021410c6, 0xc900214b0c8002
  ],
  [
    0x218a0cf002147, 0x1430d100218f0d0, 0xd90021320d2002, 0x218e0da002171, 0x15b0dc00218d0db,
    0xde00213f0dd002, 0x21330df002193, 0x1890e10021300e0, 0xf20021310e2002, 0x215a0f30021a2,
    0x1940f50021860f4, 0xf70021440f6002, 0x21340f8002148, 0x1350fa00218c0f9, 0xfe0021390fb002,
    0x201907e00618b, 0x18f0d000218b0cf, 0xd200217b0d1002, 0x21710d9002134, 0x18d0db00218e0da,
    0xdd00215b0dc002, 0x21470de002146, 0x1410e000214b0df, 0xe20021890e1002, 0x21a20f2002131,
    0x1860f400215a0f3, 0xf60021940f5002, 0x21480f7002193, 0x18c0f90021350f8, 0xfb0021300fa002,
    0x61390fe00213a, 0x17b0d100201307d, 0xdd0021340d2002, 0x21470de002146, 0x1410e000214b0df,
    0xe200218d0e1002, 0x21a20f200215a, 0x1860f400215b0f3, 0xf60021940f5002, 0x21480f7002193
  ],
  [
    0x1300f90021350f8, 0xfb0021310fa002, 0x61390fe00213a, 0x1350d200201007c, 0xe000214b0df002,
    0x218d0e1002141, 0x1a20f200215a0e2, 0xf400215b0f3002, 0x21940f5002186, 0x1480f70021930f6,
    0xf90021300f8002, 0x21470fa002131, 0x1390fe00213a0fb, 0xe100200d07b006, 0x215a0e200218d,
    0x15b0f30021a20f2, 0xf50021860f4002, 0x21930f6002194, 0x1470f80021480f7, 0xfa0021310f9002,
    0x213a0fb002139, 0xb07a0061410fe, 0xf30021a20f2002, 0x21860f400215b, 0x1930f60021940f5,
    0xf80021480f7002, 0x215a0f9002147, 0x13a0fb0021390fa, 0x790061410fe002, 0x21940f6002007,
    0x1470f80021480f7, 0xfa00215b0f9002, 0x213a0fb002139, 0x50160051410fe, 0x17a00717c007017,
    0x716f007175007, 0x16b00716d00716e, 0x7161007162007, 0x81006129007153, 0x21a9003002045
  ]
]
def subTree9W_24P1 : List (List Nat) := [
  [
    0x16400b002163009, 0x1100217400c002, 0x20c7015002171, 0x17001c0020c8016, 0x1e0030b401d002,
    0x18901f0021870c0, 0x22002172021002, 0x21730230020e1, 0xdd0250030ba024, 0x2198027002192,
    0x1a002d002199028, 0x330020ac030002, 0x30a80340021a3, 0x360021950a5035, 0x213803e0021a5,
    0xdb04800214f040, 0x5b0020f405a002, 0x212f05c0020d9, 0xa905e00214605d, 0x6000209905f002,
    0x213e0610020a2, 0x13b063002133062, 0x65002095064002, 0x313f066002149, 0x690020b60a6068,
    0x215906a00208d, 0xab06c00214b06b, 0x6e0020bb06d002, 0x208f06f002093, 0xf2071002090070,
    0x73002160072002, 0xdf0a1074003096, 0x760030a4075002, 0xc20770020f7087, 0x7900209a078002,
    0x20c507a00215d, 0xc307c00212d07b, 0x7e00215707d002, 0x216807f002136, 0xf508200216a081
  ],
  [
    0xa30021840a0002, 0x71900a700218d, 0x204b081006001, 0x12f01100217c006, 0x15002180012002,
    0x21a201600212e, 0x18301d00212d01c, 0x1f00219001e002, 0x219c020002189, 0x19b022002192021,
    0x3000216d026002, 0x2147034002139, 0x17d03b00216f03a, 0x400021a103f002, 0x21a404100213f,
    0x14104800219a047, 0x4a002129049002, 0x213704b002153, 0x13c05b00214605a, 0x5f00214005e002,
    0x213a060002149, 0x17b067002148064, 0x69002157068002, 0x213306a00214a, 0x14206c00214b06b,
    0x6e00216806d002, 0x216106f00216a, 0x136071002166070, 0x7300214f072002, 0x2160076002138,
    0x171078002177077, 0x7a00215d079002, 0x213b07b00213d, 0x17a08000216907c, 0x9300217e08a002,
    0x215909500216b, 0x158099002197096, 0xa000219409a002, 0x216c0a1002184, 0x18d0a30021870a2
  ],
  [
    0xa50021880a4002, 0x21930a6002195, 0x1910ba00216e0aa, 0xc60021960bb002, 0x21a50db002162,
    0x19f0f20021990e1, 0xf50021750f4002, 0x71450f700217f, 0x204b0810060fd, 0x12900f00217c006,
    0x1200212f011002, 0x218501500217d, 0x17001c0021a2016, 0x1e00216c01d002, 0x218901f002190,
    0x19b02200212e020, 0x30002162026002, 0x2147034002139, 0x16f03b00216e03a, 0x3f00213e03e002,
    0x213f0400021a1, 0x19a047002197041, 0x49002141048002, 0x216104a002153, 0x12d05a00213704b,
    0x5c00213c05b002, 0x214605d002149, 0x13b05f00214005e, 0x6400213a060002, 0x217b067002148,
    0x158069002157068, 0x6b00213306a002, 0x213d06c00214b, 0x13806e00216806d, 0x7000216506f002,
    0x2136071002166, 0x16007600214f072, 0x78002167077002, 0x215d079002171, 0x16907c00217607a
  ],
  [
    0x8a00217a080002, 0x216b09300217e, 0x183096002159095, 0x9a002186099002, 0x21840a0002194,
    0x1870a20021770a1, 0xa400218d0a3002, 0x21930a6002188, 0x1910ba00216d0aa, 0xdb0021960bb002,
    0x21a00df0021a5, 0x19f0f20021990e1, 0xf50021750f4002, 0x71450f700217f, 0xfc
  ]
]
def subTree9W_24 : List (List Nat) := concatLists [subTree9W_24P0, subTree9W_24P1]
def subTree9W_25 : List (List Nat) := [
  [
    0x4a081006018005, 0xf002145006002, 0x213d01200216f, 0x15e016002130015, 0x2000212b01d002,
    0x2166022002143, 0x139030002162026, 0x37002147034002, 0x214a03a002129, 0x14003f00214c03b,
    0x47002142041002, 0x214104800213c, 0x12e04a00214e049, 0x5b00215004b002, 0x213105e00212c,
    0x14806400213a060, 0x69002144067002, 0x15b0a506c003156, 0x7000213206f002, 0x2134077002169,
    0x13507c00215c07a, 0x87002137080002, 0x216d08a002173, 0x15308e00216a08d, 0x9000219208f002,
    0x216c093002199, 0x158096002189095, 0x9a00215a099002, 0x21840a000215f, 0x15d0a20021550a1,
    0xa400218d0a3002, 0x21670a6002165, 0x1900a80021980a7, 0xaa0021870a9002, 0x21950ab00216b,
    0x1740b40021710ac, 0xba00214f0b6002, 0x214d0bb00216e, 0x1610c10021a00c0, 0xc30021a30c2002
  ],
  [
    0x21460c50021a5, 0x14b0c80021490c7, 0xdb0021a90d9002, 0x213e0dd002159, 0x1330e100213f0df,
    0xf10071510f7002, 0x3003049081006, 0x17e0060021450f7, 0x1200212f011002, 0x2185015002129,
    0x12d01c0021a2016, 0x216b0b401d003, 0x18901f00219001e, 0x22002175020002, 0x216d026002166,
    0x13903000213802d, 0x3a002147034002, 0x213e03e00217c, 0x13f0400021a103f, 0x47002153041002,
    0x214104800219f, 0x13704b00208704a, 0x5b00213b05a002, 0x214905c00213c, 0x14005e00214605d,
    0x6400213a060002, 0x217b067002148, 0x12b069002157068, 0x6b00213306a002, 0x215506c00214b,
    0x12c06f00216806d, 0x71002156070002, 0x214f072002136, 0x167077002160076, 0x79002171078002,
    0x217607a00215d, 0x17a08000216907c, 0x9500219108a002, 0x2161096002159, 0x19409a002186099
  ],
  [
    0xa10021840a0002, 0x21870a2002183, 0x1650a400218d0a3, 0xaa0021930a6002, 0x20f40b600216e,
    0x19a0bb0021960ba, 0xd90021620c6002, 0x21a50db002192, 0x1a00df0021980dd, 0xf20021990e1002,
    0x619b0f500217f, 0x1a000300201f080, 0x1500212f011002, 0x20b60160020b4, 0x18701e00219001c,
    0x2d00218901f002, 0x20e1030002138, 0x13e03e0020d9034, 0x4800213f040002, 0x213b05a0020a0,
    0x14605d00214905c, 0x640020db060002, 0xdd09a0680030a2, 0x6b00213306a002, 0x216806d00214b,
    0x14f072002136071, 0x78002160076002, 0x215d079002171, 0x1590950021a5087, 0xa30020df099002,
    0x201307f00618d, 0x1330110021a0003, 0x212f0df01c003, 0x18901f00213f01e, 0x3000213e02d002,
    0x214603e0020d9, 0xe104800214b040, 0x640020a0060002, 0x21a50870020db, 0x1590a200215d095
  ],
  [
    0xb400218d0a3002, 0x21380b6002171, 0x1107e00614f0dd, 0x1100212f003002, 0x214602d002133,
    0x18904000214b03e, 0x600020d9048002, 0x20db0640020a0, 0x15d0950021a5087, 0xa30021590a2002,
    0x21710b400218d, 0x14f0dd0021380b6, 0xe100213e0df002, 0x200e07d00613f, 0x15d01100212f003,
    0x3e00214602d002, 0x218d04000214b, 0xb4060002087048, 0x950020d9064002, 0x214f0b6002189,
    0x13e0dd0021590db, 0xe100213f0df002, 0x200e07c006133, 0x15d01100212f003, 0x3e00214602d002,
    0x218d04000214b, 0xb4060002087048, 0x950020d9064002, 0x214f0b6002189, 0x13e0dd0021590db,
    0xe100213f0df002, 0x200e07b006133, 0x15d01100212f003, 0x3e00214602d002, 0x218d04000214b,
    0xb4060002087048, 0x950020d9064002, 0x214f0b6002189, 0x13e0dd0021590db, 0xe100213f0df002
  ],
  [
    0x200e07a006133, 0x15d01100212f003, 0x3e00214602d002, 0x218d04000214b, 0xb4060002087048,
    0x950020d9064002, 0x214f0b6002189, 0x13e0dd0021590db, 0xe100213f0df002, 0x2009079006133,
    0xd90640020b4060, 0x9500215d087002, 0x213e0b600218d, 0x13f0dd0021890db, 0xe10021460df002,
    0xb00500a00514b, 0x70f60070f8007, 0xd10070d20070f1, 0x70b10070cf007, 0x10070850070b0,
    0xd3007
  ]
]
def subTree9W_26P0 : List (List Nat) := [
  [
    0x2002080082006, 0x319e00400212a, 0x900213c0e0008, 0x216500a002153, 0x16200c00216100b,
    0x21a40d400d003, 0x13d01100212f010, 0x18002178012002, 0x315701b002133, 0x1d0031750d901c,
    0x16301e00218a100, 0x2000219901f002, 0x18710302100318b, 0x2300318f022002, 0x18302400217c0df,
    0x2154125025003, 0x191027002156026, 0x29003196028002, 0x13802c0021880bd, 0x2e00214502d002,
    0x313b03200219b, 0x340021a10da033, 0x14a0e2035003141, 0x3700214c036002, 0x213e03c00212b,
    0xc003e00313f03d, 0x214403f0021a0, 0x1790410021a5040, 0x5000214604d002, 0x214b052002149,
    0x17305900214f056, 0x5c00212c05b002, 0x213005d002142, 0xad05f00313905e, 0x213a060002166,
    0x13606200212d061, 0x64002169063002, 0x216a065002148, 0x147067002143066, 0x21500de068003
  ],
  [
    0x16006a002132069, 0x6c00215a06b002, 0x14e10e06d00315b, 0x216809f06e003, 0x13507000213406f,
    0x215808c071003, 0x151073002174072, 0x2152114074003, 0x8e07600316f075, 0x215e077002176,
    0x15c07900212e078, 0x7b00313107a002, 0x15f07c0021640b3, 0x21720d607d003, 0x8807f00317d07e,
    0x3167080002155, 0x820021770dc081, 0x1400bf083003137, 0x8d00219d086002, 0x216d08f00216b,
    0xd709100316e090, 0x21590940021a6, 0x185096002184095, 0xa100215d09c002, 0x21700a2002186,
    0x18e0a400218c0a3, 0x21951110a5003, 0x1210a70031940a6, 0x31970a8002190, 0xaa00219811c0a9,
    0x219a0ab002193, 0x19f0b200219c0ac, 0xb70021a70b5002, 0x217b0c10021aa, 0x17e0c300217a0c2,
    0xc600217f0c4002, 0x21800c70021a2, 0x14d0c90021810c8, 0xd80021710d5002, 0x216c0db0021a8
  ],
  [
    0x18d109002189105, 0x11500219210c002, 0x61a311f0021a9, 0x10000400304f081, 0x316b008002183,
    0xa0021760dc009, 0x212b00d002156, 0xc001100315a010, 0x2179012002163, 0xe201b00312f018,
    0x215801f002177, 0x16502900218b020, 0x2e00219502c002, 0x213b03200217b, 0x1410340021a2033,
    0x3c002193037002, 0x217103d002130, 0x13403f00212a03e, 0x41002188040002, 0x213304d00215e,
    0x15d052002149050, 0x5b002190056002, 0x215205c002135, 0x13905e00213205d, 0x6000212c05f002,
    0x212d06100213a, 0x169063002136062, 0x65002148064002, 0x212e06600216a, 0x16006a002147067,
    0x6c00215c06b002, 0x215307200215b, 0x178079002161078, 0x8300213107a002, 0x210e088002144,
    0x12108d00317508c, 0x216708e002157, 0x187094002155091, 0x96002170095002, 0x215909c002185
  ],
  [
    0x18a0a300215409f, 0xad00218e0a4002, 0x21140b5002166, 0x16c0bd0021500b7, 0xc40021860c1002,
    0x21940c600211f, 0x18c0d50021150c9, 0xde00211c0da002, 0x21a10e000219b, 0x189105002184103,
    0x10c00218d109002, 0x71a3111002168, 0x304e0810060b6, 0x800214e11c004, 0x212c00900212a,
    0x12b00d00215600a, 0x1100212f010002, 0x213401200212e, 0xc901b003133018, 0x214201f00213c,
    0x16602900218b020, 0x2e00213802c002, 0x213b032002144, 0x148034002169033, 0x3c00217b037002,
    0x213f03d00213e, 0x14703f00214003e, 0x4100213d040002, 0x214604d00215e, 0x14b052002149050,
    0x5c00214f056002, 0x213205d00212d, 0x13606200214105e, 0x6600216a065002, 0x2139067002143,
    0x13006b00216006a, 0x7200215b06c002, 0x20b5078002088, 0x13107a00215c079, 0x215a094083003
  ],
  [
    0xde08d0030e008c, 0x216708e00219b, 0x154095002155091, 0x9c002185096002, 0x215309f002187,
    0x1580a30021860a1, 0xa500318e0a4002, 0x1940a6002195111, 0xa900318f0a7002, 0x1930aa002157121,
    0xb70031760ad002, 0xe20bd00214c115, 0xc00021370bf002, 0x21a20c10021a1, 0x13a0c60021650c4,
    0xda0021900d5002, 0x21790dc00217f, 0x1591050021a3103, 0x10c00215d109002, 0x214510e002168,
    0x15211f00214a114, 0x4d0810060b4007, 0x214a11c004003, 0x11400900312a008, 0x215600a002145,
    0x12f01000212b00d, 0x1200214e011002, 0x3133018002134, 0x1c00213c0c901b, 0x218f01d002155,
    0x18b02000213d01f, 0x22002135021002, 0x19010502300313a, 0x2187109025003, 0x1650290020d5026,
    0x2e00213802c002, 0x213b032002144, 0x14803400212c033, 0x3c00217b037002, 0x213f03d00213e
  ],
  [
    0x14703f00214003e, 0x4100212e040002, 0x214604d00215e, 0x14b052002149050, 0x5c00214f056002,
    0x213205d00212d, 0x13606200214105e, 0x6600216a065002, 0x3139067002142, 0x6b0021570a906a,
    0x215b06c002130, 0xb5078002088072, 0x7a002143079002, 0x2176083002131, 0x16708e00219b08d,
    0x9400210e091002, 0x2185096002168, 0xe009f00216009c, 0xa40021860a1002, 0x1951110a500318e,
    0xa70021940a6002, 0x21930aa00215f, 0x1500b70021660ad, 0xc00021370bf002, 0x21690c10021a1,
    0x1a20c60021150c4, 0xdc00217f0da002, 0x14c1210de003179, 0x10300210c0e2002, 0x715211f0021a3,
    0x2046081006087, 0x19b009002150004, 0xd00217600a002, 0x212d0100021a1, 0x136018002179012,
    0x1c0030de01b002, 0x18f01d00211c0da, 0x2100318b020002, 0x1940220021210c9, 0x3190105023003
  ]
]
def subTree9W_26P1 : List (List Nat) := [
  [
    0x26002187109025, 0x211f029002193, 0x12b02e00216a02c, 0x21950a5032003, 0x141034002166033,
    0x3c00317b037002, 0xa903d0031a30c0, 0x214403f002157, 0x13b04d002134041, 0x52003149050002,
    0xa60560021600a7, 0x5c00213505b002, 0x20c105d0020c4, 0x12c05f00213905e, 0x6100213a060002,
    0x2152062002169, 0x1480640020d5063, 0x670020dc065002, 0x2100068002147, 0xad06a00215e069,
    0x6c0020aa06b002, 0x10e08806d00315b, 0x210c0e206e003, 0x10307000215f06f, 0x31140b5071003,
    0x740021150b7073, 0x15608e0760030a3, 0x79002111077002, 0x213107a00208d, 0x9407c00209507b,
    0x315509107d003, 0x8000216809c07f, 0x2165083002167, 0xe009f002185096, 0xa40021860a1002,
    0x71a20c600218e, 0x3
  ]
]
def subTree9W_26 : List (List Nat) := concatLists [subTree9W_26P0, subTree9W_26P1]
def subTree9W_27 : List (List Nat) := [
  [
    0x200207a082006, 0x2176007002137, 0x16200900213d008, 0xb00214d00a002, 0x316d00c00216b,
    0x1000214711000d, 0x217801100214f, 0x16701a00213f018, 0x1d00315701b002, 0x15401e00218a100,
    0x2000219901f002, 0x19511102100318b, 0x23003193022002, 0x19102400217c0dd, 0x312a125025003,
    0x270021400bf026, 0x319a028002196, 0x2c00215a0d5029, 0x214502d002138, 0x13b03200213e031,
    0x3400219b033002, 0x214a035002141, 0x12b03700214c036, 0x3d00212f03c002, 0x1a010b03e003159,
    0x4d0021a5040002, 0x214604f002133, 0x14b052002149050, 0x31870a9056003, 0x5900318f0a1058,
    0x12c05b00213c0c6, 0x5d00214205c002, 0x213905e002132, 0x13a06000214405f, 0x6200212d061002,
    0x2169063002136, 0x16a065002148064, 0x67003143066002, 0x8d06900317b0bc, 0x16008b06a003156
  ],
  [
    0x6c00213006b002, 0x15808c06d00315b, 0x216809f06e003, 0x13507000213406f, 0x21650aa071003,
    0x151073002170072, 0x2152114074003, 0x8e07600316f075, 0x215e077002155, 0x15c07900212e078,
    0x7b00313107a002, 0x15f07c0021640b3, 0x21720d607d003, 0xd707f00317d07e, 0x2179080002173,
    0x181082002180081, 0x8f0021a4086002, 0x317509000216e, 0x9400216c0d8091, 0x2184095002171,
    0x18509e00215d09c, 0xa30021630a2002, 0x218e0a400218c, 0x1210a70031860a6, 0x21970a8002190,
    0x19d0ac00219c0ab, 0x21660be0ad003, 0x1610b40021a60b2, 0xc10021740bd002, 0x217a0c20021a1,
    0x1150c400317e0c3, 0x219f0c8002188, 0x1a80d400217f0c9, 0x1020021770db002, 0x21a3103002194,
    0x18d109002189105, 0x10e00219210c002, 0x21a911c00214e, 0x19811f0021a211e, 0x0
  ]
]
def subTree9W_28 : List (List Nat) := [
  [
    0x5002070082006, 0x212c00600212b, 0x13d008002155007, 0xb00219100a002, 0x314c00c00214a,
    0x1400319b0e700d, 0x1a20160021a30c2, 0x21660c9019003, 0x15701b00212d01a, 0x1e00318a01d002,
    0x19901f002187102, 0x218b101020003, 0x117024002193022, 0x26002162025002, 0x316c027002196,
    0x2f002184107028, 0x2139030002147, 0x14b03200213b031, 0x34002145033002, 0x19210a035003194,
    0x219810b036003, 0x13e043002143037, 0x218e0a4046003, 0x15604b002141048, 0x4f00213804e002,
    0x3149050002146, 0x570031540a8054, 0xac058003163090, 0x2174059002170, 0x13205c00213405b,
    0x5e00213305d002, 0x215005f002131, 0x13606100213a060, 0x6300214f062002, 0x3148064002169,
    0x6600216a09d065, 0x17b0bc06700312f, 0x6a002135069002, 0x315d06b002171, 0x6e00315b09806c
  ],
  [
    0x15c06f00216009f, 0x7100315e070002, 0x12e0720021670f2, 0x7400216d073002, 0x1520e907500316e,
    0x78003130077002, 0x1590790021780c4, 0x7b00215a07a002, 0x215f07c00217a, 0x8907e00317c07d,
    0x212a07f002172, 0xb8081003137080, 0x1400bb082003173, 0x8b00217608a002, 0x215808c002165,
    0xfb08f00319f08e, 0x1a110f09100317e, 0x9e00218609a002, 0x218c0a1002168, 0x1890a30021880a2,
    0xa900218f0a6002, 0x319a0aa00216b, 0xad00216411d0ab, 0x21510b9002177, 0x1a90bd0021790ba,
    0xbf00213c0be002, 0x31a70c1002142, 0xc60021a011e0c3, 0x217f0e400214d, 0x1440f70021850f5,
    0x10c00218d103002, 0x2195110002190, 0x1a511f00213f111, 0x0
  ]
]
def subTree9W_29 : List (List Nat) := [
  [
    0x2002071082006, 0x2165007002137, 0x16b00b00213d008, 0x1000216d00c002, 0x217801100214f,
    0x13f018002176017, 0x1a002179019002, 0x315701b002156, 0x1e00218a10001d, 0x319901f002154,
    0x2100318b10a020, 0x193022002195111, 0x2190121023003, 0x19b025002191024, 0x2185108026003,
    0x197028002196027, 0x2d00213802c002, 0x213e03100214c, 0x12b03300213b032, 0x3600214a035002,
    0x212f03c00213c, 0x10b03e00315903d, 0x21a50400021a0, 0x14604f00213304d, 0x52002149050002,
    0x1550aa05500314b, 0x31870a9056003, 0x5800318e0a4057, 0x17305900218f0a1, 0x5c00212c05b002,
    0x213205d002142, 0x14405f00214105e, 0x6100213a060002, 0x213606200212d, 0x148064002169063,
    0x6600216a065002, 0x17b0bc067003143, 0x6a003134069002, 0x13006b00216009e, 0x215b09d06c003
  ],
  [
    0x15e07000213506f, 0x215808c071003, 0x151073002170072, 0x3152114074003, 0x7800215f08b077,
    0x215c07900212e, 0x9007b00313107a, 0x313907c00217a, 0x7e0021640b307d, 0x1720d607f00317d,
    0x216709b080003, 0x181082002180081, 0x8f00219d086002, 0x217109400216e, 0x15d09c002184095,
    0xa200216809f002, 0x218c0a3002163, 0x19a0ab0021860a6, 0xb200219c0ac002, 0x21740bd0021a4,
    0x1400bf0021660be, 0xc300217c0c2002, 0x21a60d400217e, 0x1450d700215a0d5, 0xdb00216c0d8002,
    0x2194102002177, 0x1891050021a3103, 0x10c00218d109002, 0x214e10e002192, 0x188115002147110,
    0x11e0021a911c002, 0x219811f0021a2, 0x12a125
  ]
]
def subTree9W_30 : List (List Nat) := [
  [
    0x500206a082006, 0x212c006002150, 0x12e00800212b007, 0xb00217c00a002, 0x1a30c201400314a,
    0x170031a2016002, 0x14b0180021790f2, 0x1a002155019002, 0x313d01b002165, 0x1e00318510101d,
    0x19901f002187102, 0x2200218a020002, 0x12a11d024003193, 0x27003196026002, 0x10b028003184108,
    0x214702f002198, 0x13b031002139030, 0x33002133032002, 0x3194034002164, 0x4300219210a035,
    0x18e0a404600313e, 0x4b002141048002, 0x213804e002156, 0x14905000214604f, 0x215408f055003,
    0xab05700315d056, 0x1700ac058003163, 0x5b002174059002, 0x213205c002134, 0x13105e00212f05d,
    0x6000214d05f002, 0x212d06100213a, 0x169063002136062, 0x65003148064002, 0x14306600216a09d,
    0x217b0bc067003, 0x10706a003135069, 0x313f06b002160, 0x6f00215b09806c, 0x315e07000215c
  ],
  [
    0x770021520e9072, 0x20e4078002130, 0x15a07a002159079, 0x7c00216d07b002, 0x316e07d00215f,
    0x7f0021730b807e, 0x313708000217a, 0x820031400bb081, 0x17208900217809b, 0x8b00216608a002,
    0x215808c00219b, 0x18609a00217e08e, 0x9e00218909c002, 0x216809f002157, 0x1880a200218b0a1,
    0xa600218c0a3002, 0x219a0aa00218f, 0x1760ba0021510b9, 0xbe0021a90bd002, 0x21420bf00213c,
    0x1450c60021910c1, 0xf500217f0e7002, 0x21440f7002167, 0x18d109002171103, 0x10f00219010c002,
    0x21951100021a1, 0x1a011e00214f111, 0x1250021a511f002, 0x14e
  ]
]
def subTree9W_31 : List (List Nat) := [
  [
    0x5002066082006, 0x216500600214d, 0x17a00a002152007, 0x1400212f013002, 0x215a0150021a3,
    0xf20170031a2016, 0x214b018002179, 0xf401a00312b019, 0x313d01b002156, 0x1e00318510101d,
    0x19901f002187102, 0x2200218a020002, 0x1730b8024003193, 0x27003137026002, 0x10a028003184108,
    0x213e02f002192, 0x146031002139030, 0x34002172033002, 0x213b043002147, 0xa4046003158045,
    0x214104800218e, 0x12c04b00217804a, 0x4f00213804e002, 0x1440f7053003149, 0x55002163054002,
    0x215d05600214e, 0x99058003170057, 0x3174059002186, 0x5c00213212505b, 0x313f05d00212d,
    0x5f0021310ef05e, 0x213a060002145, 0x119062003136061, 0x216906300214f, 0x9d065003148064,
    0x314306600216a, 0x6900217b09e067, 0x16010706a003134, 0x6c00313306b002, 0x15c06f00215b098
  ],
  [
    0x72002135070002, 0x316e0740020e4, 0x7800215e089077, 0x217107900212e, 0x15f07c00213007a,
    0x7f00212a07d002, 0x15509b080003154, 0x3168106081003, 0x8a002159097082, 0x219b08b002166,
    0x19409a00217c08e, 0x9f00218909c002, 0x218b0a1002157, 0x18c0a30021880a2, 0xaa00218f0a6002,
    0x19810f0ac003196, 0xba0021500b9002, 0x21400bb002176, 0x13c0be0021a10bc, 0xc600217e0c1002,
    0x21a90e6002191, 0x1510e900217f0e7, 0x1090021670f5002, 0x219010b00218d, 0x1951100021a510c,
    0x11e00216411d002, 0x1a0
  ]
]
def subTree9W_32 : List (List Nat) := [
  [
    0x5002065082006, 0x212c00600214d, 0x12e00800212b007, 0x16002190014002, 0x1850f20170031a2,
    0x19002133018002, 0x217601a002166, 0x10201e00313d01b, 0x218e022002187, 0x10a027003137026,
    0x213802f002184, 0x13e031002139030, 0x3300213b032002, 0x2194034002172, 0x14704300214a035,
    0x48002151046002, 0x216704b002141, 0x14b04d00214e04c, 0x21950c204e003, 0x14905000214604f,
    0x218f0a6051003, 0xbb053003189052, 0x312a054002144, 0x5600215608a055, 0x215405700213f,
    0x170059002163058, 0x213212505b003, 0x12f05d00214205c, 0x5f00213105e002, 0x213a060002145,
    0x13606200212d061, 0x64002169063002, 0x16a101065003148, 0x67003143066002, 0x13406900217b09d,
    0x216010706a003, 0x9806c00315906b, 0x215c06f00215b, 0xe9072003135070, 0x15e089077003152
  ],
  [
    0x79002174078002, 0x215a07a002130, 0xbf08000315f07c, 0x1730b8081003140, 0x217809b082003,
    0x15808c00215508b, 0x8f00317a08e002, 0x18609a00216411d, 0x9e00215d09c002, 0x216809f002157,
    0x1960aa0021880a2, 0xba0021500b9002, 0x21650bc002179, 0x13c0be0021a90bd, 0xc600217c0c1002,
    0x217f0e4002191, 0x18b0f500219b0e7, 0x1030021930f7002, 0x218a108002171, 0x19210b00218d109,
    0x10f00219810c002, 0x21a31100021a1, 0x19911c00214f111, 0x11f0021a011e002, 0x18c1210021a5
  ]
]
def subTree9W_33 : List (List Nat) := [
  [
    0x5002065082006, 0x2165006002145, 0x14f013002152007, 0x150021a3014002, 0x31a2016002130,
    0x180021850f2017, 0x212b019002133, 0x13d01b00215501a, 0x1e00318c01d002, 0x121021003187102,
    0x218b022002190, 0x14702f00217c026, 0x31002139030002, 0x212a03300213b, 0x13e043002194034,
    0x4600212e045002, 0x2141048002150, 0x16704b00217904a, 0x4d00214c04c002, 0x213804e00214b,
    0x14905000214604f, 0x218f0a6051003, 0xf7053003189052, 0x216c055002144, 0x15405700213f056,
    0x59002163058002, 0x212c05b002170, 0x12f05d00214205c, 0x21310ef05e003, 0x13a06000216405f,
    0x6200212d061002, 0x2169063002136, 0x101065003148064, 0x314306600216a, 0x6900317b0bc067,
    0x10706a00315609e, 0x315906b002160, 0x6f00215b09806c, 0x2134070002132, 0x11d07700314e072
  ],
  [
    0x20e4078002135, 0x9d07a00315c079, 0x315f07c00215e, 0x8000215710607d, 0x171097082003137,
    0x8a002172089002, 0x219b08b002166, 0x18609a00215a099, 0x9c00217809b002, 0x215809f00215d,
    0x1880a200218e0a1, 0xb80021910aa002, 0x214d0b9002173, 0x1400bb0021760ba, 0xe600213c0be002,
    0x217f0e70021a9, 0x18a0f40021510e9, 0x1080021930f5002, 0x218d109002168, 0x19210b00218410a,
    0x10f00219810c002, 0x21951100021a1, 0x1a011e00219911c, 0x1250021a511f002, 0x174
  ]
]
def subTree9W_34 : List (List Nat) := [
  [
    0xe002062082006, 0x215800f00214e, 0x13d01100212f010, 0x13003178012002, 0x1310150021300e0,
    0x1800212e017002, 0x218a01d00213f, 0x19901f00212a01e, 0x3800218b020002, 0x21500390021a1,
    0x12b03b00214003a, 0x3d00213b03c002, 0x21a003e002159, 0x1a504000214403f, 0x42002179041002,
    0x213e04300213c, 0x152045002151044, 0x218e0a4046003, 0x1410480021a2047, 0x4a002155049002,
    0x219404b002176, 0x13304d00214504c, 0x4f00213904e002, 0x2149050002146, 0x14b05200214a051,
    0x5400314c053002, 0x14f056002165093, 0x3184095057003, 0x59002186099058, 0x212c05b002192,
    0x13805d00214205c, 0x5f00214705e002, 0x213a06000214d, 0xef06200312d061, 0x2169063002136,
    0x16a065002148064, 0x67002143066002, 0x215606900217b, 0x15a06b00216006a, 0x6f00315b06c002
  ],
  [
    0x134070002132114, 0x77003163072002, 0x17407800213511d, 0x7a00215c079002, 0x15f09207c00315e,
    0x82003166080002, 0x17109400217009b, 0x97002185096002, 0x215d09c002190, 0x1540a200218f0a1,
    0xd500218c0a3002, 0x21730d7002187, 0x16c0dc0021810db, 0xed0021770e6002, 0x21670f400217f,
    0x1891050021930fb, 0x108002188106002, 0x218d109002168, 0x19b1170021a9115, 0x11e00219811c002,
    0x219511f0021a3, 0x157121
  ]
]
def subTree9W_35 : List (List Nat) := [
  [
    0x5002060082006, 0x212b00600214d, 0x12e00f002152007, 0x14002178012002, 0x215a0150021a3,
    0x1570190021a2016, 0x21670f401a003, 0x10201e00318a01d, 0x318901f002187, 0x2200218b101020,
    0x214a02b002193, 0x13e02f00214c02e, 0x31002139030002, 0x2172033002146, 0x10a035003147034,
    0x31a5036002192, 0x3a00217f0e4037, 0x213d03b00213c, 0xe704100314403f, 0x313b043002179,
    0x4700218e0a4046, 0x2141048002142, 0x12c04a002143049, 0x4e00215604b002, 0x214904f002138,
    0x170057002163054, 0x2186099058003, 0x12d05c00213205b, 0x5e00213305d002, 0x214505f002131,
    0x13606100213a060, 0x6300214f062002, 0x214806400216a, 0x13f06600212f065, 0x217b0bc067003,
    0x15906a002134069, 0x6c00314b06b002, 0x15c06f00215b098, 0x72002135070002, 0x15e08907700314e
  ],
  [
    0x79002171078002, 0x213007a00215d, 0x13708000215f07c, 0x8b00215508a002, 0x215809300219b,
    0x19409a002185096, 0x9e00216809d002, 0x218c0a1002160, 0x18d0a30021990a2, 0xb800218f0a6002,
    0x21500b9002173, 0x1660bb0021650ba, 0xd00021a10be002, 0x21880dc00216c, 0x1760f20021510e9,
    0xf50021770f3002, 0x21400f7002169, 0x19010b002184107, 0x11000219810f002, 0x216411d002195,
    0x1a011e
  ]
]
def s9ChunkW_0 : List (List Nat) := [
  [
    0x121ab00401a005, 0x8408306801c001, 0xe20df0c70c00a5, 0x1531270ff0fd0f0, 0xa0101ab183182,
    0x8007001011005, 0x400d00b006009, 0xc00f00300200e, 0x1ac004019005000, 0xc50a005a000009,
    0x1ac1291280fe0e1, 0x600800a00c010, 0xe002004
  ]
]
def avail9Mask_0 : List Nat := [
    0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff,
    0xfffffffffffffff, 0x1ff, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def avail9Mask_1 : List Nat := [
    0xfffffffeffffffc, 0xfffefffbfffffff, 0xfffdeffffffe7ff, 0xfff97fffff5efff, 0xc7fffffffff1ffe, 0xfffff7fffffffff,
    0xffffffff3ffffff, 0x7f, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_1 : List (List Nat) := [
  [
    0x121a800401c005, 0xa807506e009003, 0xd90ce0c90af0ad, 0x16212411b0fa0f1, 0x80101a819f16f,
    0x101100700f005, 0x400e00600b009, 0xa00d00300200c, 0x1aa00401b005000, 0x7606d029004012,
    0xd30c80ae0a708d, 0x12611a0fc0e30dd, 0x101aa19e175161, 0x700800a005011, 0xe00600b009001,
    0xc00300200d004, 0xf
  ]
]
def avail9Mask_2 : List Nat := [
    0xffffdffeffffde4, 0x9f9efffbfffffff, 0xf1e5effffdfe7ff, 0xfff15df7bc5efff, 0xc2ff3ffffff0bfc, 0xf9fff7fffffffff,
    0xf3ffffff3ffdf7f, 0x2f, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_2 : List (List Nat) := [
  [
    0x121a600401e005, 0x9107e07302500c, 0xcf0cc0b70b40ab, 0x16d1221160f80eb, 0x80101a619a17d,
    0x600701100f005, 0x400b00e001009, 0xa00d00300200c, 0x1a700401d005000, 0xb60a907100d009,
    0x1a716b1230f90ca, 0xe00600800a010, 0xc002004
  ]
]
def avail9Mask_3 : List Nat := [
    0xffffddfefffcde4, 0x959efffbfffffff, 0xf145efffddfe7bf, 0xf7f15df7285eff2, 0xc23f3bfffff08fc, 0xf9fff7fffffffff,
    0xf3bfffff3dfdf57, 0x23, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_3 : List (List Nat) := [
  [
    0x1219d004020005, 0x8808107b028023, 0xde0d20c30b008f, 0x17a1191120ee0e8, 0x1000819d196180,
    0xe00701100f005, 0xb001009004006, 0xa00d00300200c, 0x1a400401f005000, 0x7f07402400b012,
    0xcd0c40b10ac087, 0x1201130f60ec0da, 0x101a419717e16e, 0x700600800500f, 0xc00e001011009,
    0xa00300200b004, 0xd
  ]
]
def avail9Mask_4 : List Nat := [
    0xffffcc7efffc5e4, 0x859efffbfffffff, 0xc045efffd5e6537, 0xa6f119f30846ff2, 0xc22f1b3ffff08bc, 0xf9fff7fffffffff,
    0xf1b3ffff29bdf17, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_4 : List (List Nat) := [
  [
    0x9191004022005, 0xe00c2085082021, 0x1019118110d0ef, 0xa00c00e004006, 0x21005000008002,
    0x7d02700919c004, 0x1180ea0d10b5090, 0x600801019c17c, 0xa00200c00400e, 0x0
  ]
]
def avail9Mask_5 : List Nat := [
    0xffffc45efffc5e4, 0x859efffbfffffff, 0xc045efffc5e4117, 0x22f019f10842ff0, 0xc22f0b3dfff08bc, 0xf9fff7fffffffff,
    0xf0b3dfff08bdf17, 0x22, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_5 : List (List Nat) := [
  [
    0x800205e082006, 0x215400e00214a, 0x12f01000212b00f, 0x1200213d011002, 0x218f013002176,
    0x12e017002131015, 0x19002133018002, 0x1670f401a00317b, 0x1d00213c01b002, 0x319901f002185,
    0x2200218a100020, 0x2106026002193, 0xf302d00213802c, 0x3500213b032002, 0x21640360020dc,
    0x15503b00214d039, 0x3d00213e03c002, 0x1a009e03e00313f, 0x410021a5040002, 0x2150044002179,
    0x144049002151045, 0x4d00215604a002, 0x2149050002146, 0x14f05600214b052, 0x318e0a4057003,
    0x5b002186099058, 0x214205c00212c, 0x14105e00213005d, 0x6100213a060002, 0x213606200212d,
    0x148064002169063, 0x6600216a065002, 0x2147067002143, 0x10a06a003132069, 0x315a06b002160,
    0x6f00215b09d06c, 0x2135070002134, 0x16c07800215f077, 0x7a00215c079002, 0x313907c00215e
  ],
  [
    0x8c0021400bf080, 0x2163092002172, 0x159094002165093, 0x96002184095002, 0x2190097002178,
    0x15d09c00217009b, 0xa100215809f002, 0x218c0a300218b, 0x1660aa0021940a6, 0xd50021730bd002,
    0x21770e6002171, 0x189105002187103, 0x109002168108002, 0x21a210b00218d, 0x14c10e00219210c,
    0x114002195111002, 0x218811500214e, 0x1a311f00219811c, 0x1a1004157121002, 0x5403702d00a012,
    0xcb0b30aa072055, 0x14e14d11d0f30d4, 0x101a117016c164, 0x500a00d011006, 0x400e001009007,
    0x300b00800f002, 0x402300500000c, 0x3302a0020121a9, 0xc60a205f05904c, 0x12a1250fb0db0d8,
    0x1a9174152145137, 0xf00c008001010, 0x600b009007005, 0xa00300e002004, 0xd011
  ]
]
def avail9Mask_6 : List Nat := [
    0xf77d845efffc1e0, 0x819eff79cfeffff, 0x4005afffc5e4117, 0x22f010e10002ff0, 0x802d0b3dfff00b4, 0xe9fff39fdfff7ff,
    0xd0b3dfff08bce07, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_6 : List (List Nat) := [
  [
    0x8003057082006, 0x15800f0021770dc, 0x1100212f010002, 0x217601200213d, 0x13101500218f013,
    0x1800212e017002, 0x317b01900213f, 0x1b0021670f401a, 0x218501d00213c, 0x10002000319901f,
    0x213802c00218a, 0xe603500213b032, 0x3b002106036002, 0x213e03c00212b, 0x9e03e00315903d,
    0x21a50400021a0, 0x150044002179041, 0x49002151045002, 0x214404a002155, 0x14104e00213304d,
    0x5000214604f002, 0x214b052002149, 0xa405700314f056, 0x18609905800318e, 0x5c00212c05b002,
    0x213005d002142, 0x13a06000213905e, 0x6200212d061002, 0x2169063002136, 0x16a065002148064,
    0x67002143066002, 0x2156069002147, 0x15a06b00216006a, 0x315b09d06c003, 0x7000213211c06f,
    0x2135077002134, 0x15e07a00215c079, 0x315f09207c003, 0x8c0021400bf080, 0x2165093002154
  ],
  [
    0x184095002171094, 0x97002178096002, 0x216309b002190, 0x17309f00215d09c, 0xa300218b0a1002,
    0x21720bd00218c, 0x1a31030021870d5, 0x108002189105002, 0x218d109002168, 0x1a210b00219310a,
    0x10e00219210c002, 0x219511100214a, 0x18811500214c114, 0x11f00219411e002, 0x4157121002198,
    0x3602e02601219b, 0xb208e078057053, 0x14c1170e50d60d0, 0x19b177172163150, 0xd00a006011010,
    0x900400e007005, 0xc00f008002001, 0x300b
  ]
]
def avail9Mask_7 : List Nat := [
    0xf379805efffc1e0, 0x819eff7947effff, 0x5afffc1e4116, 0x22d010a00002ff0, 0x802d033dfff00b4, 0xe1fff28fdfff7ff,
    0xd033dfff08b4a07, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_7 : List (List Nat) := [
  [
    0x6002053082006, 0x212b007002176, 0x1a2016002190014, 0x1a002165019002, 0x218e022002166,
    0x14702f00212f02c, 0x31002139030002, 0x213303200213b, 0xe4035002194034, 0x3a0020c1038002,
    0x213f03c002142, 0x14403f0021a503e, 0x4300212e042002, 0x18f0a604400313e, 0x46002178045002,
    0x212c047002154, 0x18a049002141048, 0x4b00218c04a002, 0x214b04d002167, 0x14604f00213804e,
    0x51003149050002, 0x18d05200215608a, 0x5b002189056002, 0x213205c002134, 0x13105e00214f05d,
    0x6100213a060002, 0x213606200212d, 0x148064002169063, 0x216a101065003, 0xbc067003143066,
    0x213506900217b, 0x15d06b00217106a, 0x215b09806c003, 0x15e07000215c06f, 0x21300d7077003,
    0x15a07a002159079, 0x8000215f07c002, 0x215508b00210e, 0x15709d00218609a, 0xba00216809e002
  ],
  [
    0x21400bb002179, 0x13d0bf00213c0be, 0xf200217f0e7002, 0x218b0f5002185, 0x1871020021930f7,
    0x10a002160107002, 0x219210b002184, 0x1a311000215110f, 0x114002195111002, 0x214a11c002173,
    0x1a011f00219811e, 0x188004199121002, 0x5103502b01e012, 0xd70c1086080058, 0x15114a1040ed0dc,
    0x1018817f173154, 0x500800b00f004, 0x101100c00e007, 0xa00900600d002, 0x3
  ]
]
def avail9Mask_8 : List Nat := [
    0xf179005afffc1e0, 0x819eff7845effff, 0x5afffc1e0016, 0x2d000200000ff0, 0x802d033dfef00b4, 0xe1ffe08bdfff7ff,
    0xd033dfef00b4207, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_8 : List (List Nat) := [
  [
    0x6002049082006, 0x212f010002106, 0x176012002143011, 0x15002190013002, 0x21a2016002130,
    0x1330180020ba017, 0x1f00218501d002, 0x218a020002199, 0x139030002193022, 0x3a002147034002,
    0x213d03b00212e, 0x1a003e00213f03d, 0x4000214403f002, 0x31790410021a5, 0x4700218f0a6044,
    0x214104800212b, 0x15504a002142049, 0x5200216504b002, 0x214f05600214b, 0x12d05c00212c05b,
    0x5e00214605d002, 0x313a060002131, 0x62002136115061, 0x213b063002138, 0x149065002148064,
    0x6700213e066002, 0x215606900217b, 0x15a06b00216006a, 0x6f00215b06c002, 0x2134070002132,
    0x15c079002135077, 0x7c00315e07a002, 0x15809300215f092, 0x95002159094002, 0x2178096002184,
    0x186099002187097, 0x9c00219409a002, 0x218b0a100215d, 0x18e0a400218c0a3, 0xd500213c0bb002
  ],
  [
    0x21660f2002171, 0x1690f50021670f4, 0x1050021400f7002, 0x2168108002189, 0x15712100218d109,
    0xe0050121a3004, 0x9b05c05b04b040, 0x11f10c0f50be0a1, 0x19016915c12e12b, 0xd0060010101a3,
    0x900700a00500c, 0x300e00200f004, 0x1100b008
  ]
]
def avail9Mask_9 : List Nat := [
    0xf179005afff81c0, 0x819eff6045e7fef, 0x58f7fc1e0016, 0x2d000200000bf0, 0x25033cfef0094, 0xe1efe08bdfff7fb,
    0x5033cfef00b4205, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_9 : List (List Nat) := [
  [
    0xf002044082006, 0x212f0100020bd, 0x176012002142011, 0x1500218e013002, 0x2133018002131,
    0x10001d00313c01b, 0x218401f00218a, 0x19302200218b020, 0x3200213802c002, 0x213d03b00213b,
    0x13f03d00213e03c, 0x3f0021a503e002, 0x2179041002144, 0x16504a002155049, 0x5000214604d002,
    0x214b052002149, 0x13005d00214f056, 0x6000214105e002, 0x212c06100213a, 0x12d063002136062,
    0x65002148064002, 0x214306600216a, 0x156069002147067, 0x6b00216006a002, 0x215b06c00215a,
    0x13507000213406f, 0x7900215f077002, 0x215e07a002132, 0x15809300213907c, 0x95002159094002,
    0x2185096002178, 0x18609900218f097, 0xa300215d09c002, 0x218c0a4002199, 0x1400bf0021940a6,
    0xf40021710d5002, 0x2187103002167, 0x168108002189105, 0x10e00218d109002, 0x2195111002192
  ],
  [
    0x1a011c002198114, 0x1a2004157121002, 0x4603e017006012, 0xbf0a609206a067, 0x14413211e1000f4,
    0x101a218416a158, 0x501100d00600a, 0xe004009007001, 0xb00300f008002, 0xc
  ]
]
def avail9Mask_10 : List Nat := [
    0xf179005af7f8180, 0x819a7f6045e7beb, 0x18f7f81e0016, 0x2d0002000003f0, 0x21033cfee0084, 0xe1eee08bcfff7bb,
    0x1033cfee00b4201, 0x2, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_10 : List (List Nat) := [
  [
    0xf00203f082006, 0x2178012002101, 0x18e014002189013, 0x1600215a015002, 0x213c01a00218f,
    0x17101f00218a01d, 0x218b107020003, 0x13e02f002193022, 0x31002139030002, 0x2147034002146,
    0x8b03b00313d03a, 0x314303f002155, 0x430021790e7041, 0x214004700213b, 0x142049002141048,
    0x4e00212c04a002, 0x214904f002138, 0x13105e00213305d, 0x6100213a060002, 0x214f062002136,
    0x14806400212d063, 0x6600212f065002, 0x15609d06900313f, 0x6c00314b06b002, 0x13406f00215b098,
    0x77003135070002, 0x15d07900215e089, 0x7c00213007a002, 0x216508a00215f, 0x18d097002185096,
    0x9a002186099002, 0x215709e002194, 0x18c0a40021590a3, 0xbb0021760ba002, 0x21670f2002166,
    0x18710200217b0f7, 0x108002168106002, 0x219210a002160, 0x19810f0021a010b, 0x1a5004195110002
  ],
  [
    0x4203801b008012, 0xbb0a3095063061, 0x13612d1211150f7, 0x101a519914013c, 0x800500c00100f,
    0xb004009007006, 0xa00301100e002, 0xd
  ]
]
def avail9Mask_11 : List Nat := [
    0xe179005a77f8080, 0x819a756045e7bab, 0x10f7d81e0016, 0x2d000200000370, 0x1013cfee0004, 0xe1eee08bceef3b9,
    0x1013cfee00b4201, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_11 : List (List Nat) := [
  [
    0x1000202f082006, 0x217901200214f, 0x18a01f00213f018, 0x2c00218e020002, 0x213802f002130,
    0x13e031002139030, 0x3400213b032002, 0x212f03c0020d5, 0x18b04100215903d, 0x48002147043002,
    0x213304d002141, 0x14604f00219504e, 0x52002149050002, 0x218705600214b, 0x13105e00214305d,
    0x6400213a060002, 0x2142066002148, 0x15a06b002156069, 0x6f00215b06c002, 0x2135077002134,
    0x15e07a002178079, 0x8c00215f07c002, 0x2171094002157, 0x15d09c002185096, 0xe90021680bd002,
    0x219210300217b, 0x18d109002189105, 0x11000219310f002, 0x4198111002194, 0x4101d00f01218f,
    0x9d08907a06904a, 0x15510b1010e70bc, 0x18f18517916715e, 0x500400b00a010, 0xd008007001011,
    0x600900300200e, 0x8200600000c00f, 0x212f010002038, 0x14201200213d011, 0x1400218e013002
  ],
  [
    0x2130015002149, 0x13301800218f016, 0x1d002157019002, 0x318a01f002185, 0x2200218b107020,
    0x2139030002193, 0x13f03d002147034, 0x4100214303f002, 0x2141048002179, 0x12c04a002155049,
    0x5600214b052002, 0x214605d00214f, 0x13a06000213105e, 0x64002138062002, 0x213b065002148,
    0x15606900213e066, 0x6c00315a06b002, 0x16706f00215b09d, 0x77002134070002, 0x3178079002135,
    0x7c00215e0e707a, 0x216508a00215f, 0x176096002159094, 0x98002187097002, 0x2186099002195,
    0x15d09c00219409a, 0xba00218c0a4002, 0x21710d5002166, 0x18910500217b0f2, 0x108002168106002,
    0x218d109002160, 0x121a000419210a, 0x62047039011007, 0xf20b90a409f070, 0x16013d12c11c108,
    0x60101a018c166, 0xf00d00500c001, 0x200a004009007, 0x800b01100300e, 0x0
  ]
]
def avail9Mask_12 : List Nat := [
    0xc179005877d0000, 0x8098716045e338b, 0x57d81c0012, 0x25000200000250, 0x13c6ec0000, 0x20aec08bcecf3b8,
    0x13c6ec0094201, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_12 : List (List Nat) := [
  [
    0x10002027082006, 0x218a01300212f, 0x13001500213b014, 0x18002193016002, 0x2192019002133,
    0x13402200214301f, 0x34002139030002, 0x213f03d002147, 0x141048002149043, 0x5200214604e002,
    0x214f05600214b, 0x13105e00213e05d, 0x6400213a060002, 0x2142065002148, 0x15a06b002138066,
    0x7900215b06c002, 0x213507c002178, 0x187097002159094, 0x99002195098002, 0x219409a002186,
    0x17b0ba00215d09c, 0xe60021710d5002, 0x2189105002157, 0x18d109002168106, 0x1f01a012198004,
    0x8c07c06504403a, 0x1141060e90ba096, 0x18a17b157142135, 0x100c006010198, 0x400700f00d005,
    0x300e00200a009, 0x600000800b011, 0x14f01000202d082, 0x1a00213f018002, 0x218a01f002157,
    0x13802f00213002c, 0x31002139030002, 0x213b03200213e, 0x8c03a0020d5034, 0x3d00212f03c002
  ],
  [
    0x20bd03f002159, 0x141048002147043, 0x4e00213304d002, 0x214604f002195, 0x14b052002149050,
    0x5d002187056002, 0x213105e002143, 0x14806400213a060, 0x6b002142066002, 0x215b06c00215a,
    0x13507700213406f, 0x7c002178079002, 0x215608b00215f, 0x15d09c002171094, 0xe900216809e002,
    0x218610200217b, 0x189105002192103, 0x10f00218d109002, 0x2194110002193, 0x1218e004198111,
    0x6f04903b020012, 0xe40b809e08b077, 0x16515f15610a107, 0x1101018e18b176, 0x800a00500400b,
    0x200d00e001007, 0xf00c003009006, 0x0
  ]
]
def avail9Mask_13 : List Nat := [
    0x17900403790000, 0x18516045e128b, 0x1798040002, 0x4000200000200, 0x3c22c0000, 0x2e008bcacf1b8,
    0x3c22c0010201, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_13 : List (List Nat) := [
  [
    0x10002019082006, 0x213001500212f, 0x139030002133018, 0x3c002147034002, 0x213f03d002146,
    0x14904d002141048, 0x5600214b052002, 0x213e05d00214f, 0x13a06000213105e, 0x6b002148064002,
    0x215b06c00215a, 0x187097002159094, 0x9a002186099002, 0x215d09c002194, 0x1891050021710d5,
    0x19500418d109002, 0x5d016014013012, 0x9a09909706b05e, 0x131130111110103, 0x119519418715a,
    0x600c00500d010, 0x900f00400700a, 0x1100800e003002, 0x2008200600000b, 0x1300212f010002,
    0x2130015002134, 0x133018002193016, 0x34002139030002, 0x214603c002147, 0x13b04300213f03d,
    0x4d002141048002, 0x213e04e002149, 0x14f05600214b052, 0x5e00213805d002, 0x213a060002131,
    0x143066002148064, 0x6c00215a06b002, 0x217807900215b, 0x187097002159094, 0x9a002186099002
  ],
  [
    0x215d09c002194, 0x1680e60021710d5, 0x109002189105002, 0x1901219200418d, 0x7906604503f022,
    0x10e0e60bd09308a, 0x17816814313410f, 0xc00d010193192, 0x7004006005001, 0xe00900200a00f,
    0xb000008011003, 0x0
  ]
]
def avail9Mask_14 : List Nat := [
    0x17900001210000, 0x10110045e1083, 0x1110000000, 0x200000000, 0x2240000, 0x2a008bc2cf088,
    0x2240000200, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_14 : List (List Nat) := [
  [
    0x2f00200f082006, 0x213903000213e, 0x147034002146031, 0x4800213b043002, 0x213804e002141,
    0x13a06000214904f, 0x94002148064002, 0x215d09c002159, 0x1891050021710d5, 0x14f00418d109002,
    0x5604e03402c009, 0x17114f1471380d5, 0x600200c008010, 0x600400000a00e, 0x14f010002016082,
    0x2f00213f018002, 0x2139030002138, 0x13b03200213e031, 0x3c0020d5034002, 0x215903d00212f,
    0x141048002147043, 0x4f00213304d002, 0x2149050002146, 0x13a06000214b052, 0x6c002148064002,
    0x217109400215b, 0x18910500215d09c, 0x18600418d109002, 0x10209806c015006, 0x100500418615b,
    0x3002
  ]
]
def avail9Mask_15 : List Nat := [
    0x7800001010000, 0x110005a1083, 0x1010000000, 0x0, 0x2200000, 0x22000b42ce088,
    0x2200000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def s9ChunkW_15 : List (List Nat) := [
  [
    0x30002006082006, 0x214b032002141, 0x13e04300213303c, 0x6400213b04f002, 0x18012189004148,
    0x4f04303c032030, 0x133105094064052, 0x14b14814113e13b, 0xf004010189159, 0x500b00800100c,
    0xa01100e002007, 0x900d006003, 0x3000200b082006, 0x213b031002139, 0x13f03c002133032,
    0x4800213e043002, 0x214b04d002141, 0x14905000214604f, 0x6400213a060002, 0x1001218d004148,
    0x4d04803d03102f, 0x12f10909c060050, 0x14914613f13a139, 0x800101018d15d, 0x500f00c00400b,
    0x600300e002007, 0x901100a00d, 0x0
  ]
]
def avail9Mask_16 : List Nat := [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmBound7 : Nat := 11
def hmWitnessIndices7 : List Nat := [1, 4, 5, 6, 7, 9, 10, 11, 12, 13, 38]
def hmSpec7_0 : List Nat × Nat × Nat × List Nat := ([
    0x20000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x3480, [
    0x1ffe066be58, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec7_1 : List Nat × Nat × Nat × List Nat := ([
    0x20000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x3480, [
    0x1fff066be5a, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec7_2 : List Nat × Nat × Nat × List Nat := ([
    0x10000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x1c80, [
    0xffe1053d1c, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpecT7Root : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 1 hmSpec7_1 (FastTree.node 0 hmSpec7_0 FastTree.empty FastTree.empty) (FastTree.node 2 hmSpec7_2 FastTree.empty FastTree.empty))
def hmSubTree7W_0 : List (List Nat) := [
  [
    0x400200a00a006, 0x2028006002025, 0x1f00a00201d009, 0xc00202000b002, 0x201e00d002022,
    0x27012002026011, 0x9006024016002, 0x2028006002005, 0x2400a002020009, 0x1600202200b002,
    0x2001008006027, 0x1d00700202000b, 0x602300701e007, 0x27004002007009, 0x9002028006002,
    0x201f00a002011, 0x1e00d00202000b, 0x3007024012002, 0xa002003009006, 0x201e00d00201f,
    0x16007002026011, 0x5009006015007, 0x9002028006002, 0x201f00a002020, 0x27016002025015,
    0x15002001008006, 0x7023007002028, 0x700600201e, 0x7024007009007, 0x2004009006021,
    0x1f00a00201d003, 0x1100201e00d002, 0x2001008006026, 0x15007002026003, 0x16007002006007,
    0xf007
  ]
]
def hmSubTree7W_1 : List (List Nat) := [
  [
    0x5009006000005, 0x1100202700f002, 0x2021012002026, 0x1f016002028015, 0x16002001008006,
    0x702700700201f, 0x7006002025, 0x2024007011007, 0x16007000007006, 0x601c007023007,
    0x26003002005009, 0xa002020009002, 0x201200b002011, 0x100800600f00c, 0x7002026011002,
    0x600201d007006, 0x7009007000007, 0x7006002016, 0x7015007011007, 0x1
  ]
]
def hmSubTree7W_2 : List (List Nat) := [
  [
    0x300200a00a006, 0x2024004002025, 0x1f00a002022008, 0xc00202000b002, 0x201e00d00201d,
    0x27012002023010, 0x9006026018002, 0x2027004002004, 0x1f00a002012008, 0x700201000d002,
    0x9006002007024, 0x201f00a002002, 0x1008006026018, 0x7002026018002, 0x21007024007025,
    0x0
  ]
]
def hmS7ChunkW_0 : List (List Nat) := [
  [
    0xe028004002005, 0xe00d00b003001, 0x1a017015014012, 0xc028025024021, 0x700100d005006,
    0x300200a004009, 0x100500000800b, 0x9000007029004, 0x2901c01b016011, 0x200400600800c,
    0xa
  ]
]
def hmAvail7Mask_0 : List Nat := [
    0x3ffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmAvail7Mask_1 : List Nat := [
    0xcde30995f4, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmS7ChunkW_1 : List (List Nat) := [
  [
    0x500200400a006, 0x201e00600201d, 0x1f00a002020007, 0x500200e026004, 0x1000a008007006,
    0x2001f01e01d018, 0x400100c026022, 0x200700500b008, 0x900d00600300a, 0x200700a006000,
    0x1e00700201d002, 0xa002020008002, 0x202300c00201f, 0x26018002022010, 0xc004007027004,
    0x2702301901300f, 0x200a00400600c, 0x8
  ]
]
def hmAvail7Mask_2 : List Nat := [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmBound8 : Nat := 32
def hmWitnessIndices8 : List Nat := [
    1, 4, 5, 6, 7, 9, 10, 13, 15, 18, 20, 21, 22, 25, 26, 29, 32, 33, 34, 35, 37, 38, 41, 48,
    52, 72, 75, 96, 100, 112, 124, 128
  ]
def hmSpec8_0 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x800, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf96a4100042450, 0x81fffffc000b03c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_1 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x800, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf96a4100042450, 0x81fffffc000f03c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_2 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x800, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf96a410004a450, 0x81fffffc000f03c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_3 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x800, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf96a452004a450, 0x81fffffc000f03c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_4 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x800, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf96a452064a450, 0x81fffffc000f03c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_5 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0x8800247f066a450, 0xcfff91cc000b038, 0x11f, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_6 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0x8804247f066a450, 0xcfff91cc000b038, 0x11f, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_7 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xc804247f066a450, 0xcfff91cc000b038, 0x11f, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_8 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xc914247f066a450, 0xcfff91cc000b038, 0x11f, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_9 : List Nat × Nat × Nat × List Nat := ([
    0x2, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf96bfff066be58, 0x81109140000103c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_10 : List Nat × Nat × Nat × List Nat := ([
    0x2, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf96bfff066be58, 0x81929140000103c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_11 : List Nat × Nat × Nat × List Nat := ([
    0x2, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf96bfff066be58, 0x81929148000903c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_12 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x40000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0xcf9680000000000, 0xa59ffff8000b03c, 0x7f7, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_13 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x40000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0xcf9680000000000, 0xb5dffff8000b03c, 0x7f7, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_14 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x40000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0xcf9680000000000, 0xb5fffff8000b03c, 0x7f7, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_15 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x40000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0xcf9680000000000, 0xfdfffff8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_16 : List Nat × Nat × Nat × List Nat := ([
    0x80000000000, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf962450046be58, 0x8192fff8000103c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_17 : List Nat × Nat × Nat × List Nat := ([
    0x80000000000, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf962452066be58, 0x8192fff8000103c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_18 : List Nat × Nat × Nat × List Nat := ([
    0x80000000000, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0xcf962452066be58, 0x8192fff8000303c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_19 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0xc000001f0268000, 0xc7bef5f8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_20 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0xc000001f0268000, 0xe7bef5f8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_21 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0xc000001f0268000, 0xefbef5f8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_22 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0xc000001f0268000, 0xeffef7f8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_23 : List Nat × Nat × Nat × List Nat := ([
    0x400000000000000, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0x8f962450006a458, 0x819efff8000303c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_24 : List Nat × Nat × Nat × List Nat := ([
    0x400000000000000, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0x8f962452046a458, 0x819efff8000303c, 0x114, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_25 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x2000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x8000007f0668000, 0xdfded1f8000b030, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_26 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x2000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x8000007f0668000, 0xffded5f8000b030, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_27 : List Nat × Nat × Nat × List Nat := ([
    0x800000000000000, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x80000, [
    0x916245f066a458, 0xc79e9178000303c, 0x117, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_28 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x19006e30600440, 0xdf92ffe8000b000, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_29 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x19006e30600440, 0xff92fff8000b000, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_30 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x20000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x1ff0668000, 0xfd9ed778000a030, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_31 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x20000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x1ff0668000, 0xfd9eff78000a030, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_32 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x80000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x11007e70600440, 0xf59affe80009000, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_33 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x80000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x11007e70600440, 0xf59effe80009000, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_34 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000000, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x3100fe50400c40, 0xe59afff80009000, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_35 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xf163fff066bc40, 0xc59efff8000102c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_36 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xf163fff066bc50, 0xc59efff8000102c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_37 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xf163fff066bc50, 0xe59efff8000902c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_38 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xf163fff066bc50, 0xf59efff8000903c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_39 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xf163fff066bc58, 0xfd9efff8000903c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_40 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xf163fff066bc58, 0xfd9efff8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_41 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xf963fff066bc58, 0xff9efff8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_42 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0x8f963fff066bc58, 0xffdefff8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_43 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0x8f963fff066be58, 0xfffefff8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_44 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xcf963fff066be58, 0xfffefff8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_45 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xcf96bfff066be58, 0xfffffff8000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_46 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xcf96bfff066be5a, 0xfffffffc000b03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_47 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xcf96bfff066be5a, 0xfffffffc000f03c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_48 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x800, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0xd2200, [
    0xcf96bfff066be5a, 0xfffffffc000f83c, 0x7ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_49 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x10006e20000600, 0xff92ffc84520000, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_50 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x10006e20000600, 0xffbaffc84520000, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_51 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x4000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x10006e20000600, 0xffbeffe84520000, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_52 : List Nat × Nat × Nat × List Nat := ([
    0x4, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x20000, [
    0xf473ffe9073f18, 0x4086420410002f, 0x243, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_53 : List Nat × Nat × Nat × List Nat := ([
    0x4, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x20000, [
    0xf473ffe9073f18, 0x40c6430410002f, 0x243, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_54 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x1e1070000, 0xeebef7f8452002f, 0x37f, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_55 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x1e1070000, 0xfebefff8452002f, 0x37f, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_56 : List Nat × Nat × Nat × List Nat := ([
    0x100000000000, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x20000, [
    0xf4618088073f18, 0x240cfff8052002f, 0x243, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_57 : List Nat × Nat × Nat × List Nat := ([
    0x100000000000, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x20000, [
    0xf4619088073f18, 0x240cfff8052002f, 0x243, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_58 : List Nat × Nat × Nat × List Nat := ([
    0x100000000000, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x20000, [
    0xf4619089073f18, 0x240cfff8052002f, 0x243, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_59 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x2000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x5e1070000, 0xfe9ef5784520022, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_60 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x2000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x5e1070000, 0xff9ef7784520022, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_61 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x1, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x20000, [
    0xf4618081071918, 0x241efff8452002e, 0x243, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_62 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x3400fc49000d00, 0xee1efff04520000, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_63 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x3400fc49000d00, 0xee1efff84520000, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_64 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x100000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x3400fc49000d00, 0xee9efff84520000, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_65 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x2, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x20000, [
    0x646191e9071118, 0xe69e6478452002c, 0x247, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_66 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x80000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x10007c69000400, 0xe69efff04520000, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_67 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x80000000000000, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x10007c69000400, 0xe69efff84520000, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_68 : List Nat × Nat × Nat × List Nat := ([
    0x100, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x20000, [
    0xf463fde9073c18, 0x240c6e304120004, 0x2e3, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_69 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf063fde9073c18, 0xe49efff8452002c, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_70 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf463fde9073c18, 0xe59efff8452002c, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_71 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf463fde9073c18, 0xe79efff8452002c, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_72 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf463fde9073d18, 0xef9efff8452002c, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_73 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf463fde9073d18, 0xef9efff8452002e, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_74 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf463fde9073d18, 0xff9efff8452002e, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_75 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf463fde9073d18, 0xff9efff8452002f, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_76 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf463fde9073d18, 0xffbefff8452002f, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_77 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf473fde9073f18, 0xffbefff8452002f, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_78 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf473ffe9073f18, 0xffbffff8452002f, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_79 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf473ffe9073f1c, 0xffbffff8452002f, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_80 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x400, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x72200, [
    0xf473ffe9073f1c, 0xfffffff8452002f, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_81 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x2000000000000, 0x200, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 2, 0x200, [
    0x5e1030000, 0x9edefff845a0002, 0x1ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_82 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x200, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x3a200, [
    0xd631fded031d88, 0x9e9efff845a0001, 0x1ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_83 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x200, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x3a200, [
    0xd631fded031d88, 0x9edefff845a0001, 0x1ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_84 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x200, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x3a200, [
    0xd631fded033d88, 0x9edefff845a0003, 0x1ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_85 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x200, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x3a200, [
    0xd631fded033d88, 0x9fdefff845a0003, 0x1ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_86 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x200, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x3a200, [
    0xd631fded033d8c, 0x9fdefff845a0003, 0x1ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpec8_87 : List Nat × Nat × Nat × List Nat := ([
    0x0, 0x0, 0x200, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, 0x3a200, [
    0xd631fded033d8c, 0x9ffefff845a0003, 0x1ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ])
def hmSpecT8_0 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 5 hmSpec8_5 (FastTree.node 2 hmSpec8_2 (FastTree.node 1 hmSpec8_1 (FastTree.node 0 hmSpec8_0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 hmSpec8_4 (FastTree.node 3 hmSpec8_3 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 8 hmSpec8_8 (FastTree.node 7 hmSpec8_7 (FastTree.node 6 hmSpec8_6 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 10 hmSpec8_10 (FastTree.node 9 hmSpec8_9 FastTree.empty FastTree.empty) FastTree.empty)))
def hmSpecT8_1 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 17 hmSpec8_17 (FastTree.node 14 hmSpec8_14 (FastTree.node 13 hmSpec8_13 (FastTree.node 12 hmSpec8_12 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 16 hmSpec8_16 (FastTree.node 15 hmSpec8_15 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 20 hmSpec8_20 (FastTree.node 19 hmSpec8_19 (FastTree.node 18 hmSpec8_18 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 21 hmSpec8_21 FastTree.empty FastTree.empty)))
def hmSpecT8_2 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 28 hmSpec8_28 (FastTree.node 25 hmSpec8_25 (FastTree.node 24 hmSpec8_24 (FastTree.node 23 hmSpec8_23 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 27 hmSpec8_27 (FastTree.node 26 hmSpec8_26 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 31 hmSpec8_31 (FastTree.node 30 hmSpec8_30 (FastTree.node 29 hmSpec8_29 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 32 hmSpec8_32 FastTree.empty FastTree.empty)))
def hmSpecT8_3 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 39 hmSpec8_39 (FastTree.node 36 hmSpec8_36 (FastTree.node 35 hmSpec8_35 (FastTree.node 34 hmSpec8_34 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 38 hmSpec8_38 (FastTree.node 37 hmSpec8_37 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 42 hmSpec8_42 (FastTree.node 41 hmSpec8_41 (FastTree.node 40 hmSpec8_40 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 43 hmSpec8_43 FastTree.empty FastTree.empty)))
def hmSpecT8_4 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 50 hmSpec8_50 (FastTree.node 47 hmSpec8_47 (FastTree.node 46 hmSpec8_46 (FastTree.node 45 hmSpec8_45 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 49 hmSpec8_49 (FastTree.node 48 hmSpec8_48 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 53 hmSpec8_53 (FastTree.node 52 hmSpec8_52 (FastTree.node 51 hmSpec8_51 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 54 hmSpec8_54 FastTree.empty FastTree.empty)))
def hmSpecT8_5 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 61 hmSpec8_61 (FastTree.node 58 hmSpec8_58 (FastTree.node 57 hmSpec8_57 (FastTree.node 56 hmSpec8_56 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 60 hmSpec8_60 (FastTree.node 59 hmSpec8_59 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 64 hmSpec8_64 (FastTree.node 63 hmSpec8_63 (FastTree.node 62 hmSpec8_62 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 65 hmSpec8_65 FastTree.empty FastTree.empty)))
def hmSpecT8_6 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 72 hmSpec8_72 (FastTree.node 69 hmSpec8_69 (FastTree.node 68 hmSpec8_68 (FastTree.node 67 hmSpec8_67 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 71 hmSpec8_71 (FastTree.node 70 hmSpec8_70 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 75 hmSpec8_75 (FastTree.node 74 hmSpec8_74 (FastTree.node 73 hmSpec8_73 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 76 hmSpec8_76 FastTree.empty FastTree.empty)))
def hmSpecT8_7 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 83 hmSpec8_83 (FastTree.node 80 hmSpec8_80 (FastTree.node 79 hmSpec8_79 (FastTree.node 78 hmSpec8_78 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 82 hmSpec8_82 (FastTree.node 81 hmSpec8_81 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 86 hmSpec8_86 (FastTree.node 85 hmSpec8_85 (FastTree.node 84 hmSpec8_84 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 87 hmSpec8_87 FastTree.empty FastTree.empty)))
def hmSpecT8_8 : FastTree (List Nat × Nat × Nat × List Nat) := (FastTree.node 44 hmSpec8_44 (FastTree.node 22 hmSpec8_22 (FastTree.node 11 hmSpec8_11 hmSpecT8_0 hmSpecT8_1) (FastTree.node 33 hmSpec8_33 hmSpecT8_2 hmSpecT8_3)) (FastTree.node 66 hmSpec8_66 (FastTree.node 55 hmSpec8_55 hmSpecT8_4 hmSpecT8_5) (FastTree.node 77 hmSpec8_77 hmSpecT8_6 hmSpecT8_7)))
def hmSpecT8Root : FastTree (List Nat × Nat × Nat × List Nat) := hmSpecT8_8
def hmSubTree8W_0 : List (List Nat) := [
  [
    0xa00201401e006, 0x206100d00205d, 0x5a020002065012, 0x2900205c026002, 0x207c02d00205f,
    0x7a03300206802e, 0x3600206c035002, 0x206a037002069, 0x6203b00206d03a, 0x3f00208003e002,
    0x206404000206e, 0x6b048002063041, 0x1d006066049002, 0x205d00a002009, 0x7c02d00206b02b,
    0x3500206c033002, 0x206903600207a, 0x8003e00206603b, 0x1c006064040002, 0x205d026002004,
    0x7703e00206b02b, 0x7002064040002, 0x400704900700a, 0x400200801d006, 0x206100d002063,
    0x8002d00205f029, 0x3500207a033002, 0x207c03600206c, 0x201c00606e037, 0x3700205f020002,
    0x700400700206e, 0x1b006002049, 0x703b00702d007, 0x200801d006006, 0x6803000205a006,
    0x3400207a033002, 0x206103b00206d, 0x5f04100206e03f, 0x1c006063049002, 0x2063020002002
  ],
  [
    0x3b00700207a033, 0x201c006029007, 0x33002063020002, 0x204900700207a, 0x200d00703b007,
    0x3300700001b006, 0x4b007004007
  ]
]
def hmSubTree8W_1 : List (List Nat) := [
  [
    0x801d006000005, 0x3700205a020002, 0x206d03a002068, 0x6404000206e03f, 0x4800205f041002,
    0x606a04b00206b, 0x5f02000200201c, 0x700206e037002, 0x1c00600a00703b, 0x206b02b002002,
    0x48007002064040, 0x2900704b007002, 0x700001b006002, 0x200101b006040, 0x706b007064040,
    0x1b00600200d, 0x101b006040007, 0x6b007064040002, 0x4a007004007
  ]
]
def hmSubTree8W_2 : List (List Nat) := [
  [
    0x701d006001005, 0x2d002068029002, 0x206a037002069, 0x6d03f00207703e, 0x48002064040002,
    0x200201c00606b, 0x7c03e00206902d, 0x3400704a007002, 0x3000200201c006, 0x206d03f002068,
    0x2b007002004007, 0x1b00600204b007, 0x600702d007000, 0x700001b006002, 0x700200a00702d,
    0xf007026
  ]
]
def hmSubTree8W_3 : List (List Nat) := [
  [
    0x601d006002005, 0x3000205f029002, 0x207a03300206d, 0x6104900206e037, 0x1c00606304a002,
    0x206d030002001, 0x202000702b007, 0x6d00700001b006, 0x1b006002012007, 0xf00706d007000,
    0x700001b006002, 0x600204100706d, 0x703300700001b, 0x1b006002004, 0x703b00706d007,
    0x1c006002022, 0x101c006040007, 0x68007064040002, 0x2200200201c006, 0x7064040002068,
    0x200201c00606d, 0x6d030002068022, 0x301c00606e007, 0x3f00206e020002, 0x706404000206d,
    0x200501c00606a, 0x6a02900206e020, 0x3f002068037002, 0x706404000206d, 0x1d00706b
  ]
]
def hmSubTree8W_4 : List (List Nat) := [
  [
    0x1c006002003005, 0x1c006033007000, 0x1c00606d007000, 0x206d030002002, 0x606e00707a033,
    0x6d03000200301c, 0x3700207a033002, 0x1c00605f00706e, 0x205f029002004, 0x7a03300206d030,
    0x6300706e037002, 0x3000200301c006, 0x207a03300206d, 0x706100706e037, 0x1c006002016,
    0x101c006040007, 0x68007064040002, 0x2200200201c006, 0x7064040002068, 0x200201c00606d,
    0x6d030002068022, 0x301c00606e007, 0x3f00206e020002, 0x706404000206d, 0x200501c00606a,
    0x6a02900206e020, 0x3f002068037002, 0x706404000206d, 0x1500706b
  ]
]
def hmSubTree8W_5 : List (List Nat) := [
  [
    0x600201401e006, 0x206800a002076, 0x6e01200207c011, 0x1600205a015002, 0x205e01c002079,
    0x6701e00205f01d, 0x2000207001f002, 0x206c021002073, 0x6d02600206b022, 0x3f002071029002,
    0x2080040002072, 0x7b04900206a048, 0x1d00607804b002, 0x207c011002008, 0x5e01c002079016,
    0x1f00206701e002, 0x206c021002070, 0x8004000206b022, 0x2100200101c006, 0x703b00700206c,
    0x1d00600d007048, 0x207c011002008, 0x5e01c002079016, 0x1f00206701e002, 0x206c021002070,
    0x8004000206b022, 0x1c00200201c006, 0x206c021002064, 0x204b00703f007, 0x2100700001b006,
    0x6004007048007, 0x7c01100200701d, 0x1f002079016002, 0x205a02000205b, 0x8004000206b022,
    0x1c00605f041002, 0x207c011002003, 0x5f02000206401f, 0x2000200101b006, 0x703b00700205f
  ],
  [
    0x1c00600a00705b, 0x205a022002002, 0xd00700205f041, 0x48007004007002, 0x700001b006002,
    0x200101b00605a, 0x705f00705a022, 0x3700704b
  ]
]
def hmSubTree8W_6 : List (List Nat) := [
  [
    0x701d006005005, 0x1600207c011002, 0x205b01f002079, 0x6b02200205a020, 0x41002080040002,
    0x200301c00605f, 0x6401f00207c011, 0x1b00605f020002, 0x205f020002001, 0x705b00703b007,
    0x200301c006006, 0x6401f00207c011, 0x1b00605f020002, 0x205f020002001, 0x207000703b007,
    0x5f00700001a006, 0x200a00705b007, 0x5a00700001b006, 0x2200200101b006, 0x4800705f00705a,
    0x700001b006002, 0x200101b00605a, 0x705f00705a022, 0x2e00704b
  ]
]
def hmSubTree8W_7 : List (List Nat) := [
  [
    0x701d006006005, 0x2000205b011002, 0x206a02e00205a, 0x64040002068037, 0x4800205f041002,
    0x200201c00606b, 0x5f020002064011, 0x1100200101b006, 0x704b007002064, 0x1c00602200703b,
    0x2064011002002, 0x101b00605f020, 0x700205f020002, 0x600204b007004, 0x701100700001a,
    0x600201600703b, 0x601100700001b, 0x705f00700001b, 0x1b006002006, 0x1b006011007,
    0x202600705f007, 0x1100700001b006, 0x5f00700001b006, 0x3a00700a007
  ]
]
def hmSubTree8W_8 : List (List Nat) := [
  [
    0x601d006007005, 0x2000205f01d002, 0x206c02100206e, 0x7302900205a022, 0x1c00607b049002,
    0x206c021002001, 0x201200703a007, 0x2100700001b006, 0x1b00600200f007, 0xd007021007000,
    0x700001b006002, 0x600204100705a, 0x702100700001b, 0x1b006002004, 0x703b00705a007,
    0x1c006002030, 0x1c006021007, 0x201c00605a007, 0x2200206c021002, 0x1c00606e00705a,
    0x206c021002002, 0x607300705a022, 0x7302000200401c, 0x2200206c021002, 0x706e02900205a,
    0x200501c00607b, 0x5a02200206c021, 0x3f00206e037002, 0x707b049002073, 0x3400705f
  ]
]
def hmSubTree8W_9 : List (List Nat) := [
  [
    0x300201401e006, 0x203e006002064, 0x4000a00207a009, 0xc00207700b002, 0x203600f00207c,
    0x35012002080011, 0x1e00203f01c002, 0x203401f002067, 0x5e021002033020, 0x24002037023002,
    0x202e025002041, 0x6c02700202d026, 0x1d006030028002, 0x2077003002008, 0x7c011002040006,
    0x1c00203e015002, 0x202d01d002067, 0x2b01f00205e01e, 0x600200201c006, 0x207c02d00203e,
    0x7048007026007, 0x200801d00603b, 0x3e006002064003, 0x1100203600f002, 0x202d026002030,
    0x4003400207a033, 0x1c00606c035002, 0x2064011002002, 0x48007002040022, 0x1b006002077007,
    0x7c007033007000, 0x601d00603a007, 0x1c00207a009002, 0x2033020002064, 0x67023002037021,
    0x1c00602e025002, 0x207a033002001, 0x203f007041007, 0x1c00700001b006, 0x1b00600203b007
  ],
  [0x3a007033007000, 0x70007]
]
def hmSubTree8W_10 : List (List Nat) := [
  [
    0x601d006009005, 0x1c00207c011002, 0x206701e00205e, 0x6c02100207001f, 0x1c006040022002,
    0x206c021002001, 0x206000702b007, 0x2100700001b006, 0x1b006002030007, 0x34007021007000,
    0x700001b006002, 0x6f007048007021, 0x1100200601d006, 0x206701c00207c, 0x3a01f00205e01e,
    0x3e002040022002, 0x200101c006077, 0xa00700207c03e, 0x1b006002060007, 0x3000703e007000,
    0x700001b006002, 0x600207000701c, 0x703e00700001b, 0x1b006002034, 0x704800703e007,
    0x69
  ]
]
def hmSubTree8W_11 : List (List Nat) := [
  [
    0x601d00600a005, 0xf00203e006002, 0x208002d002036, 0x6c03500207a033, 0x1c006064040002,
    0x207a033002001, 0x202200703b007, 0x4000700001b006, 0x1b00600201d007, 0x16007033007000,
    0x700001b006002, 0x6002015007040, 0x703300700001b, 0x1b006002070, 0x706f007040007,
    0x1c00600205b, 0x101c006009007, 0x3300705e009002, 0x900200101c006, 0x1c00601c00707a,
    0x207a009002003, 0x3302000206401c, 0x301c006021007, 0x1c00207a009002, 0x7033020002064,
    0x200501c006023, 0x6401c00207a009, 0x21002033020002, 0x7067023002037, 0x4b007025
  ]
]
def hmSubTree8W_12 : List (List Nat) := [
  [
    0x2b00201201e006, 0x207c02d002081, 0x8203000206802e, 0x3400206c033002, 0x207a03500206b,
    0x6a037002069036, 0x3b00207203a002, 0x208003e002062, 0x6404000207803f, 0x4800205f041002,
    0x2066049002079, 0x601d00605d04b, 0x3300207f02d002, 0x207a035002079, 0x8003e002069036,
    0x1c006064040002, 0x2064040002001, 0x706f00707f007, 0x200601d00607e, 0x7a033002081030,
    0x3500207e034002, 0x208204800207c, 0x101c00605d04b, 0x700207a035002, 0x6002078007068,
    0x703500700001b, 0x1d00607d007072, 0x207f02d002006, 0x7a035002079033, 0x3e002069036002,
    0x6064040002080, 0x6404000200101c, 0x7700707d007002, 0x700001b006002, 0x6002070007033,
    0x704000700001b, 0x7500706f
  ]
]
def hmSubTree8W_13 : List (List Nat) := [
  [
    0x601d00600c005, 0x33002081030002, 0x207e03400207a, 0x8204800207c035, 0x1c00605d04b002,
    0x207a035002001, 0x206b007068007, 0x3500700001b006, 0x1b00600206a007, 0x78007035007000,
    0x700001b006002, 0x74007072007035, 0x3000200601d006, 0x207a033002081, 0x82048002068034,
    0x4b002061049002, 0x200101c00605d, 0x74007002062049, 0x1b00600206a007, 0x78007049007000,
    0x700001b006002, 0x6002072007049, 0x703300700001b, 0x1b00600207e, 0x7075007033007,
    0x6e
  ]
]
def hmSubTree8W_14 : List (List Nat) := [
  [
    0x601d00600d005, 0x4000206e03b002, 0x205f041002064, 0x66049002079048, 0x1c00605d04b002,
    0x2079048002002, 0x8200700205d04b, 0x201c00607f007, 0x4b002079048002, 0x207200700205d,
    0x207d007082007, 0x4b00700001b006, 0x4b00200101b006, 0x7400704800705d, 0x700001b006002,
    0x6002081007040, 0x704000700001b, 0x1b00600207e, 0x7075007040007, 0x6d
  ]
]
def hmSubTree8W_15 : List (List Nat) := [
  [
    0x1c00600200e005, 0x1c00604b007000, 0x705d04b002001, 0x200201c006033, 0x5d04b00207a033,
    0x301c006048007, 0x4800207a033002, 0x705d04b002082, 0x200201c006034, 0x5d04b00207a033,
    0x207b007030007, 0x3b00700001c006, 0x3b00200101c006, 0x1c00604900705f, 0x205f03b002002,
    0x604b007061049, 0x6603b00200201c, 0x40007062049002, 0x3b00200401c006, 0x2064040002082,
    0x7904b002066049, 0x2076007041007, 0x4b00700001c006, 0x4b00200101c006, 0x1c00603300705d,
    0x207a033002002, 0x604800705d04b, 0x7a03300200301c, 0x4b002082048002, 0x1c00603400705d,
    0x207a033002002, 0x703000705d04b, 0x73
  ]
]
def hmSubTree8W_16 : List (List Nat) := [
  [
    0x300201301e006, 0x2063004002064, 0x5e009002066006, 0xb00205d00a002, 0x203a00c00203f,
    0x3001100205c00d, 0x2000205f012002, 0x203e026002065, 0x8002d002061029, 0x3400207a033002,
    0x206c035002040, 0x62041002069036, 0x300200901d006, 0x2063004002064, 0x3f00b00205e009,
    0xd00203a00c002, 0x203001100205f, 0x7a033002061029, 0x300200301c006, 0x203a00c002064,
    0x48007002030011, 0x6016007041007, 0x6400300200801d, 0x900203e006002, 0x206c00b00207a,
    0x3001100203a00c, 0x3400202d022002, 0x200101c006040, 0x3a00700207a009, 0x1b00600207c007,
    0x70007009007000, 0x701d00600f007, 0xf00205b003002, 0x203001100205d, 0x6902d00205c020,
    0x3e002040034002, 0x200201c006077, 0x5d02200205c020, 0x8000700f007002, 0x2000200201c006
  ],
  [
    0x205d02200205c, 0xf00700200a007, 0x1b006002070007, 0x1b006003007000, 0x7077003002001,
    0x3b007026007011, 0x0
  ]
]
def hmSubTree8W_17 : List (List Nat) := [
  [
    0x601d006010005, 0x9002064003002, 0x206c00b00207a, 0x3001100203b00c, 0x1c006040022002,
    0x207a009002001, 0x207c00703a007, 0x900700001b006, 0x1b006002070007, 0x5b007040007000,
    0x700001b006002, 0x1d007048007009, 0x300200601d006, 0x207a009002064, 0x3b00c00206c00b,
    0x22002030011002, 0x200101c006040, 0x3a00700207a009, 0x1b006002060007, 0x7c007009007000,
    0x700001b006002, 0x6002070007009, 0x704000700001b, 0x1b00600205b, 0x7048007009007,
    0x15
  ]
]
def hmSubTree8W_18 : List (List Nat) := [
  [
    0x601d006011005, 0x1100205d00f002, 0x205c02000205b, 0x6404000207703e, 0x1c00605f041002,
    0x205b011002002, 0x48007002040022, 0x201c00601d007, 0x20002064011002, 0x200101b00605f,
    0x48007002064011, 0x1a006002004007, 0x3b007011007000, 0x1b006002016007, 0x1b006040007000,
    0x7040022002001, 0x6002015007011, 0x601100700001b, 0x705f00700001b, 0x1b006002006,
    0x1b006011007, 0x202600705f007, 0x1100700001b006, 0x5f00700001b006, 0x4900700a007
  ]
]
def hmSubTree8W_19 : List (List Nat) := [
  [
    0xf00201201e006, 0x208001100207e, 0x82015002065012, 0x1d00206701c002, 0x205e01e00205d,
    0x5c02000205b01f, 0x3b00207903a002, 0x207703e002081, 0x7c04000206d03f, 0x48002062041002,
    0x206604900206b, 0x701d00606a04b, 0x1d00206701c002, 0x205e01e00205d, 0x6202000207001f,
    0x4b002076048002, 0x200301c006079, 0x6401f00205e01e, 0x1b006079048002, 0x2079048002001,
    0x705b007071007, 0x1d00607f007065, 0x206701c002007, 0x5e01e00205d01d, 0x2000207001f002,
    0x2076048002062, 0x301c00607904b, 0x1f00205e01e002, 0x6079048002064, 0x7904800200101b,
    0x5b007071007002, 0x301c00605c007, 0x1f00205e01e002, 0x6079048002064, 0x7904800200101b,
    0x70007071007002, 0x700001a006002, 0x6500705b007048, 0x601d00607d007, 0x3e00207903a002
  ],
  [
    0x206d03f00207c, 0x6204900206b048, 0x1c00605d04b002, 0x207f049002002, 0x8200700207904b,
    0x1b006002071007, 0x8100703e007000, 0x700001b006002, 0x5f00707e00703e, 0x0
  ]
]
def hmSubTree8W_20 : List (List Nat) := [
  [
    0x601d006013005, 0x1c002080011002, 0x205e01e00205d, 0x7703e00205b01f, 0x1c00607c040002,
    0x207c03e002001, 0x206400706d007, 0x3e00700001b006, 0x1b006002060007, 0x7000701c007000,
    0x700001b006002, 0x7500705f00703e, 0x0
  ]
]
def hmSubTree8W_21 : List (List Nat) := [
  [
    0x601d006014005, 0x1c00207f015002, 0x205d01d002064, 0x7604800207001e, 0x1c00607904b002,
    0x206401e002002, 0x101b006079048, 0x700206401e002, 0x5c00707100705b, 0x1e00200201c006,
    0x6079048002064, 0x6401e00200101b, 0x7600705b007002, 0x700001a006002, 0x6600707100701e,
    0x700001b006002, 0x700001b006048, 0x600206500701e, 0x604b00700001b, 0x5d04b00200101b,
    0x205f007048007, 0x1c00700001b006, 0x1c00200101b006, 0x7500701e00705d, 0x73007
  ]
]
def hmSubTree8W_22 : List (List Nat) := [
  [
    0x601d006015005, 0x1c00207f015002, 0x205f01d002064, 0x7b049002076048, 0x1c00607904b002,
    0x206401c002002, 0x5f00700205d01d, 0x201c006081007, 0x1d00206401c002, 0x205c00700205d,
    0x207e00705f007, 0x4800700001b006, 0x1b006002062007, 0x66007048007000, 0x700001b006002,
    0x6002065007048, 0x701c00700001b, 0x600206e007075, 0x603a00700001c, 0x7f03a00200101c,
    0x101c00604b007, 0x3e00707903a002, 0x3a00200301c006, 0x207c03e002079, 0x603f00706b04b,
    0x7d03a00200401c, 0x3f00207c03e002, 0x705d04b00207f, 0x61007048
  ]
]
def hmSubTree8W_23 : List (List Nat) := [
  [
    0x300201201e006, 0x2065004002064, 0x5d00a002066006, 0x1100206100d002, 0x205c02000205b,
    0x5f029002062026, 0x3000207702d002, 0x207a03300206b, 0x6903600206c035, 0x3e00206a037002,
    0x2060040002080, 0x701d006063041, 0x11002049003002, 0x206a02900205b, 0x6b03000206902d,
    0x4000207703e002, 0x200201c006064, 0x6902d00203e006, 0x48007026007002, 0x601d00600f007,
    0x4002064003002, 0x206100d002063, 0x5f029002030011, 0x1c00607a033002, 0x2064011002002,
    0x101b00605f020, 0x7002064011002, 0x49007004007048, 0x300200201c006, 0x2030011002077,
    0x4800700205b007, 0x2200703b007
  ]
]
def hmSubTree8W_24 : List (List Nat) := [
  [
    0x601d006017005, 0x4002064003002, 0x206100d002063, 0x5f029002030011, 0x1c00607a033002,
    0x2077003002002, 0x48007002030011, 0x201c006041007, 0x20002064011002, 0x200101b00605f,
    0x48007002064011, 0x1a006002041007, 0x4007011007000, 0x1b006002049007, 0x1b006003007000,
    0x7077003002001, 0x1600703b007011, 0x300200501d006, 0x205b011002077, 0x6a02900206b022,
    0x1c006064040002, 0x2077003002002, 0x5b007002064011, 0x1b00600200a007, 0x30007003007000,
    0x700001b006002, 0x7002034007003, 0x1d007048
  ]
]
def hmSubTree8W_25 : List (List Nat) := [
  [
    0xf00201201e006, 0x207c01100207e, 0x8201500207b012, 0x1c002079016002, 0x205d01d002067,
    0x7001f00205e01e, 0x21002073020002, 0x207202200206c, 0x8004000208103b, 0x4800207f041002,
    0x207d049002076, 0x801d00607804b, 0x12002080011002, 0x205e01e00207e, 0x5c02000205b01f,
    0x4100207c040002, 0x6079048002081, 0x7904800200101c, 0x6e007071007002, 0x701d006066007,
    0x1c002079016002, 0x207001e002064, 0x7202200206c021, 0x4b002076048002, 0x200201c006078,
    0x7904800206401e, 0x4800200101b006, 0x7071007002079, 0x1c00605c00706e, 0x206401e002002,
    0x101b006079048, 0x700206401e002, 0x600207100705b, 0x704800700001a, 0x7400706600706e,
    0x1600200601d006, 0x206c021002079, 0x7604800205d022, 0x4b00207f049002, 0x200101c006078
  ],
  [
    0x73007002082049, 0x1b00600206b007, 0x6a007049007000, 0x700001b006002, 0x5f007066007048,
    0x0
  ]
]
def hmSubTree8W_26 : List (List Nat) := [
  [
    0x601d006019005, 0x1c00207c011002, 0x205e01e00205d, 0x6c02100207401f, 0x1c006080040002,
    0x206c021002001, 0x2064007069007, 0x2100700001b006, 0x1b006002060007, 0x5b007040007000,
    0x700001b006002, 0x7500705f007021, 0x1100200501d006, 0x205e01e002080, 0x7c04000205b01f,
    0x1c006079048002, 0x2079048002001, 0x2064007071007, 0x4800700001b006, 0x1b006002060007,
    0x70007048007000, 0x700001b006002, 0x600205f007048, 0x704800700001b, 0x6200706e
  ]
]
def hmSubTree8W_27 : List (List Nat) := [
  [
    0x300201101e006, 0x2072004002069, 0x5d00f00207800d, 0x1600207c011002, 0x206701c002079,
    0x5b01f00205e01e, 0x2200205c020002, 0x206a02900206b, 0x7103700204902d, 0x3f00207703e002,
    0x6080040002076, 0x7700300200601d, 0x1c00207c011002, 0x205e01e002067, 0x2d02200206401f,
    0x2d00200101c006, 0x704900700207c, 0x1d00600a00705b, 0x2064003002005, 0x5c02000205d00f,
    0x3e00206902d002, 0x200101c00607c, 0x49007002064003, 0x1b006002015007, 0x26007003007000,
    0x501d006030007, 0xf002064003002, 0x205c02000205d, 0x7c03e00206902d, 0x300200101c006,
    0x7049007002064, 0x1b006002016, 0x2015007003007, 0x300700001b006, 0x6034007026007,
    0x5d00f00200401d, 0x2d00205c020002, 0x207c03e002069, 0x1600700201d007, 0x7002015007002
  ],
  [0x48007026]
]
def hmSubTree8W_28 : List (List Nat) := [
  [
    0x600201101e006, 0x207900a002066, 0x7801600207f015, 0x1d00206401c002, 0x206c02100205f,
    0x67023002065022, 0x2600206f025002, 0x2082030002071, 0x7603400207a033, 0x49002081048002,
    0x607e04b00207b, 0x6702300200601d, 0x3000205e025002, 0x207a033002082, 0x8104800207e034,
    0x2300200101c006, 0x705b00700206c, 0x1d006062007071, 0x2082015002006, 0x5f01d00206401c,
    0x2300206c021002, 0x607b04900206f, 0x6c02300200101c, 0x6500705b007002, 0x72007066007002,
    0x3000200501d006, 0x207a033002082, 0x81048002079034, 0x1c006062049002, 0x207a033002001,
    0x207e007072007, 0x4900700001b006, 0x1b006002076007, 0x71007049007000, 0x5d007
  ]
]
def hmSubTree8W_29 : List (List Nat) := [
  [
    0x501d00601c005, 0x33002082030002, 0x207903400207a, 0x62049002081048, 0x4900200101c006,
    0x7073007002062, 0x1b006002072, 0x207e007033007, 0x4900700001b006, 0x1b006002076007,
    0x71007049007000, 0x501d00605c007, 0x2100206401c002, 0x2067023002062, 0x7a033002072025,
    0x3300200101c006, 0x707100700207a, 0x1b00600205e, 0x205d007033007, 0x3300700001b006,
    0x1b00600205c007, 0x6900701c007000, 0x700001b006002, 0x7500705b007033, 0x0
  ]
]
def hmSubTree8W_30 : List (List Nat) := [
  [
    0xf00201201e006, 0x207c01100207f, 0x8201500207b012, 0x1c002079016002, 0x205d01d002067,
    0x7001f00205e01e, 0x21002073020002, 0x2072022002069, 0x6f02400206c023, 0x41002080040002,
    0x207e049002081, 0x701d00607804b, 0x1e002080011002, 0x205b01f00205e, 0x7c04000206c024,
    0x49002081041002, 0x200201c006066, 0x6c02400206401e, 0x7300705b007002, 0x601d00605c007,
    0x1e00207c011002, 0x207401f00205e, 0x6c02400206b023, 0x1c006080040002, 0x206c023002001,
    0x2070007069007, 0x4000700001b006, 0x606200705b007, 0x7901600200601d, 0x2200206c021002,
    0x206f023002072, 0x7804b002064024, 0x2400200101c006, 0x705b007002064, 0x1b00600206a,
    0x205c007024007, 0x2400700001b006, 0x61007066007
  ]
]
def hmSubTree8W_31 : List (List Nat) := [
  [
    0x601d00601e005, 0x1e00207c011002, 0x207401f00205e, 0x6c02400206b023, 0x1c006080040002,
    0x206c023002001, 0x2064007069007, 0x2300700001b006, 0x1b006002060007, 0x70007023007000,
    0x700001b006002, 0x6500705b007040, 0x1600200601d006, 0x206c021002079, 0x6f023002072022,
    0x4b002064024002, 0x200101c006078, 0x5b007002064024, 0x1b00600206b007, 0x5d007024007000,
    0x700001b006002, 0x600206a007024, 0x702400700001b, 0x1b00600205c, 0x7066007024007,
    0x63
  ]
]
def hmSubTree8W_32 : List (List Nat) := [
  [
    0x600201101e006, 0x207900a00207e, 0x7801600207f015, 0x1d00206001c002, 0x207001e002074,
    0x65022002069021, 0x2400206c023002, 0x206f025002064, 0x82030002062026, 0x48002076034002,
    0x606604b002081, 0x6501c00200601d, 0x2100206101e002, 0x2066023002062, 0x72025002070024,
    0x7500705b007002, 0x1500200501d006, 0x206401c002082, 0x7001e00207501d, 0x1c00606c024002,
    0x2064024002001, 0x206300705b007, 0x606b00705f007, 0x6101e00200501d, 0x3000206c024002,
    0x2079034002082, 0x201c006081048, 0x2400206101e002, 0x705f00700206c, 0x200201c00607e,
    0x6c02400206101e, 0x700205b007002, 0x600207600705f, 0x602400700001b, 0x6c02400200101b,
    0x707500701e007, 0x5d
  ]
]
def hmSubTree8W_33 : List (List Nat) := [
  [
    0x501d006020005, 0x1c002082015002, 0x207501d002064, 0x6c02400207001e, 0x1500200201c006,
    0x205d01d002082, 0x205b007074007, 0x2400700001b006, 0x1b006002061007, 0x63007024007000,
    0x6a00705f007002, 0x0
  ]
]
def hmSubTree8W_34 : List (List Nat) := [
  [
    0x600201201e006, 0x207800a002066, 0x8101600207c00b, 0x1e00206301c002, 0x206c021002061,
    0x67023002065022, 0x25002064024002, 0x206202600206f, 0x82030002060027, 0x35002079034002,
    0x207e04800207a, 0x801d00607504b, 0x1e00207c00b002, 0x2064024002061, 0x82030002060027,
    0x35002079034002, 0x608104800207a, 0x6101e00200301c, 0x27002064024002, 0x705f00700206c,
    0x1d00605c007076, 0x207c00b002008, 0x6101e00206501c, 0x23002062021002, 0x206402400205d,
    0x7a035002060027, 0x3500200101c006, 0x707600700207a, 0x1b00600205e, 0x705b007035007,
    0x200601d006072, 0x5d01c00207c00b, 0x2400206101e002, 0x206c027002064, 0x101c00607a035,
    0x700206401c002, 0x6002070007063, 0x703500700001b, 0x1b00600205b, 0x705f007035007
  ],
  [0x6b]
]
def hmSubTree8W_35 : List (List Nat) := [
  [
    0x600201f01f006, 0x307800a00205c, 0xc00205f04100b, 0x206100d002077, 0x8001100207f00f,
    0x15002063012002, 0x2082016002081, 0x5d01d00205b01c, 0x1f00206701e002, 0x3065020002064,
    0x2200206902d021, 0x6f03e023003066, 0x25002070024002, 0x206b02600205e, 0x6002800206c027,
    0x30002062029002, 0x2079034002072, 0x7c03600207a035, 0x3f00206a037002, 0x607e04800207d,
    0x8100600201501e, 0x1500207900a002, 0x208201600207f, 0x6501d00205b01c, 0x1f00206001e002,
    0x2063020002064, 0x66022002069021, 0x24002067023002, 0x206f02500205e, 0x6c027002072026,
    0x29002070028002, 0x207e030002061, 0x6b048002078034, 0x1e00200801d006, 0x206301f002067,
    0x6c027002064024, 0x30002061028002, 0x2079034002082, 0x301c006081048, 0x34002082030002
  ],
  [
    0x2081048002079, 0x705f00707e007, 0x1e00607b00705c, 0x2066006002014, 0x5e00b00205d00a,
    0xd00205b00c002, 0x205f00f00205c, 0x6501200207c011, 0x2000206401f002, 0x206b026002063,
    0x61029002060028, 0x3000208002d002, 0x2079034002082, 0x7703600207a035, 0x4100206f03e002,
    0x200701d006062, 0x7700c00207a00b, 0x16002080011002, 0x206401f002079, 0x6f02800206b022,
    0x15007048007002, 0x1401e00602e007, 0x1100208100f002, 0x207b01200207c, 0x79016002082015,
    0x1d00206001c002, 0x206701e002066, 0x6502000206401f, 0x2200205d021002, 0x205e02300206b,
    0x69025002070024, 0x27002072026002, 0x206f02800206c, 0x7f04100206a029, 0x1100200701d006,
    0x206701e00207c, 0x5e02400206401f, 0x2800206c027002, 0x606204100206f, 0x6204100200101c
  ],
  [
    0x5b00707b007002, 0x601d00605c007, 0x21002079016002, 0x206502200206c, 0x6f025002067023,
    0x7002062026002, 0x705c00700206a, 0x7600705f
  ]
]
def hmSubTree8W_36 : List (List Nat) := [
  [
    0x1501e006023005, 0xa00205d006002, 0x207a00b002079, 0x8200f00207700c, 0x15002080011002,
    0x203401c00203e, 0x6701e00206601d, 0x2000206401f002, 0x205e021002035, 0x2e02300202d022,
    0x25002037024002, 0x206b026002041, 0x6002800206c027, 0x1d00607c036002, 0x205d00a002009,
    0x6b02600206600f, 0x3000208002d002, 0x2079034002082, 0x6903600207a035, 0x700207c03e002,
    0x1d00605b007016, 0x2066006002009, 0x3702100205d00a, 0x25002067023002, 0x203e02600205e,
    0x7a03500208002d, 0x1c00607c036002, 0x206c021002003, 0x5d026002066022, 0x2100200101b006,
    0x702e00700206c, 0x1c00606f00700f, 0x206600f002003, 0x7c03e00205d026, 0x7002015007002,
    0x48007069007006, 0x4007
  ]
]
def hmSubTree8W_37 : List (List Nat) := [
  [
    0x1001e006024005, 0xc00207600b002, 0x2080011002077, 0x6401e00206501c, 0x2100206301f002,
    0x206b023002062, 0x72025002067024, 0x2800206c027002, 0x207c02d002061, 0x7d03600207a035,
    0x1d00607f03e002, 0x207c011002005, 0x5e01e00205d01c, 0x3e00206401f002, 0x200101c006077,
    0x7600700207c03e, 0x606900705f007, 0x6401c00200401d, 0x23002062021002, 0x207202500206f,
    0x5c00700205d007, 0x401d006070007, 0x3500207f02d002, 0x206903600207a, 0x6f00700208003e,
    0x700207b007002, 0x7500705b007076, 0x600200b01e006, 0x207b00d002076, 0x7f01500207d012,
    0x1d00206401c002, 0x206302000205f, 0x6702300206c021, 0x2900206f025002, 0x200301d006061,
    0x6302000205f00d, 0x7002061029002, 0x1d00603f007004, 0x205f00d002003, 0x61029002063020
  ],
  [
    0x700200f007002, 0x600202e007004, 0x601c00700001c, 0x6401c00200101c, 0x7041007076007,
    0x4b
  ]
]
def hmSubTree8W_38 : List (List Nat) := [
  [
    0x6022005025005, 0x7c00b00200601d, 0x1e00205d01c002, 0x2064024002061, 0x7a03500206c027,
    0x3500200101c006, 0x707600700207a, 0x1b00600205e, 0x207000701c007, 0x3500700001b006,
    0x1b00600205b007, 0x5f007035007000, 0x607400706a007, 0x5c00400201501e, 0xc00207a00b002,
    0x207800d002077, 0x8101200208200f, 0x1c002066015002, 0x205d01d002036, 0x5b01f00206701e,
    0x24002065020002, 0x206c02700205e, 0x6a029002069028, 0x3700207602d002, 0x206f03e002072,
    0x7e04100207503f, 0x40007
  ]
]
def hmSubTree8W_39 : List (List Nat) := [
  [
    0x6021005026005, 0x6101e00200501d, 0x3000206c024002, 0x2079034002082, 0x201c006081048,
    0x2400206101e002, 0x705f00700206c, 0x200201c006078, 0x6c02400206101e, 0x700205b007002,
    0x600207200705f, 0x602400700001b, 0x6c02400200101b, 0x207e00701e007, 0x2400700001b006,
    0x2400200101b006, 0x7600701e00706c, 0x700001b006002, 0x200101b006024, 0x701e00706c024,
    0x7300705c007075, 0x400201801e006, 0x203e00600207e, 0x7a00b00207900a, 0xf00207800d002,
    0x2081012002082, 0x62016002066015, 0x1d00205d01c002, 0x206701e002036, 0x6502000203401f,
    0x2041035021003, 0x37023003040022, 0x205e02400206a, 0x2d02600206b025, 0x2800206c027002,
    0x2072029002030, 0x300707503f
  ]
]
def hmSubTree8W_40 : List (List Nat) := [
  [
    0xf01e006027005, 0xf00207200d002, 0x207c01100205d, 0x6701c002079016, 0x1f00205e01e002,
    0x205c02000205b, 0x6a02900206b022, 0x3e002078037002, 0x207603f002077, 0x5f041002080040,
    0x2000200401d006, 0x205d02200205c, 0x5f04100207c03e, 0x30007015007002, 0x2000200401d006,
    0x205d02200205c, 0x5f04100207c03e, 0x700201d007002, 0x1d006034007015, 0x205c020002004,
    0x7c03e00205d022, 0x1c00605f041002, 0x207c03e002001, 0x200f00700a007, 0x1500700201d007,
    0x1c006002048007, 0x1c00601c007000, 0x706401c002001, 0x200101c006076, 0x705f007076030,
    0x4900704b
  ]
]
def hmSubTree8W_41 : List (List Nat) := [
  [
    0x601f005028005, 0x7901600200601d, 0x2200206c021002, 0x206f023002072, 0x7804b002061049,
    0x4900200101c006, 0x7073007002061, 0x1b00600205d, 0x2062007023007, 0x4900700001b006,
    0x1b00600206a007, 0x5c007049007000, 0x700001b006002, 0x7002065007023, 0x7100705f007066,
    0x300201a01e006, 0x2063004002073, 0x6200a002065006, 0x207b03f00b003, 0x5f00d00207400c,
    0x2100205c016002, 0x206602200203e, 0x64024002067023, 0x2600205e025002, 0x205b02700205d,
    0x61029002060028, 0x2e00208002d002, 0x208203000207f, 0x7c03500207e034, 0x37002070036002,
    0x208104800207d, 0x3300707504b
  ]
]
def hmSubTree8W_42 : List (List Nat) := [
  [
    0x201d005029005, 0x4900700001c006, 0x4900200101c006, 0x1c00601c007082, 0x206401c002002,
    0x601500707b049, 0x8201500200301c, 0x4900206401c002, 0x6b00701d00707b, 0x700001c006002,
    0x200101c006049, 0x601c007082049, 0x6401c00200201c, 0x1500707b049002, 0x1500200301c006,
    0x206401c002082, 0x701d00707b049, 0x1b00506e00706a, 0x700001c006002, 0x200101c00601c,
    0x607100706401c, 0x6401c00200201c, 0x76007071026002, 0x3b00704b007
  ]
]
def hmSubTree8W_43 : List (List Nat) := [
  [
    0x201a00502a005, 0x4b00700001c006, 0x4b00200101c006, 0x1c006021007079, 0x206c021002002,
    0x604800705d04b, 0x6c02100200201c, 0x16007076048002, 0x1600200401c006, 0x206c021002079,
    0x7804b002076048, 0x2061007022007, 0x4000700001c006, 0x4800700001c006, 0x1100700001c006,
    0x1100200201c006, 0x708004000207c, 0x200301c00601e, 0x5e01e00207c011, 0x1f007080040002,
    0x1c006002065007, 0x1c00604b007000, 0x707904b002001, 0x200201c006021, 0x5d04b00206c021,
    0x201c006048007, 0x4800206c021002, 0x1c006016007076, 0x2079016002004, 0x7604800206c021,
    0x2200707804b002, 0x606d007063007, 0x8000300201c01e, 0x600207f004002, 0x207e00a002082,
    0x7000c00207c00b, 0xf00207d00d002, 0x304b011002075, 0x15003073035012, 0x81016002074036
  ],
  [
    0x1d00205f01c002, 0x204801e002063, 0x3302000203401f, 0x22002065021002, 0x2067023002066,
    0x2e025002064024, 0x27002062026002, 0x2030028002060, 0x6e02d002061029, 0x900707b037002,
    0x0
  ]
]
def hmSubTree8W_44 : List (List Nat) := [
  [
    0x601800502b005, 0x7700300200501d, 0x2200205b011002, 0x206a02900206b, 0x201c006064040,
    0x11002077003002, 0x705b007002064, 0x200201c006026, 0x64011002077003, 0x7002070007002,
    0x600200a00705b, 0x700300700001b, 0x1b006002030, 0x2034007003007, 0x2015007048007,
    0x3300700001c006, 0x3300200101c006, 0x1c00605f00707a, 0x205f029002002, 0x606300707a033,
    0x7a03300200101c, 0x704b007061007, 0x3a
  ]
]
def hmSubTree8W_45 : List (List Nat) := [
  [
    0x201600502c005, 0x3a00700001c006, 0x3a00200101c006, 0x1c00604b00707f, 0x707903a002001,
    0x200301c00603e, 0x7c03e00207903a, 0x3f00706b04b002, 0x3a00200401c006, 0x207c03e00207d,
    0x5d04b00207f03f, 0x2063007048007, 0x4b00700001c006, 0x4b00200101c006, 0x1c00601c007079,
    0x705d04b002001, 0x200101c006048, 0x701e00705d01c, 0x12005068007074, 0x700001c006002,
    0x200101c006009, 0x603300705e009, 0x5e00900200201c, 0x5f00707a033002, 0x900200301c006,
    0x205f02900205e, 0x606300707a033, 0x5e00900200201c, 0x6100707a033002, 0x2b00704b007
  ]
]
def hmSubTree8W_46 : List (List Nat) := [
  [
    0x200f00502d005, 0x3b00700001c006, 0x3b00200101c006, 0x1c00604900705f, 0x205f03b002002,
    0x604b007061049, 0x6603b00200201c, 0x40007062049002, 0x3b00200401c006, 0x2064040002082,
    0x7904b002066049, 0x7071007041007, 0x600200b00505a, 0x603e00700001c, 0x7703e00200101c,
    0x101c006040007, 0x1c00707c040002, 0x1c00200301c006, 0x204002200205e, 0x601100707703e,
    0x7c01100200301c, 0x3e002040022002, 0x1c00601e007077, 0x207c011002005, 0x5e01e00206701c,
    0x3e002040022002, 0x4900701f007077, 0x1007
  ]
]
def hmSubTree8W_47 : List (List Nat) := [
  [
    0x200800502e005, 0x4000700001c006, 0x4000200101c006, 0x1c00601c00707c, 0x706401c002001,
    0x200301c006021, 0x6c02100205e01c, 0x11007040022002, 0x1100200301c006, 0x206c02100207c,
    0x601e007040022, 0x7c01100200501c, 0x1e00206701c002, 0x206c02100205e, 0x701f007040022,
    0x1c006002001, 0x101c006040007, 0x5a007064040002, 0x2200200101c006, 0x1c006011007040,
    0x705a022002001, 0x4a00702b00705f, 0x0
  ]
]
def hmSubTree8W_48 : List (List Nat) := [
  [
    0x200400502f005, 0x2d00700001c006, 0x2d00200101c006, 0x1c00603e007069, 0x206902d002002,
    0x604000707703e, 0x3e00600200201c, 0x3300707c02d002, 0x600200301c006, 0x208002d00203e,
    0x6035007064040, 0x3e00600200501c, 0x3300208002d002, 0x207a03500206c, 0x7036007064040,
    0x47007001
  ]
]
def hmSubTree8W_49 : List (List Nat) := [
  [
    0x900200d01e006, 0x207900a002077, 0x6602100206101d, 0x23002065022002, 0x206c025002067,
    0x7e034002062026, 0x5000207d04d002, 0x206005200207a, 0x801d006064056, 0x2100206101d002,
    0x207502200205e, 0x7704d00206c023, 0x5200207a050002, 0x6064056002060, 0x6101d00200401c,
    0x2200206c021002, 0x206f023002075, 0x7070007066007, 0x200701d006071, 0x6202100206101d,
    0x4d00206c023002, 0x207a050002077, 0x64056002060052, 0x1d00200301c006, 0x207f04d002062,
    0x101b00606c050, 0x700206201d002, 0x67007076007074, 0x1d00200301c006, 0x206c021002061,
    0x101b00606f023, 0x700206201d002, 0x700205b007074, 0x72007070007066, 0x0
  ]
]
def hmSubTree8W_50 : List (List Nat) := [
  [
    0x701d006031005, 0x2100206101d002, 0x207202200206c, 0x7a05000207704d, 0x56002060052002,
    0x200301c006064, 0x6c02100206101d, 0x7002072022002, 0x1c00607c007065, 0x206101d002003,
    0x7202200206c021, 0x7002066007002, 0x1c006080007065, 0x206101d002003, 0x7202200206c021,
    0x7002062007002, 0x7065007002066, 0x1d00606d007070, 0x206201d002005, 0x6c05000207a04d,
    0x56002064052002, 0x200201c00605e, 0x6405600206201d, 0x7b007063007002, 0x700001b006002,
    0x600207c00701d, 0x701d00700001b, 0x1b006002080, 0x707000701d007, 0x6b
  ]
]
def hmSubTree8W_51 : List (List Nat) := [
  [
    0x501d006032005, 0x4d002079034002, 0x206c05000207a, 0x5e056002064052, 0x3400200201c006,
    0x6064056002079, 0x6405600200101b, 0x6d00707f007002, 0x201c00607b007, 0x5600207d052002,
    0x206300700205e, 0x207600707f007, 0x3400700001b006, 0x1b00600207c007, 0x80007034007000,
    0x700001b006002, 0x5d007070007034, 0x700001c006002, 0x200101c006056, 0x604d007064056,
    0x7a04d00200201c, 0x5200705e056002, 0x4d00200301c006, 0x206405200207d, 0x605000705e056,
    0x7d05200200201c, 0x1d00705e056002, 0x6a007
  ]
]
def hmSubTree8W_52 : List (List Nat) := [
  [
    0x400201201e006, 0x2041008002065, 0x5d00a002079009, 0xd00203f00b002, 0x2037010002078,
    0x6601d002081012, 0x2000203401f002, 0x203e021002035, 0x3602300202c022, 0x2600202d025002,
    0x202e02700206b, 0x701d006032029, 0x8002062004002, 0x203701000203f, 0x2e027002032012,
    0x35002079034002, 0x707e007002041, 0x200601d00603c, 0x81012002041008, 0x2000205d01d002,
    0x203d02100203c, 0x101c00606b023, 0x700206b023002, 0x600206500702d, 0x702300700001b,
    0x1d006072007035, 0x2041008002006, 0x5d01d002081012, 0x2100203c020002, 0x606b02300203d,
    0x6b02300200101c, 0x3200702d007002, 0x700001b006002, 0x6002065007023, 0x702300700001b,
    0x56007035
  ]
]
def hmSubTree8W_53 : List (List Nat) := [
  [
    0x501d006034005, 0x12002041008002, 0x203f018002081, 0x3c02000205d01d, 0x1800200101c006,
    0x700b00700203f, 0x1b006002050, 0x203200703f007, 0x3f00700001b006, 0x1b006002065007,
    0x3500703f007000, 0x501d00606a007, 0x1000203f008002, 0x206a02e002037, 0x62041002079034,
    0x4100200101c006, 0x700b007002062, 0x1b00600201e, 0x2056007041007, 0x7e00700201b007,
    0x5c007024007002, 0x0
  ]
]
def hmSubTree8W_54 : List (List Nat) := [
  [
    0x1000201101e006, 0x207c011002080, 0x6001800207e012, 0x1e00205d01d002, 0x205b01f00205e,
    0x6d03c00205c020, 0x3e00206103d002, 0x207803f002071, 0x7a04d002081041, 0x5200206c050002,
    0x6064056002067, 0x8001800200701d, 0x1e00205d01d002, 0x206401f00205e, 0x7a050002062020,
    0x1c00607c056002, 0x207a050002002, 0x80007002064056, 0x607d00705f007, 0x6101800200701d,
    0x1e00205d01d002, 0x207a04d00205e, 0x7d05200206c050, 0x1c00605b056002, 0x205d01d002002,
    0x5f00700206401e, 0x201c00607c007, 0x1e00205d01d002, 0x2061007002064, 0x708000705f007,
    0x200601d006073, 0x5d01d002080018, 0x1f00205e01e002, 0x2062020002073, 0x201c00607c056,
    0x2000205d01d002, 0x7075007002073, 0x1b00600205b, 0x2061007056007, 0x5600700001b006
  ],
  [0x7b00705f007]
]
def hmSubTree8W_55 : List (List Nat) := [
  [
    0x601d006036005, 0x1e00205f018002, 0x207a04d002061, 0x7d05200206c050, 0x1c00605e056002,
    0x207d04d002002, 0x7600700206c050, 0x201c006060007, 0x5000207d04d002, 0x207b00700206c,
    0x2067007076007, 0x1e00700001b006, 0x1b00600207c007, 0x8000701e007000, 0x501d006074007,
    0x3e00207303c002, 0x207803f002074, 0x6c05000207a04d, 0x3f00200101c006, 0x706d007002078,
    0x1b006002080, 0x206f00703f007, 0x5000700001b006, 0x7b00700207d007, 0x63007076007002,
    0x0
  ]
]
def hmSubTree8W_56 : List (List Nat) := [
  [
    0x300201201e006, 0x2065004002064, 0x3e009002067008, 0xb00205d00a002, 0x205b00c00205e,
    0x5f01000203c00d, 0x12002060011002, 0x206301f002032, 0x6102800203f027, 0x3400208102e002,
    0x2041035002079, 0x701d00606a037, 0x1100205e010002, 0x205c01200205b, 0x5f02800206101f,
    0x4100207803f002, 0x200201c006062, 0x62012002061010, 0x1200200101b006, 0x7035007002062,
    0x5200700b007003, 0x400200701d006, 0x2079009002065, 0x3c00d00206b00a, 0x12002063010002,
    0x6061028002032, 0x6101000200201c, 0x1b006062012002, 0x2062012002001, 0x7003007035007,
    0x200201c006052, 0x63052002061028, 0x7002011007002, 0x1b00704d007003, 0x400200701d006,
    0x205e010002052, 0x5b01f00205c012, 0x3200206a02e002, 0x607803f002041, 0x5e01000200201c
  ],
  [
    0x700205b01f002, 0x1c00607e00700b, 0x205e010002002, 0x1b00700205b01f, 0x7500700b007002,
    0x700001b006002, 0x200101b006004, 0x701200706a004, 0x3d007027
  ]
]
def hmSubTree8W_57 : List (List Nat) := [
  [
    0x701d006038005, 0x9002065004002, 0x206b00a002079, 0x6301000203c00d, 0x28002032012002,
    0x200201c006061, 0x61028002063010, 0x5c007003007002, 0x1000200201c006, 0x6062012002061,
    0x6201200200101b, 0xc007035007002, 0x700001a006002, 0x52007003007012, 0x700001b006002,
    0x200101b006063, 0x7061007063052, 0x1b00600204d, 0x101b006004007, 0x1200706a004002,
    0x2400703d007
  ]
]
def hmSubTree8W_58 : List (List Nat) := [
  [
    0x601d006039005, 0x8002065004002, 0x2079009002041, 0x3d00d00206b00a, 0x1c006032012002,
    0x2062041002001, 0x205c00700b007, 0x900700001b006, 0x1b006002050007, 0x4d007041007000,
    0x700001b006002, 0x600207e007009, 0x700900700001b, 0x18007075
  ]
]
def hmSubTree8W_59 : List (List Nat) := [
  [
    0x1000200f01e006, 0x207d01100207c, 0x6001800207e012, 0x1e00205d01d002, 0x205b01f00205e,
    0x6b02200205c020, 0x4100207303d002, 0x207a04d002081, 0x6705200206c050, 0x1d006064056002,
    0x205b018002007, 0x6b02200205e01e, 0x5000207a04d002, 0x207d05200206c, 0x201c006064056,
    0x2200206401e002, 0x200101b00606b, 0x5b00700206401e, 0x7080007075007, 0x200601d006074,
    0x5e01e00205d01d, 0x2000206401f002, 0x206b022002073, 0x301c00607a050, 0x1f00205e01e002,
    0x607a050002073, 0x7a05000200101b, 0x5b007076007002, 0x301c006075007, 0x2200206401e002,
    0x607a05000206b, 0x6401e00200201b, 0x1a00606b022002, 0x206401e002001, 0x707200705b007,
    0x200201b006076, 0x7a05000206401e, 0x1e00200101a006, 0x705b007002064, 0x1900600207b
  ],
  [0x707600701e007, 0x7f007074007075, 0x0]
]
def hmSubTree8W_60 : List (List Nat) := [
  [
    0x501d00603b005, 0x4d00206b022002, 0x206c05000207a, 0x5e056002064052, 0x2200200201c006,
    0x606405600206b, 0x6405600200101b, 0x7500707f007002, 0x1b00600207b007, 0x7c007022007000,
    0x700001b006002, 0x61007080007022, 0x1200200501d006, 0x205d01d00207f, 0x6b022002073020,
    0x1c006081041002, 0x206b022002001, 0x2074007072007, 0x65007002062007, 0x70007075007002,
    0x0
  ]
]
def hmSubTree8W_61 : List (List Nat) := [
  [
    0x300201101e006, 0x204d004002060, 0x5b00c00205e00b, 0x12002063011002, 0x206401f00205c,
    0x7202e002061028, 0x3400206c032002, 0x2069036002079, 0x5f03d00206a037, 0x4100207803f002,
    0x6067052002062, 0x6300300200701d, 0x10002062004002, 0x2032012002037, 0x6102800202e027,
    0x1c006079034002, 0x2061028002002, 0x3007002063052, 0x6008007075007, 0x6101000200601d,
    0x1f00205c012002, 0x206903600205f, 0x6c050002062041, 0x800200201c006, 0x206101000205f,
    0x6035007003007, 0x6101000200201c, 0x1b006062012002, 0x2062012002001, 0x200c007035007,
    0x1200700001a006, 0x700b007003007, 0x200501d006056, 0x6c00800206a004, 0x2800205c012002,
    0x6062041002069, 0x6200400200101c, 0x32007075007002, 0x700001b006002, 0x7002035007004
  ],
  [0x18007050]
]
def hmSubTree8W_62 : List (List Nat) := [
  [
    0x800201301e006, 0x207800a002067, 0x6301800207600b, 0x1e00205f01b002, 0x2065022002061,
    0x64024002066023, 0x2600205d025002, 0x2073027002062, 0x7903400207b032, 0x4d00207a035002,
    0x207705000207d, 0x7f056002080052, 0xa00200901d006, 0x2066022002078, 0x7a03200205d026,
    0x35002079034002, 0x207f04d002073, 0x6405200206c050, 0x2200200301c006, 0x2071026002066,
    0x101b006064052, 0x7002064052002, 0x7600707500707b, 0x901d00605e007, 0x1800207800a002,
    0x206101e00205f, 0x5d026002066022, 0x4d002079034002, 0x207d05200207a, 0x501c00605e056,
    0x1e00207800a002, 0x2066022002064, 0x7903400205d026, 0x1e00200101b006, 0x705f007002064,
    0x1c00607f007072, 0x205f018002005, 0x7a04d00206101e, 0x5600207d052002, 0x200101b00605e
  ],
  [0x7600700207a04d, 0x1a006002063007, 0x7f00701e007000, 0x69007075007]
]
def hmSubTree8W_63 : List (List Nat) := [
  [
    0x901d00603e005, 0x2200207800a002, 0x205d026002066, 0x79034002069032, 0x4d002073035002,
    0x206c05000207f, 0x401c006064052, 0x2200207800a002, 0x205d026002066, 0x75007002079034,
    0x401c00607b007, 0x4d00206b022002, 0x206c05000207a, 0x101b006064052, 0x700206b022002,
    0x6002080007075, 0x702200700001a, 0x1c00607100707b, 0x2066022002003, 0x64052002071026,
    0x5200200101b006, 0x707b007002064, 0x1a00600205c, 0x2072007052007, 0x5200700001a006,
    0x7076007075007, 0x5b
  ]
]
def hmSubTree8W_64 : List (List Nat) := [
  [
    0x801d00603f005, 0x1800207800a002, 0x206101e00205f, 0x5d026002066022, 0x52002079034002,
    0x607c05600207d, 0x7800a00200401c, 0x26002066022002, 0x207903400205d, 0x606700706a007,
    0x7800a00200401c, 0x26002066022002, 0x207903400205d, 0x6a00700206b007, 0x401c006063007,
    0x1e00205f018002, 0x207d052002061, 0x6000700207c056, 0x7002067007002, 0x1c006072007063,
    0x205f018002004, 0x7d05200206101e, 0x700207c056002, 0x2060007002064, 0x63007002067007,
    0x6f007075007
  ]
]
def hmSubTree8W_65 : List (List Nat) := [
  [
    0x400201001e006, 0x207100c002052, 0x6201200205e010, 0x1f00205d01d002, 0x205c02000205b,
    0x6902800206c024, 0x2e00206f02d002, 0x207603600206a, 0x7803f00207703e, 0x4d002065041002,
    0x200501d00607a, 0x5b01f00205e010, 0x3600206a02e002, 0x207803f002071, 0x6050007027007,
    0x6200400200501d, 0x1f00205e010002, 0x206a02e00205b, 0x101c00607803f, 0x7002062004002,
    0x7002024007075, 0x1d006032007056, 0x206a004002005, 0x2e018002081012, 0x2000205d01d002,
    0x200101c006032, 0x2400700202e018, 0x1b00600204d007, 0x6500702e007000, 0x8007075007002,
    0x400200501d006, 0x203f008002062, 0x5b01f00205e010, 0x1c00606a02e002, 0x2062004002001,
    0x201b007075007, 0x400700001b006, 0x1b006002027007, 0x24007004007000, 0x35007056007002
  ],
  [0x0]
]
def hmSubTree8W_66 : List (List Nat) := [
  [
    0xa00200f01e006, 0x207f018002078, 0x6501d00207701b, 0x2200206101e002, 0x2069023002066,
    0x7102500206c024, 0x34002062026002, 0x207b04d002079, 0x7d05200207a050, 0x1d006063056002,
    0x207800a002008, 0x6602200206101d, 0x34002071026002, 0x207a04d002079, 0x6405200206c050,
    0x4d00200301c006, 0x206c05000207a, 0x7b007002064052, 0x605e007075007, 0x7800a00200801d,
    0x2200206101d002, 0x205e025002066, 0x79034002062026, 0x5000207f04d002, 0x200301c00607a,
    0x7f04d00205d01d, 0x1b00606c050002, 0x205d01d002001, 0x707600705f007, 0x200301c006072,
    0x7f04d00206b025, 0x1b00607a050002, 0x206c025002001, 0x2076007071007, 0x707500706f007,
    0x67
  ]
]
def hmSubTree8W_67 : List (List Nat) := [
  [
    0x801d006042005, 0x1d00207800a002, 0x2066022002061, 0x79034002071026, 0x5000207a04d002,
    0x606405200206c, 0x5d01d00200401c, 0x5000207a04d002, 0x606405200206c, 0x5d01d00200101b,
    0x7b00705f007002, 0x401c006072007, 0x2200206101d002, 0x207102600206b, 0x101b006064052,
    0x7002064052002, 0x600206200707b, 0x705200700001a, 0x1c00607600705c, 0x207a04d002003,
    0x6405200206c050, 0x700207c007002, 0x707b007002080, 0x5b007075
  ]
]
def hmSubTree8W_68 : List (List Nat) := [
  [
    0x300201201e006, 0x206500400207f, 0x7d00c00207900a, 0x1200207800d002, 0x203701b002081,
    0x6301f00203601d, 0x22002035020002, 0x206602300202d, 0x6b025002034024, 0x2700205d026002,
    0x206102800202e, 0x601d006032029, 0x1200207d010002, 0x2061018002081, 0x6202000205d01d,
    0x1c00606b023002, 0x2061018002002, 0x300700207d036, 0x605600705c007, 0x7f01800200601d,
    0x2300206301f002, 0x2072025002066, 0x7d036002061028, 0x2800200201c006, 0x2063056002061,
    0x602d007011007, 0x6602300200201c, 0x7002072025002, 0x702d00700203e, 0x1d006075007003,
    0x2063003002005, 0x8102e002061028, 0x37002079034002, 0x200101c00606a, 0x3007002061010,
    0x18007002056007, 0x4d00701e007002, 0x0
  ]
]
def hmSubTree8W_69 : List (List Nat) := [
  [
    0x300201f01f006, 0x205d00a00205f, 0x6100c00205b00b, 0x1000207e00d002, 0x2063011002080,
    0x5e018002081012, 0x1d00206f01b002, 0x206701e002066, 0x6502000206401f, 0x23002072022002,
    0x306902400205c, 0x2600206a02e025, 0x206c02700206b, 0x62029002060028, 0x3400207602d002,
    0x207a035002079, 0x78037002077036, 0x3f00307d03e002, 0x7504100207f056, 0x1e00607c050002,
    0x205f01000200f, 0x8101200205b011, 0x1f00205d01d002, 0x205c020002061, 0x6902800206c027,
    0x3600206f02d002, 0x207703e002076, 0x7e04100207803f, 0x5600207a050002, 0x200401d00605e,
    0x61018002081012, 0x2000205d01d002, 0x200101c006062, 0x3007002061018, 0x700b007035007,
    0x201101e006052, 0x7f01800207900a, 0x1d00207a01b002, 0x206701e002066, 0x6502000206401f
  ],
  [
    0x2300205d022002, 0x206902400206a, 0x6b026002072025, 0x2800206c027002, 0x206202900206f,
    0x7c056002078034, 0xa00200701d006, 0x2065022002078, 0x6c025002067023, 0x34002062026002,
    0x6064056002079, 0x6405600200101c, 0x6a00707f007002, 0x607b00705f007, 0x6900300201501e,
    0xb00207900a002, 0x207700c00207a, 0x80011002067010, 0x1b00202e018002, 0x206601d002034,
    0x6401f00203701e, 0x22002035020002, 0x205e02300205d, 0x4102500203f024, 0x2700206b026002,
    0x206002800206c, 0x6f03e00207c036, 0xf01e006004007, 0xb00205f003002, 0x205b00c00205e,
    0x6301f002064011, 0x28002060027002, 0x207802e002061, 0x69036002079034, 0x3f00206a037002,
    0x2062041002081, 0x6705200206c050, 0x2800200201d006, 0x2063052002061, 0x601b007003007
  ],
  [0x6102800200201d, 0x7002063052002, 0x7003007002011, 0x4d007024]
]
def hmSubTree8W_70 : List (List Nat) := [
  [
    0x1001e006045005, 0xa00207b004002, 0x205f00d002076, 0x5d01d00207f012, 0x22002063020002,
    0x2067023002066, 0x6b02600206c025, 0x2e002061029002, 0x207903400207d, 0x8103f002078037,
    0x1d006065041002, 0x2081012002005, 0x6202000205d01d, 0x4100206c023002, 0x200101c00607f,
    0x5b00700206c023, 0x607200705f007, 0x6702300200201d, 0x7002072025002, 0x705b007002069,
    0x1e006070007075, 0x2064003002013, 0x7900a002065004, 0xc00205e00b002, 0x206200d002060,
    0x6701b00205b011, 0x2300206301f002, 0x205d025002066, 0x6102800205f027, 0x2e00207f02d002,
    0x206b03400207e, 0x7803700207d036, 0x1d00608103f002, 0x2065004002006, 0x6200d00207900a,
    0x2300207d010002, 0x206b025002066, 0x601800704d007, 0x5e01000200501d, 0x1f00205b011002
  ],
  [
    0x205f028002061, 0x1800700207803f, 0x5200701e007002, 0x1800200401d006, 0x205f01b002061,
    0x7d05200206b023, 0x2300200101c006, 0x702d00700206b, 0x1b006002011, 0x200c007023007,
    0x2300700001b006, 0x7056007003007, 0x32
  ]
]
def hmSubTree8W_71 : List (List Nat) := [
  [
    0x1101e006046005, 0x11002067010002, 0x208101200207b, 0x7701b002080018, 0x1e00205d01d002,
    0x206401f00205e, 0x72022002062020, 0x2400206b023002, 0x207e04100206c, 0x7605000207a04d,
    0x5600207d052002, 0x200601d00607c, 0x6202200206001b, 0x2400206b023002, 0x207f04d002064,
    0x101c00607b050, 0x700206b022002, 0x6300706f007075, 0x1200200601d006, 0x205d01d002081,
    0x72022002061020, 0x4100206c023002, 0x200101c00607f, 0x5b00700206c023, 0x1b006002065007,
    0x75007023007000, 0x601d006070007, 0x23002062022002, 0x207704d00206c, 0x6005200207a050,
    0x1c006064056002, 0x2062022002002, 0x6600700206c023, 0x201c00607c007, 0x23002062022002,
    0x205c00700206c, 0x2080007066007, 0x2300700001b006, 0x2300200101b006, 0x7000702200706c
  ],
  [0x7100705f007]
]
def hmSubTree8W_72 : List (List Nat) := [
  [
    0x6044005047005, 0x8101200200401d, 0x1d002061018002, 0x606202000205d, 0x6101800200101c,
    0x32007003007002, 0x700001b006002, 0x6002065007061, 0x706100700001b, 0x1b006002075,
    0x7035007061007, 0x43005008007052, 0xa00200701d006, 0x206101d002078, 0x67023002065022,
    0x2600206c025002, 0x6079034002062, 0x6201d00200101c, 0x6b007075007002, 0x700001b006002,
    0x600205d007034, 0x701d00700001b, 0x1b00600206a, 0x705c007034007, 0x73007070
  ]
]
def hmSubTree8W_73 : List (List Nat) := [
  [
    0x6041005048005, 0x6a00400200501d, 0x18002081012002, 0x205d01d00202e, 0x101c006032020,
    0x700202e018002, 0x600205c007024, 0x702e00700001b, 0x1b006002050, 0x204d00702e007,
    0x2e00700001b006, 0x75007002065007, 0x3d00700b007
  ]
]
def hmSubTree8W_74 : List (List Nat) := [
  [
    0x6040005049005, 0x7800a00200601d, 0x23002065022002, 0x206c025002067, 0x79034002062026,
    0x3400200101c006, 0x7071007002079, 0x1b00600205d, 0x205c007034007, 0x2300700001b006,
    0x6b007002072007, 0x7000706a007002, 0x74007
  ]
]
def hmSubTree8W_75 : List (List Nat) := [
  [
    0x603d00504a005, 0x6a00400200501d, 0x1200206c008002, 0x206902800205c, 0x201c006062041,
    0x1200206a004002, 0x7075007002062, 0x1b00600200b, 0x2032007004007, 0x400700001b006,
    0x50007002035007, 0x1c00600201e007, 0x1c006004007000, 0x706a004002001, 0x700001c006012,
    0x200101c006063, 0x7061007063052, 0x1c00600201b, 0x101c006004007, 0x1200706a004002,
    0x6300700001c006, 0x5200200101c006, 0x24007061007063, 0x3c007
  ]
]
def hmSubTree8W_76 : List (List Nat) := [
  [
    0x603c00504b005, 0x6b02200200501d, 0x5000207a04d002, 0x206405200206c, 0x201c00605e056,
    0x5000206b022002, 0x200101b00607a, 0x7600700207a050, 0x607f007075007, 0x6b02200200201c,
    0x1b006064056002, 0x206b022002001, 0x207f007072007, 0x5600700001a006, 0x207b007075007,
    0x2200700001b006, 0x1b00600207c007, 0x80007022007000, 0x700001b006002, 0x5f007070007022,
    0x700001c006002, 0x200101c00604d, 0x605000707f04d, 0x702200700001c, 0x6d007063
  ]
]
def hmSubTree8W_77 : List (List Nat) := [
  [
    0x1901e00604c005, 0x4002074003002, 0x2080008002081, 0x7c00b00207e00a, 0xd00207b00c002,
    0x205f010002075, 0x50012002070011, 0x207f02e018003, 0x6301d00203701b, 0x1f00203401e002,
    0x2035020002064, 0x66023002065022, 0x25002067024002, 0x206202600202d, 0x61028002060027,
    0x2073032029003, 0x500900707d036, 0x200601d00603a, 0x41008002065004, 0xa002079009002,
    0x203d00d00206b, 0x101c006032012, 0x7002079009002, 0x600206200703e, 0x704100700001b,
    0x1b00600205c, 0x2050007009007, 0x4100700001b006, 0x1b00600204d007, 0x7e007009007000,
    0x700001b006002, 0x1e007075007009, 0x700001c006002, 0x200101c006041, 0x6012007041008,
    0x605f00700001c, 0x5f00800200101c, 0x7056007061007, 0x2c
  ]
]
def hmSubTree8W_78 : List (List Nat) := [
  [
    0x203700504d005, 0x3f00700001c006, 0x3f00200101c006, 0x1c006041007078, 0x707803f002001,
    0x200301c006012, 0x7803f002081012, 0x1d00707e041002, 0x1200200401c006, 0x205d01d002081,
    0x7e04100207803f, 0x2070007020007, 0x1e00700001c006, 0x1e00200101c006, 0x1c006050007064,
    0x706401e002001, 0x200301c00601d, 0x5e01e00205d01d, 0x1f00707a050002, 0x1d00200301c006,
    0x205e01e00205d, 0x702000706401f, 0x1e00606800707f, 0x205f00300201a, 0x7b00800206d004,
    0xa00207a009002, 0x207c00b002079, 0x7800d00207600c, 0x1100207f010002, 0x208101200207d,
    0x7701b002080018, 0x1e00207501d002, 0x207401f002064, 0x72022002063020, 0x2400206f023002,
    0x2056025002070, 0x60027002071026, 0x29002073028002, 0x707e034002061, 0x21
  ]
]
def hmSubTree8W_79 : List (List Nat) := [
  [
    0x203500504e005, 0x3f00700001c006, 0x1800200101c006, 0x1c00604100703f, 0x2041008002002,
    0x601200703f018, 0x4100800200301c, 0x18002081012002, 0x1c00601d00703f, 0x2041008002004,
    0x3f018002081012, 0x2000705d01d002, 0x1c006002052007, 0x1c00602e007000, 0x706a02e002001,
    0x200201c00603f, 0x6a02e00203f018, 0x301c006041007, 0x2e00203f008002, 0x7062041002081,
    0x200301c006037, 0x8102e00203f008, 0x34007062041002, 0x1c00600204d007, 0x1c006009007000,
    0x7079009002001, 0x200201c006021, 0x62021002079009, 0x301c006023007, 0x21002079009002,
    0x7066023002062, 0x2007075007025, 0x0
  ]
]
def hmSubTree8W_80 : List (List Nat) := [
  [
    0x203300504f005, 0x5600700001c006, 0x3400700001c006, 0x3400200201c006, 0x7064056002079,
    0x200201c00604d, 0x5e05600207a04d, 0x401c006052007, 0x4d002079034002, 0x206405200207d,
    0x705000705e056, 0x1c00600205c, 0x101c006056007, 0x4d007064056002, 0x4d00200201c006,
    0x705e05600207a, 0x200301c006052, 0x6405200207d04d, 0x5000705e056002, 0x5200200201c006,
    0x705e05600207d, 0x6e00706800701d, 0x0
  ]
]
def hmSubTree8W_81 : List (List Nat) := [
  [
    0x1000200e01e006, 0x207b01100207f, 0x5d01d00205b018, 0x1f00205e01e002, 0x2062020002073,
    0x7403d00206a022, 0x4f00207a04d002, 0x206c050002079, 0x6705600207d052, 0x1d00200601d006,
    0x205e01e00205d, 0x7302000206401f, 0x4f00206a022002, 0x200201c00607a, 0x7a04f00205d022,
    0x6100706b007002, 0x601d006080007, 0x4d00205d022002, 0x207904f00207d, 0x6405200206c050,
    0x1c00605e056002, 0x205d022002002, 0x6b00700207a04f, 0x201c00607c007, 0x4f00205d022002,
    0x200101b00607a, 0x6900700207a04f, 0x6b007002072007, 0x605f007080007, 0x5d02200200401d,
    0x4f00207f04d002, 0x607c050002079, 0x6b02200200101c, 0x7a007072007002, 0x700001b006002,
    0x6002077007022, 0x702200700001b, 0x6300706f
  ]
]
def hmSubTree8W_82 : List (List Nat) := [
  [
    0x300201f01f006, 0x2072007002071, 0x7e00a002073008, 0xc00206c00b002, 0x205b010002074,
    0x7f01800205f011, 0x1b00205c01a002, 0x205d01d00207c, 0x6301f00206401e, 0x22002065020002,
    0x6902d023003066, 0x25002067024002, 0x206202600206a, 0x6102800205e027, 0x32002078031002,
    0x206b034002077, 0x5203700307d036, 0x208004d00207b, 0x7a05000207904f, 0x1e006060056002,
    0x207900a00200e, 0x7b011002067010, 0x1d00207c018002, 0x205e01e002066, 0x6502000207301f,
    0x2600205d022002, 0x207803400206b, 0x7d05200207e037, 0x1d006080056002, 0x206200a002005,
    0x5d026002066022, 0x37002079034002, 0x707200700207d, 0x1e00606f007063, 0x205b003002010,
    0x6700800205d007, 0xc00205f00b002, 0x205c01a002061, 0x6002800205e027, 0x32002072031002
  ],
  [
    0x206b034002069, 0x7904f00207e037, 0x5200206c050002, 0x6064056002063, 0x7800700200401d,
    0x2800207901a002, 0x606c050002069, 0x7900700200201c, 0x1b00606c050002, 0x2079007002001,
    0x700b007072007, 0x3c00701e00702d, 0x300200f01e006, 0x2066007002064, 0x6200a002067008,
    0xc00205f00b002, 0x203601a002061, 0x5e02700205b01b, 0x31002060028002, 0x206b034002072,
    0x7904f00207e037, 0x1d006063052002, 0x2066007002005, 0x4f00c00206200a, 0x1f00203601a002,
    0x706b007002031, 0x200301d006010, 0x6200a002078007, 0x700203601a002, 0x705c00700206a,
    0x2c00701e
  ]
]
def hmSubTree8W_83 : List (List Nat) := [
  [
    0xf01e006052005, 0xa002066007002, 0x206701a002079, 0x6502200206101d, 0x2500205e023002,
    0x206202600205b, 0x7e03400207a031, 0x4f00207d04d002, 0x207b050002078, 0x64056002060052,
    0x1d00200601d006, 0x207d04d00205d, 0x6c05000207904f, 0x56002064052002, 0x200201c00605e,
    0x7a04f00205d01d, 0x4f00200101b006, 0x706900700207a, 0x6a007080007074, 0x1d00200501d006,
    0x207a04d00205d, 0x6405200206c050, 0x1c00605e056002, 0x205d01d002001, 0x207c007074007,
    0x1d00700001b006, 0x706b007080007, 0x6e
  ]
]
def hmSubTree8W_84 : List (List Nat) := [
  [
    0xe01e006053005, 0x10002072007002, 0x205e01800205b, 0x6501d00205d01a, 0x2000204f01f002,
    0x206c024002062, 0x6902800206f027, 0x3600206a031002, 0x207103c002077, 0x601d00607a04d,
    0xc002072007002, 0x203601a00204f, 0x3101f00205001d, 0x1c006062020002, 0x204f00c002002,
    0x2800700206a031, 0x600800705c007, 0x5d00700200601d, 0x1000204f00c002, 0x205e01800205b,
    0x7203100203601a, 0x1800200201c006, 0x205b01f00205e, 0x606b007024007, 0x7800700200201c,
    0x700203601a002, 0x706600700205c, 0x1d00602c00701e, 0x2072007002006, 0x3601a00204f00c,
    0x1f00205001d002, 0x6062020002031, 0x5d01d00200201c, 0x7002062020002, 0x1c00607900702c,
    0x205d01d002002, 0x3c007002062020, 0x6b00702c007002, 0x700001b006002, 0x200101b006031
  ],
  [
    0x704f00706a031, 0x3d00700b00705c, 0x300201601e006, 0x2069007002080, 0x7900a00206f008,
    0xc00207a00b002, 0x205b01000207c, 0x6701800207f011, 0x1e00203601d002, 0x206301f002037,
    0x66022002065020, 0x2400202d023002, 0x205e025002064, 0x6c02700205d026, 0x32002060028002,
    0x706b034002077, 0xd
  ]
]
def hmSubTree8W_85 : List (List Nat) := [
  [
    0xe01e006054005, 0xa002066007002, 0x207b00d002079, 0x6101d00205b01a, 0x22002063020002,
    0x2067023002065, 0x6202600205e025, 0x34002077031002, 0x207d03700207e, 0x401d00607a04f,
    0x1d00207200d002, 0x206502000205d, 0x74007002078037, 0x401d00606b007, 0x34002077031002,
    0x207d03700207e, 0x101c00607a04f, 0x700207a04f002, 0x7002071007069, 0x1d00605c007078,
    0x205d01d002003, 0x7a04f002073020, 0x4f00200101c006, 0x706900700207a, 0x1b006002063,
    0x205f00704f007, 0x4f00700001b006, 0x706a007074007, 0x70
  ]
]
def hmSubTree8W_86 : List (List Nat) := [
  [
    0xe01e006055005, 0xa002066007002, 0x204f00c002079, 0x3401000207e00d, 0x1a002037018002,
    0x203201d002036, 0x50022002065020, 0x2500202d023002, 0x206202600202c, 0x501d006031028,
    0x1d00207901a002, 0x204f01f002050, 0x52023002062020, 0x2000200201c006, 0x607904f002062,
    0x6202000200101b, 0x300702c007002, 0x607200702d007, 0x5200d00200401d, 0x1d002037018002,
    0x603202000205d, 0x3701800200101c, 0x4d007024007002, 0x700001b006002, 0x6b00703c007037,
    0xc00200401d006, 0x203401000204f, 0x31028002037018, 0x1800200101c006, 0x7024007002037,
    0x2078007002011, 0x205c00701e007, 0x4f00700001c006, 0x1d00700001c006, 0x1d00200101c006,
    0x6a00702000705d, 0x2007
  ]
]
def hmSubTree8W_87 : List (List Nat) := [
  [
    0x6051005056005, 0x5d01d00200401d, 0x22002073020002, 0x607a04f00206a, 0x5d02200200201c,
    0x700207a04f002, 0x600207400706b, 0x704f00700001b, 0x1b006002062, 0x205c00704f007,
    0x4f00700001b006, 0x7070007065007, 0x6d
  ]
]
def hmS8ChunkW_0 : List (List Nat) := [
  [
    0x10082004050005, 0x2a029021009001, 0x4a04604103e035, 0x7607506805804c, 0xf00500800e082,
    0xb009006007001, 0xd00300200c004, 0x403000500000a, 0x3301c000008083, 0x8305a05904b040,
    0x400600800a00e, 0xc002
  ]
]
def hmAvail8Mask_0 : List Nat := [
    0xfffffffffffffff, 0xfffffffffffffff, 0xfff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmAvail8Mask_1 : List Nat := [
    0xfd7f9fdeffffdfc, 0x9ffefff8ffe3bcb, 0x3ff, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmS8ChunkW_1 : List (List Nat) := [
  [
    0x500201f01f006, 0x2066006002069, 0x7300800205b007, 0xb00205d00a002, 0x205f00c00207b,
    0x5c01600206a014, 0x1a00205e019002, 0x206001b002067, 0x6e01e00206101d, 0x2000206401f002,
    0x2065022002063, 0x62026002070024, 0x206f02f027003, 0x72030002074028, 0x3200207a031002,
    0x207803400207c, 0x6b04300207d037, 0x4e002079048002, 0x207704f00206c, 0x807f004080050,
    0x47039037024003, 0x500607f06e055, 0x3002004001007, 0x81004057005000, 0x2502300d004010,
    0x4203b03803602d, 0x7106d057054049, 0x500f00e08107e, 0x9001007006008, 0x300200b00400c,
    0xd00a
  ]
]
def hmAvail8Mask_2 : List Nat := [
    0x417d9c5efffdde4, 0x9d9efff84fe138b, 0x13f, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmS8ChunkW_2 : List (List Nat) := [
  [
    0x500201c01f006, 0x207200600205c, 0x7800a00205e007, 0x14002080013002, 0x2061015002067,
    0x5d017002066016, 0x1900207c018002, 0x206901a00206c, 0x6301d00203401b, 0x1f00205f01e002,
    0x2074020002070, 0x62026002065022, 0x2f002060028002, 0x207903000206b, 0x6404500207a043,
    0x4e00206a048002, 0x206f04f002077, 0x807b00405b056, 0x4503f02b02800b, 0x600e07b074051,
    0x800200a00c004, 0x201e01f006000, 0x6600600206b005, 0x8002069007002, 0x205d00a002080,
    0x5b01400207000b, 0x1700205c016002, 0x2064018002065, 0x6701a00205e019, 0x1e00206101d002,
    0x206301f00205f, 0x56022002074020, 0x27002062026002, 0x2060028002073, 0x7203000206a02f,
    0x3200206f031002, 0x207803400207b, 0x7904800206c043, 0x4f00207a04e002, 0x407c050002077
  ],
  [0x2e02700c00807d, 0x7d07305304403a, 0x1004007005006, 0x3002]
]
def hmAvail8Mask_3 : List Nat := [
    0x179045efffc5e4, 0x859efff845e1083, 0x117, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmS8ChunkW_3 : List (List Nat) := [
  [
    0x800201301f006, 0x205d00f00206c, 0x6501200205e010, 0x15002066013002, 0x206001800205c,
    0x7901a00206b019, 0x1f00206101d002, 0x2062020002064, 0x7202600206a022, 0x3c00206902c002,
    0x206f04d002077, 0x7c05200207a050, 0xf00a010078004, 0x2c02601a019012, 0x6606504e04303c,
    0xe07807206f069, 0x500800b00f004, 0xd00200100c007, 0x300a009006, 0x500201701f006,
    0x205c00600206a, 0x6200a00205b007, 0x1200203100f002, 0x206c01400205f, 0x65016002063015,
    0x1a002067019002, 0x206001e00205e, 0x6102000206401f, 0x26002066022002, 0x206902f00205d,
    0x72034002078030, 0x4800207a043002, 0x207704e002079, 0x1008000406f04f, 0x1b01701100e002,
    0x5604803d03401e, 0x7006706305f05b, 0xa00600100e080, 0x400900700500d, 0xf00800300c002
  ],
  [0xb]
]
def hmAvail8Mask_4 : List Nat := [
    0x78005a17901e0, 0x801c177005a0000, 0x16, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmS8ChunkW_4 : List (List Nat) := [
  [
    0x1000200a01f006, 0x206101300207c, 0x5e01800205d015, 0x2000206401f002, 0x206a022002062,
    0x7704d00206c032, 0x79004060052002, 0x15014007006010, 0x4d03202f022020, 0x6c06a06205d04f,
    0xb00800e079077, 0x700100500f004, 0x300d00600200c, 0x1f00600000a009, 0x205c00600200b,
    0x6101500205e010, 0x18002079016002, 0x205d01d00207c, 0x6202000206401f, 0x3000206b022002,
    0x406005200206a, 0x1d01600500807a, 0x7a06b05c050031, 0x200800a00400e, 0x600c
  ]
]
def hmAvail8Mask_5 : List Nat := [
    0x1000081090100, 0x13400400000, 0x10, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]
def hmS8ChunkW_5 : List (List Nat) := [
  [
    0x10004064004002, 0x2006064060018, 0x201f006000004, 0x1f00205e013002, 0x800807c004030,
    0x5e05203001f013, 0x600a00e07c061, 0x800c002004, 0x0
  ]
]
def hmAvail8Mask_6 : List Nat := [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0
  ]

def lpPrimalW5 : Array Nat := Array.mk [1, 1, 1, 1, 1]
/-- Dual cover for n = 5. -/
def lpDualSets5 : List (Nat × List Nat) := [
  (1, [0, 3]),
  (1, [0, 4]),
  (1, [1, 2]),
  (1, [1, 3]),
  (1, [2, 4])
]
def lpPrimalW6 : Array Nat := Array.mk [3, 2, 3, 3, 2, 2, 3, 2, 3, 3, 3, 2, 2, 3]
/-- Dual cover for n = 6. -/
def lpDualSets6 : List (Nat × List Nat) := [
  (1, [0, 13]),
  (1, [1, 7, 12]),
  (1, [2, 9]),
  (1, [3, 6]),
  (1, [4, 5, 11]),
  (1, [8, 10])
]
def lpPrimalW7 : Array Nat := Array.mk [
    2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1,
    2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1, 1, 2
  ]
/-- Dual cover for n = 7. -/
def lpDualSets7 : List (Nat × List Nat) := [
  (2, [0, 28]),
  (1, [0, 31]),
  (1, [0, 41]),
  (2, [1, 24, 37]),
  (2, [1, 26, 31]),
  (4, [2, 21, 35]),
  (4, [3, 19, 38]),
  (2, [4, 20, 30]),
  (2, [4, 24, 37]),
  (2, [5, 18, 36]),
  (2, [5, 18, 39]),
  (2, [6, 23, 39]),
  (2, [6, 23, 40]),
  (2, [7, 15, 40]),
  (1, [7, 29]),
  (1, [7, 41]),
  (2, [8, 15, 33]),
  (1, [8, 29]),
  (1, [8, 34]),
  (4, [9, 17]),
  (2, [10, 14, 36]),
  (2, [10, 28]),
  (4, [11, 25, 32]),
  (2, [12, 14, 34]),
  (2, [12, 26, 29]),
  (2, [13, 16, 33]),
  (2, [13, 20, 30]),
  (2, [16, 41]),
  (3, [22, 27]),
  (1, [22, 31]),
  (1, [27, 34])
]
def lpPrimalW8 : Array Nat := Array.mk [
    6, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4,
    5, 4, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 3, 4, 4, 4, 4, 4, 4, 3, 4,
    4, 4, 4, 6, 4, 4, 4, 3, 4, 3, 3, 4, 4, 4, 4, 4, 6, 4, 4, 4, 3, 4, 4, 3,
    4, 4, 4, 6, 4, 4, 4, 4, 4, 4, 4, 3, 4, 3, 4, 4, 4, 6, 6, 4, 4, 4, 4, 4,
    5, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 3, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 3, 4, 3, 4, 4, 4, 6
  ]
/-- Dual cover for n = 8. -/
def lpDualSets8 : List (Nat × List Nat) := [
  (3, [0, 131]),
  (1, [1, 78, 120]),
  (1, [1, 81, 123]),
  (1, [1, 82, 99]),
  (2, [2, 73, 97]),
  (1, [2, 74, 97]),
  (2, [3, 69, 100]),
  (1, [3, 81, 100]),
  (1, [4, 67, 120]),
  (2, [4, 82, 99]),
  (3, [5, 65, 98]),
  (3, [6, 77, 118]),
  (1, [7, 62, 119]),
  (2, [7, 74, 93]),
  (3, [8, 59, 95]),
  (3, [9, 86, 91]),
  (3, [10, 60, 113]),
  (3, [11, 85, 96]),
  (3, [12, 58, 83, 125]),
  (1, [13, 67, 106]),
  (1, [13, 67, 120]),
  (1, [13, 76, 126]),
  (3, [14, 54, 124]),
  (3, [15, 79, 130]),
  (2, [16, 71, 116]),
  (1, [16, 71, 123]),
  (3, [17, 66, 128]),
  (3, [18, 87, 101]),
  (3, [19, 52, 117]),
  (3, [20, 53, 122]),
  (2, [21, 78, 126]),
  (1, [21, 88, 102]),
  (1, [22, 50, 104]),
  (2, [22, 76, 121]),
  (3, [23, 72, 129]),
  (3, [24, 63, 127]),
  (2, [25, 43, 106]),
  (1, [25, 45, 105]),
  (1, [26, 43, 121]),
  (2, [26, 62, 119]),
  (2, [27, 48, 104]),
  (1, [27, 48, 109]),
  (3, [28, 90]),
  (1, [29, 44, 116]),
  (2, [29, 88, 102]),
  (3, [30, 84, 94]),
  (3, [31, 56, 112]),
  (3, [32, 70, 92]),
  (2, [33, 80, 105]),
  (1, [33, 80, 108]),
  (3, [34, 42, 107]),
  (3, [35, 61, 103]),
  (3, [36, 55, 57, 110]),
  (2, [37, 44, 108]),
  (1, [37, 45, 73]),
  (2, [38, 50, 109]),
  (1, [38, 69, 93]),
  (3, [39, 46, 68, 115]),
  (3, [40, 49, 111]),
  (3, [41, 47, 114]),
  (1, [45, 81, 123]),
  (3, [51, 64]),
  (3, [75, 89])
]

theorem mt4_ok : checkTreeAt mt4Root 0 masks4Lit = true := by decide +kernel
theorem gen4_ok : checkDihedralGenerators60 2 mt4Root rotT4Root reflT4Root masks4Lit ekrEarBits4 rotBitMap4 rotInvBitMap4 reflBitMap4 reflInvBitMap4 genPerms4W = true := by decide +kernel
theorem avail4_init_ok : chunksToList60 2 avail4Mask_0 (fun xs => listEqNat xs (List.range 2)) = true := by decide +kernel
theorem avail4_end_ok : chunksToList60 2 avail4Mask_1 List.isEmpty = true := by decide +kernel
theorem s4_ok_0 : checkStageChunk60 2 mt4Root masks4Lit ekrEarBits4 1 subSpecT4Root 0 rotT4Root reflT4Root avail4Mask_0 avail4Mask_1 s4ChunkW_0 = true := by decide +kernel
theorem mt5_ok : checkTreeAt mt5Root 0 masks5Lit = true := by decide +kernel
theorem gen5_ok : checkDihedralGenerators60 5 mt5Root rotT5Root reflT5Root masks5Lit ekrEarBits5 rotBitMap5 rotInvBitMap5 reflBitMap5 reflInvBitMap5 genPerms5W = true := by decide +kernel
theorem avail5_init_ok : chunksToList60 5 avail5Mask_0 (fun xs => listEqNat xs (List.range 5)) = true := by decide +kernel
theorem avail5_end_ok : chunksToList60 5 avail5Mask_1 List.isEmpty = true := by decide +kernel
theorem s5_ok_0 : checkStageChunk60 5 mt5Root masks5Lit ekrEarBits5 2 subSpecT5Root 0 rotT5Root reflT5Root avail5Mask_0 avail5Mask_1 s5ChunkW_0 = true := by decide +kernel
theorem mt6_ok : checkTreeAt mt6Root 0 masks6Lit = true := by decide +kernel
theorem gen6_ok : checkDihedralGenerators60 14 mt6Root rotT6Root reflT6Root masks6Lit ekrEarBits6 rotBitMap6 rotInvBitMap6 reflBitMap6 reflInvBitMap6 genPerms6W = true := by decide +kernel
theorem sub6_ok_0 : checkSubgoal60 14 mt6Root masks6Lit ekrEarBits6 5 subSpecT6Root 0 subTree6W_0 = true := by decide +kernel
theorem avail6_init_ok : chunksToList60 14 avail6Mask_0 (fun xs => listEqNat xs (List.range 14)) = true := by decide +kernel
theorem avail6_end_ok : chunksToList60 14 avail6Mask_2 List.isEmpty = true := by decide +kernel
theorem s6_ok_0 : checkStageChunk60 14 mt6Root masks6Lit ekrEarBits6 5 subSpecT6Root 1 rotT6Root reflT6Root avail6Mask_0 avail6Mask_1 s6ChunkW_0 = true := by decide +kernel
theorem s6_ok_1 : checkStageChunk60 14 mt6Root masks6Lit ekrEarBits6 5 subSpecT6Root 1 rotT6Root reflT6Root avail6Mask_1 avail6Mask_2 s6ChunkW_1 = true := by decide +kernel
theorem mt7_ok : checkTreeAt mt7Root 0 masks7Lit = true := by decide +kernel
theorem gen7_ok : checkDihedralGenerators60 42 mt7Root rotT7Root reflT7Root masks7Lit ekrEarBits7 rotBitMap7 rotInvBitMap7 reflBitMap7 reflInvBitMap7 genPerms7W = true := by decide +kernel
theorem sub7_ok_0 : checkSubgoal60 42 mt7Root masks7Lit ekrEarBits7 14 subSpecT7Root 0 subTree7W_0 = true := by decide +kernel
theorem sub7_ok_1 : checkSubgoal60 42 mt7Root masks7Lit ekrEarBits7 14 subSpecT7Root 1 subTree7W_1 = true := by decide +kernel
theorem avail7_init_ok : chunksToList60 42 avail7Mask_0 (fun xs => listEqNat xs (List.range 42)) = true := by decide +kernel
theorem avail7_end_ok : chunksToList60 42 avail7Mask_2 List.isEmpty = true := by decide +kernel
theorem s7_ok_0 : checkStageChunk60 42 mt7Root masks7Lit ekrEarBits7 14 subSpecT7Root 2 rotT7Root reflT7Root avail7Mask_0 avail7Mask_1 s7ChunkW_0 = true := by decide +kernel
theorem s7_ok_1 : checkStageChunk60 42 mt7Root masks7Lit ekrEarBits7 14 subSpecT7Root 2 rotT7Root reflT7Root avail7Mask_1 avail7Mask_2 s7ChunkW_1 = true := by decide +kernel
theorem mt8_ok : checkTreeAt mt8Root 0 masks8Lit = true := by decide +kernel
theorem gen8_ok : checkDihedralGenerators60 132 mt8Root rotT8Root reflT8Root masks8Lit ekrEarBits8 rotBitMap8 rotInvBitMap8 reflBitMap8 reflInvBitMap8 genPerms8W = true := by decide +kernel
theorem sub8_ok_0 : checkSubgoal60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 0 subTree8W_0 = true := by decide +kernel
theorem sub8_ok_1 : checkSubgoal60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 1 subTree8W_1 = true := by decide +kernel
theorem sub8_ok_2 : checkSubgoal60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 2 subTree8W_2 = true := by decide +kernel
theorem sub8_ok_3 : checkSubgoal60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 3 subTree8W_3 = true := by decide +kernel
theorem sub8_ok_4 : checkSubgoal60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 4 subTree8W_4 = true := by decide +kernel
theorem sub8_ok_5 : checkSubgoal60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 5 subTree8W_5 = true := by decide +kernel
theorem sub8_ok_6 : checkSubgoal60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 6 subTree8W_6 = true := by decide +kernel
theorem sub8_ok_7 : checkSubgoal60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 7 subTree8W_7 = true := by decide +kernel
theorem avail8_init_ok : chunksToList60 132 avail8Mask_0 (fun xs => listEqNat xs (List.range 132)) = true := by decide +kernel
theorem avail8_end_ok : chunksToList60 132 avail8Mask_6 List.isEmpty = true := by decide +kernel
theorem s8_ok_0 : checkStageChunk60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 8 rotT8Root reflT8Root avail8Mask_0 avail8Mask_1 s8ChunkW_0 = true := by decide +kernel
theorem s8_ok_1 : checkStageChunk60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 8 rotT8Root reflT8Root avail8Mask_1 avail8Mask_2 s8ChunkW_1 = true := by decide +kernel
theorem s8_ok_2 : checkStageChunk60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 8 rotT8Root reflT8Root avail8Mask_2 avail8Mask_3 s8ChunkW_2 = true := by decide +kernel
theorem s8_ok_3 : checkStageChunk60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 8 rotT8Root reflT8Root avail8Mask_3 avail8Mask_4 s8ChunkW_3 = true := by decide +kernel
theorem s8_ok_4 : checkStageChunk60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 8 rotT8Root reflT8Root avail8Mask_4 avail8Mask_5 s8ChunkW_4 = true := by decide +kernel
theorem s8_ok_5 : checkStageChunk60 132 mt8Root masks8Lit ekrEarBits8 42 subSpecT8Root 8 rotT8Root reflT8Root avail8Mask_5 avail8Mask_6 s8ChunkW_5 = true := by decide +kernel
theorem mt9_ok : checkTreeAt mt9Root 0 masks9Lit = true := by decide +kernel
theorem gen9_ok : checkDihedralGenerators60 429 mt9Root rotT9Root reflT9Root masks9Lit ekrEarBits9 rotBitMap9 rotInvBitMap9 reflBitMap9 reflInvBitMap9 genPerms9W = true := by decide +kernel
theorem sub9_ok_0 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 0 subTree9W_0 = true := by decide +kernel
theorem sub9_ok_1 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 1 subTree9W_1 = true := by decide +kernel
theorem sub9_ok_2 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 2 subTree9W_2 = true := by decide +kernel
theorem sub9_ok_3 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 3 subTree9W_3 = true := by decide +kernel
theorem sub9_ok_4 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 4 subTree9W_4 = true := by decide +kernel
theorem sub9_ok_5 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 5 subTree9W_5 = true := by decide +kernel
theorem sub9_ok_6 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 6 subTree9W_6 = true := by decide +kernel
theorem sub9_ok_7 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 7 subTree9W_7 = true := by decide +kernel
theorem sub9_ok_8 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 8 subTree9W_8 = true := by decide +kernel
theorem sub9_ok_9 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 9 subTree9W_9 = true := by decide +kernel
theorem sub9_ok_10 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 10 subTree9W_10 = true := by decide +kernel
theorem sub9_ok_11 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 11 subTree9W_11 = true := by decide +kernel
theorem sub9_ok_12 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 12 subTree9W_12 = true := by decide +kernel
theorem sub9_ok_13 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 13 subTree9W_13 = true := by decide +kernel
theorem sub9_ok_14 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 14 subTree9W_14 = true := by decide +kernel
theorem sub9_ok_15 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 15 subTree9W_15 = true := by decide +kernel
theorem sub9_ok_16 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 16 subTree9W_16 = true := by decide +kernel
theorem sub9_ok_17 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 17 subTree9W_17 = true := by decide +kernel
theorem sub9_ok_18 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 18 subTree9W_18 = true := by decide +kernel
theorem sub9_ok_19 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 19 subTree9W_19 = true := by decide +kernel
theorem sub9_ok_20 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 20 subTree9W_20 = true := by decide +kernel
theorem sub9_ok_21 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 21 subTree9W_21 = true := by decide +kernel
theorem sub9_ok_22 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 22 subTree9W_22 = true := by decide +kernel
theorem sub9_ok_23 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 23 subTree9W_23 = true := by decide +kernel
theorem sub9_ok_24 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 24 subTree9W_24 = true := by decide +kernel
theorem sub9_ok_25 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 25 subTree9W_25 = true := by decide +kernel
theorem sub9_ok_26 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 26 subTree9W_26 = true := by decide +kernel
theorem sub9_ok_27 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 27 subTree9W_27 = true := by decide +kernel
theorem sub9_ok_28 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 28 subTree9W_28 = true := by decide +kernel
theorem sub9_ok_29 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 29 subTree9W_29 = true := by decide +kernel
theorem sub9_ok_30 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 30 subTree9W_30 = true := by decide +kernel
theorem sub9_ok_31 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 31 subTree9W_31 = true := by decide +kernel
theorem sub9_ok_32 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 32 subTree9W_32 = true := by decide +kernel
theorem sub9_ok_33 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 33 subTree9W_33 = true := by decide +kernel
theorem sub9_ok_34 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 34 subTree9W_34 = true := by decide +kernel
theorem sub9_ok_35 : checkSubgoal60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 35 subTree9W_35 = true := by decide +kernel
theorem avail9_init_ok : chunksToList60 429 avail9Mask_0 (fun xs => listEqNat xs (List.range 429)) = true := by decide +kernel
theorem avail9_end_ok : chunksToList60 429 avail9Mask_16 List.isEmpty = true := by decide +kernel
theorem s9_ok_0 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_0 avail9Mask_1 s9ChunkW_0 = true := by decide +kernel
theorem s9_ok_1 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_1 avail9Mask_2 s9ChunkW_1 = true := by decide +kernel
theorem s9_ok_2 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_2 avail9Mask_3 s9ChunkW_2 = true := by decide +kernel
theorem s9_ok_3 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_3 avail9Mask_4 s9ChunkW_3 = true := by decide +kernel
theorem s9_ok_4 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_4 avail9Mask_5 s9ChunkW_4 = true := by decide +kernel
theorem s9_ok_5 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_5 avail9Mask_6 s9ChunkW_5 = true := by decide +kernel
theorem s9_ok_6 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_6 avail9Mask_7 s9ChunkW_6 = true := by decide +kernel
theorem s9_ok_7 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_7 avail9Mask_8 s9ChunkW_7 = true := by decide +kernel
theorem s9_ok_8 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_8 avail9Mask_9 s9ChunkW_8 = true := by decide +kernel
theorem s9_ok_9 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_9 avail9Mask_10 s9ChunkW_9 = true := by decide +kernel
theorem s9_ok_10 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_10 avail9Mask_11 s9ChunkW_10 = true := by decide +kernel
theorem s9_ok_11 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_11 avail9Mask_12 s9ChunkW_11 = true := by decide +kernel
theorem s9_ok_12 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_12 avail9Mask_13 s9ChunkW_12 = true := by decide +kernel
theorem s9_ok_13 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_13 avail9Mask_14 s9ChunkW_13 = true := by decide +kernel
theorem s9_ok_14 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_14 avail9Mask_15 s9ChunkW_14 = true := by decide +kernel
theorem s9_ok_15 : checkStageChunk60 429 mt9Root masks9Lit ekrEarBits9 132 subSpecT9Root 36 rotT9Root reflT9Root avail9Mask_15 avail9Mask_16 s9ChunkW_15 = true := by decide +kernel
theorem hmSub7_ok_0 : checkHmSubgoal60 42 mt7Root 11 hmSpecT7Root 0 hmSubTree7W_0 = true := by decide +kernel
theorem hmSub7_ok_1 : checkHmSubgoal60 42 mt7Root 11 hmSpecT7Root 1 hmSubTree7W_1 = true := by decide +kernel
theorem hmSub7_ok_2 : checkHmSubgoal60 42 mt7Root 11 hmSpecT7Root 2 hmSubTree7W_2 = true := by decide +kernel
theorem hmS7_ok_0 : checkHmStageChunk60 42 mt7Root 11 hmSpecT7Root 3 rotT7Root reflT7Root hmAvail7Mask_0 hmAvail7Mask_1 hmS7ChunkW_0 = true := by decide +kernel
theorem hmS7_ok_1 : checkHmStageChunk60 42 mt7Root 11 hmSpecT7Root 3 rotT7Root reflT7Root hmAvail7Mask_1 hmAvail7Mask_2 hmS7ChunkW_1 = true := by decide +kernel
theorem hmAvail7_init_ok : chunksToList60 42 hmAvail7Mask_0 (fun xs => listEqNat xs (List.range 42)) = true := by decide +kernel
theorem hmAvail7_end_ok : chunksToList60 42 hmAvail7Mask_2 List.isEmpty = true := by decide +kernel
theorem hmSub8_ok_0 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 0 hmSubTree8W_0 = true := by decide +kernel
theorem hmSub8_ok_1 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 1 hmSubTree8W_1 = true := by decide +kernel
theorem hmSub8_ok_2 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 2 hmSubTree8W_2 = true := by decide +kernel
theorem hmSub8_ok_3 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 3 hmSubTree8W_3 = true := by decide +kernel
theorem hmSub8_ok_4 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 4 hmSubTree8W_4 = true := by decide +kernel
theorem hmSub8_ok_5 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 5 hmSubTree8W_5 = true := by decide +kernel
theorem hmSub8_ok_6 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 6 hmSubTree8W_6 = true := by decide +kernel
theorem hmSub8_ok_7 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 7 hmSubTree8W_7 = true := by decide +kernel
theorem hmSub8_ok_8 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 8 hmSubTree8W_8 = true := by decide +kernel
theorem hmSub8_ok_9 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 9 hmSubTree8W_9 = true := by decide +kernel
theorem hmSub8_ok_10 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 10 hmSubTree8W_10 = true := by decide +kernel
theorem hmSub8_ok_11 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 11 hmSubTree8W_11 = true := by decide +kernel
theorem hmSub8_ok_12 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 12 hmSubTree8W_12 = true := by decide +kernel
theorem hmSub8_ok_13 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 13 hmSubTree8W_13 = true := by decide +kernel
theorem hmSub8_ok_14 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 14 hmSubTree8W_14 = true := by decide +kernel
theorem hmSub8_ok_15 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 15 hmSubTree8W_15 = true := by decide +kernel
theorem hmSub8_ok_16 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 16 hmSubTree8W_16 = true := by decide +kernel
theorem hmSub8_ok_17 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 17 hmSubTree8W_17 = true := by decide +kernel
theorem hmSub8_ok_18 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 18 hmSubTree8W_18 = true := by decide +kernel
theorem hmSub8_ok_19 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 19 hmSubTree8W_19 = true := by decide +kernel
theorem hmSub8_ok_20 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 20 hmSubTree8W_20 = true := by decide +kernel
theorem hmSub8_ok_21 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 21 hmSubTree8W_21 = true := by decide +kernel
theorem hmSub8_ok_22 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 22 hmSubTree8W_22 = true := by decide +kernel
theorem hmSub8_ok_23 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 23 hmSubTree8W_23 = true := by decide +kernel
theorem hmSub8_ok_24 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 24 hmSubTree8W_24 = true := by decide +kernel
theorem hmSub8_ok_25 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 25 hmSubTree8W_25 = true := by decide +kernel
theorem hmSub8_ok_26 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 26 hmSubTree8W_26 = true := by decide +kernel
theorem hmSub8_ok_27 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 27 hmSubTree8W_27 = true := by decide +kernel
theorem hmSub8_ok_28 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 28 hmSubTree8W_28 = true := by decide +kernel
theorem hmSub8_ok_29 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 29 hmSubTree8W_29 = true := by decide +kernel
theorem hmSub8_ok_30 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 30 hmSubTree8W_30 = true := by decide +kernel
theorem hmSub8_ok_31 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 31 hmSubTree8W_31 = true := by decide +kernel
theorem hmSub8_ok_32 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 32 hmSubTree8W_32 = true := by decide +kernel
theorem hmSub8_ok_33 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 33 hmSubTree8W_33 = true := by decide +kernel
theorem hmSub8_ok_34 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 34 hmSubTree8W_34 = true := by decide +kernel
theorem hmSub8_ok_35 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 35 hmSubTree8W_35 = true := by decide +kernel
theorem hmSub8_ok_36 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 36 hmSubTree8W_36 = true := by decide +kernel
theorem hmSub8_ok_37 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 37 hmSubTree8W_37 = true := by decide +kernel
theorem hmSub8_ok_38 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 38 hmSubTree8W_38 = true := by decide +kernel
theorem hmSub8_ok_39 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 39 hmSubTree8W_39 = true := by decide +kernel
theorem hmSub8_ok_40 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 40 hmSubTree8W_40 = true := by decide +kernel
theorem hmSub8_ok_41 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 41 hmSubTree8W_41 = true := by decide +kernel
theorem hmSub8_ok_42 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 42 hmSubTree8W_42 = true := by decide +kernel
theorem hmSub8_ok_43 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 43 hmSubTree8W_43 = true := by decide +kernel
theorem hmSub8_ok_44 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 44 hmSubTree8W_44 = true := by decide +kernel
theorem hmSub8_ok_45 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 45 hmSubTree8W_45 = true := by decide +kernel
theorem hmSub8_ok_46 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 46 hmSubTree8W_46 = true := by decide +kernel
theorem hmSub8_ok_47 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 47 hmSubTree8W_47 = true := by decide +kernel
theorem hmSub8_ok_48 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 48 hmSubTree8W_48 = true := by decide +kernel
theorem hmSub8_ok_49 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 49 hmSubTree8W_49 = true := by decide +kernel
theorem hmSub8_ok_50 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 50 hmSubTree8W_50 = true := by decide +kernel
theorem hmSub8_ok_51 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 51 hmSubTree8W_51 = true := by decide +kernel
theorem hmSub8_ok_52 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 52 hmSubTree8W_52 = true := by decide +kernel
theorem hmSub8_ok_53 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 53 hmSubTree8W_53 = true := by decide +kernel
theorem hmSub8_ok_54 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 54 hmSubTree8W_54 = true := by decide +kernel
theorem hmSub8_ok_55 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 55 hmSubTree8W_55 = true := by decide +kernel
theorem hmSub8_ok_56 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 56 hmSubTree8W_56 = true := by decide +kernel
theorem hmSub8_ok_57 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 57 hmSubTree8W_57 = true := by decide +kernel
theorem hmSub8_ok_58 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 58 hmSubTree8W_58 = true := by decide +kernel
theorem hmSub8_ok_59 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 59 hmSubTree8W_59 = true := by decide +kernel
theorem hmSub8_ok_60 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 60 hmSubTree8W_60 = true := by decide +kernel
theorem hmSub8_ok_61 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 61 hmSubTree8W_61 = true := by decide +kernel
theorem hmSub8_ok_62 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 62 hmSubTree8W_62 = true := by decide +kernel
theorem hmSub8_ok_63 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 63 hmSubTree8W_63 = true := by decide +kernel
theorem hmSub8_ok_64 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 64 hmSubTree8W_64 = true := by decide +kernel
theorem hmSub8_ok_65 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 65 hmSubTree8W_65 = true := by decide +kernel
theorem hmSub8_ok_66 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 66 hmSubTree8W_66 = true := by decide +kernel
theorem hmSub8_ok_67 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 67 hmSubTree8W_67 = true := by decide +kernel
theorem hmSub8_ok_68 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 68 hmSubTree8W_68 = true := by decide +kernel
theorem hmSub8_ok_69 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 69 hmSubTree8W_69 = true := by decide +kernel
theorem hmSub8_ok_70 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 70 hmSubTree8W_70 = true := by decide +kernel
theorem hmSub8_ok_71 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 71 hmSubTree8W_71 = true := by decide +kernel
theorem hmSub8_ok_72 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 72 hmSubTree8W_72 = true := by decide +kernel
theorem hmSub8_ok_73 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 73 hmSubTree8W_73 = true := by decide +kernel
theorem hmSub8_ok_74 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 74 hmSubTree8W_74 = true := by decide +kernel
theorem hmSub8_ok_75 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 75 hmSubTree8W_75 = true := by decide +kernel
theorem hmSub8_ok_76 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 76 hmSubTree8W_76 = true := by decide +kernel
theorem hmSub8_ok_77 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 77 hmSubTree8W_77 = true := by decide +kernel
theorem hmSub8_ok_78 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 78 hmSubTree8W_78 = true := by decide +kernel
theorem hmSub8_ok_79 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 79 hmSubTree8W_79 = true := by decide +kernel
theorem hmSub8_ok_80 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 80 hmSubTree8W_80 = true := by decide +kernel
theorem hmSub8_ok_81 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 81 hmSubTree8W_81 = true := by decide +kernel
theorem hmSub8_ok_82 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 82 hmSubTree8W_82 = true := by decide +kernel
theorem hmSub8_ok_83 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 83 hmSubTree8W_83 = true := by decide +kernel
theorem hmSub8_ok_84 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 84 hmSubTree8W_84 = true := by decide +kernel
theorem hmSub8_ok_85 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 85 hmSubTree8W_85 = true := by decide +kernel
theorem hmSub8_ok_86 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 86 hmSubTree8W_86 = true := by decide +kernel
theorem hmSub8_ok_87 : checkHmSubgoal60 132 mt8Root 32 hmSpecT8Root 87 hmSubTree8W_87 = true := by decide +kernel
theorem hmS8_ok_0 : checkHmStageChunk60 132 mt8Root 32 hmSpecT8Root 88 rotT8Root reflT8Root hmAvail8Mask_0 hmAvail8Mask_1 hmS8ChunkW_0 = true := by decide +kernel
theorem hmS8_ok_1 : checkHmStageChunk60 132 mt8Root 32 hmSpecT8Root 88 rotT8Root reflT8Root hmAvail8Mask_1 hmAvail8Mask_2 hmS8ChunkW_1 = true := by decide +kernel
theorem hmS8_ok_2 : checkHmStageChunk60 132 mt8Root 32 hmSpecT8Root 88 rotT8Root reflT8Root hmAvail8Mask_2 hmAvail8Mask_3 hmS8ChunkW_2 = true := by decide +kernel
theorem hmS8_ok_3 : checkHmStageChunk60 132 mt8Root 32 hmSpecT8Root 88 rotT8Root reflT8Root hmAvail8Mask_3 hmAvail8Mask_4 hmS8ChunkW_3 = true := by decide +kernel
theorem hmS8_ok_4 : checkHmStageChunk60 132 mt8Root 32 hmSpecT8Root 88 rotT8Root reflT8Root hmAvail8Mask_4 hmAvail8Mask_5 hmS8ChunkW_4 = true := by decide +kernel
theorem hmS8_ok_5 : checkHmStageChunk60 132 mt8Root 32 hmSpecT8Root 88 rotT8Root reflT8Root hmAvail8Mask_5 hmAvail8Mask_6 hmS8ChunkW_5 = true := by decide +kernel
theorem hmAvail8_init_ok : chunksToList60 132 hmAvail8Mask_0 (fun xs => listEqNat xs (List.range 132)) = true := by decide +kernel
theorem hmAvail8_end_ok : chunksToList60 132 hmAvail8Mask_6 List.isEmpty = true := by decide +kernel

end KalaiMeagher
