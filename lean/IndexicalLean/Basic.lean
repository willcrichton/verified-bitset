import Mathlib.Data.Fintype.Basic
import Std.Tactic.BVDecide
import Std.WP

-- Helper functions & theorems to reason about bit operations used in the bitset.
namespace UInt64

def testBit (word : UInt64) (bit : UInt64) : Bool := word &&& (1 <<< bit) ≠ 0

def setBit (word : UInt64) (bit : UInt64) := word ||| (1 <<< bit)

theorem testBit_setBit (word : UInt64) (i j : UInt64) (hi : i < 64) (hj : j < 64) :
  (word.setBit i).testBit j = (i == j || word.testBit j)
  := by simp [testBit, setBit]; bv_decide

theorem testBit_or (a b j : UInt64) :
  (a ||| b).testBit j = (a.testBit j || b.testBit j)
  := by simp [testBit]; bv_decide

theorem and_not_eq_zero_iff (a b : UInt64) :
    a &&& ~~~b = 0 ↔ ∀ j < 64, a.testBit (.ofNat j) → b.testBit (.ofNat j) := by
  simp +contextual [testBit, ← UInt64.toBitVec_inj, ← BitVec.twoPow_eq,
    BitVec.eq_of_getElem_eq_iff, Nat.mod_eq_of_lt]

end UInt64

abbrev numWords (w : Nat) := (w + 63) / 64

@[simp]
abbrev wf {w : Nat} (words : Vector UInt64 (numWords w)) : Prop :=
    ∀ (i : Fin (numWords w)) (j : Fin 64),
    w ≤ 64 * i + j → words[i].testBit (.ofNat j) = false

structure BitSet (w : Nat) where
  words : Vector UInt64 (numWords w)
  hwf : wf words
deriving Repr

namespace BitSet

variable {w : Nat}

def empty (w : Nat) : BitSet w := {
  words := Vector.replicate (numWords w) 0,
  hwf := by simp [UInt64.testBit]
}

abbrev coords (n : Fin w) : Fin (numWords w) × UInt64 :=
  (⟨n.val / 64, by grind⟩, UInt64.ofNat (n % 64))

def contains (this : BitSet w) (k : Fin w) : Bool :=
  let coords := BitSet.coords k
  let word := this.words[coords.fst]
  word.testBit coords.snd

protected def insert (this : BitSet w) (k : Fin w) : BitSet w :=
  match hc : BitSet.coords k with
  | (idx, bit) =>
  let new_word := this.words[idx].setBit bit
  let words := this.words.set idx new_word
  { words, hwf := by grind [this.hwf, UInt64.testBit_setBit]}

def unionWords (this other : Vector UInt64 (numWords w)) : Vector UInt64 (numWords w) := Id.run do
  let mut this := this
  for h : i in [0 : numWords w] do
    this := this.set i (this[i] ||| other[i])
  return this

open Std.Internal.Order in
set_option experimental.vcgen true in
theorem unionWords_eq (a b : Vector UInt64 (numWords w))
  : unionWords a b = Vector.zipWith (· ||| ·) a b := by
  generalize h : unionWords a b = r
  apply Std.WP.Id.of_run_eq_wp h (· = _)
  vcgen [unionWords] invariants
  · fun pref _ ws => ∀ j (_ : j < numWords w),
      ws[j] = if j < pref.length then a[j] ||| b[j] else a[j]
  with finish

def union (this other : BitSet w) : BitSet w :=
  { words := unionWords this.words other.words,
    hwf := by grind [this.hwf, other.hwf, UInt64.testBit_or, unionWords_eq] }

def is_subset (this other : BitSet w) : Bool :=
  this.words.isEqv other.words fun this_word other_word =>
    this_word &&& ~~~other_word == 0

instance : Membership (Fin w) (BitSet w) where
  mem s k := s.contains k

instance (s : BitSet w) (k : Fin w) : Decidable (k ∈ s) :=
  inferInstanceAs (Decidable (_ = true))

@[simp]
def toFinset (this : BitSet w) : Finset (Fin w) :=
  Finset.univ.filter (· ∈ this)

@[simp]
theorem mem_iff_contains {s : BitSet w} {k : Fin w} : k ∈ s ↔ s.contains k :=
  Iff.rfl

theorem toFinset_empty (w : Nat)
  : (BitSet.empty w).toFinset = ∅ := by
  simp [BitSet.empty, BitSet.contains, UInt64.testBit]

theorem toFinset_contains (s : BitSet w) (k : Fin w)
  : s.contains k = (k ∈ s.toFinset) := by
  simp [BitSet.contains]

lemma contains_insert (s : BitSet w) (k k' : Fin w)
  : (s.insert k).contains k' = true ↔ k' = k ∨ s.contains k' = true
  := by
  simp [contains, BitSet.insert]
  grind [UInt64.testBit_setBit]

theorem toFinset_insert (s : BitSet w) (k : Fin w)
  : (s.insert k).toFinset = insert k s.toFinset
  := by ext k'; simp; apply contains_insert

lemma contains_union (s1 s2 : BitSet w) (k : Fin w)
  : (s1.union s2).contains k = true ↔ s1.contains k = true ∨ s2.contains k = true := by
  have h : (s1.union s2).words = Vector.zipWith (· ||| ·) s1.words s2.words := unionWords_eq _ _
  simp [contains, h, UInt64.testBit_or]

theorem toFinset_union (s1 s2 : BitSet w)
  : (s1.union s2).toFinset = s1.toFinset ∪ s2.toFinset := by
  ext k; simp [contains_union]

theorem toFinset_is_subset (s1 s2 : BitSet w)
  : s1.is_subset s2 ↔ s1.toFinset ⊆ s2.toFinset := by
  simp [is_subset, Vector.isEqv_iff_rel, Finset.subset_iff, contains, UInt64.and_not_eq_zero_iff]
  refine ⟨by grind, fun h i hi j hj => ?_⟩
  by_cases hk : 64 * i + j < w
  · grind [@h ⟨64 * i + j, hk⟩]
  · grind [s1.hwf ⟨i, hi⟩ ⟨j, by omega⟩]

end BitSet

#eval
  open BitSet in
  let s := BitSet.empty 10
  let s := s.insert 3
  s.contains 4
