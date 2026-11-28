import Mathlib.Data.Fintype.Basic
import Std.WP
import IndexicalLean.UInt64

abbrev numWords (w : Nat) := (w + 63) / 64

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
  hwf := by simp [wf, UInt64.testBit]
}

@[grind] def coords (n : Fin w) : Fin (numWords w) × UInt64 :=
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
  { words, hwf := by grind [this.hwf]}

def unionWords (this other : Vector UInt64 (numWords w))
    : Vector UInt64 (numWords w) × Bool := Id.run do
  let mut this := this
  let mut changed := false
  for h : i in [0 : numWords w] do
    let old_word := this[i]
    let new_word := old_word ||| other[i]
    changed := changed || new_word != old_word
    this := this.set i new_word
  return (this, changed)

abbrev unionWordsZip (this other : Vector UInt64 (numWords w))
  : Vector UInt64 (numWords w)
  := Vector.zipWith (· ||| ·) this other

open Std.WP in
set_option experimental.vcgen true in
@[simp, grind .]
theorem unionWords_spec (this other : Vector UInt64 (numWords w))
  : (unionWords this other).1 = unionWordsZip this other
    ∧ ((unionWords this other).2 = true ↔ unionWordsZip this other ≠ this) := by
  generalize h : unionWords this other = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun pref _ (ws, changed) =>
      (∀ j (_ : j < numWords w), ws[j] = if j < pref.length then this[j] ||| other[j] else this[j])
      ∧ (changed ↔ ws ≠ this)
  with finish

def union (this other : BitSet w) : BitSet w × Bool :=
  let r := unionWords this.words other.words
  ({ words := r.1,
     hwf := by grind [this.hwf, other.hwf] },
   r.2)

def is_subset (this other : BitSet w) : Bool :=
  this.words.isEqv other.words fun this_word other_word =>
    this_word &&& ~~~other_word == 0

def toFinset (this : BitSet w) : Finset (Fin w) :=
  Finset.univ.filter (this.contains ·)

@[simp]
theorem mem_toFinset {s : BitSet w} {k : Fin w} : k ∈ s.toFinset ↔ s.contains k := by
  simp [toFinset]

theorem toFinset_empty (w : Nat)
  : (BitSet.empty w).toFinset = ∅ := by
  ext k; simp [empty, contains, UInt64.testBit]

theorem toFinset_contains (s : BitSet w) (k : Fin w)
  : s.contains k = (k ∈ s.toFinset) := by
  simp

theorem toFinset_insert (s : BitSet w) (k : Fin w)
  : (s.insert k).toFinset = insert k s.toFinset
  := by
  ext k'
  simp [contains, BitSet.insert]
  grind

theorem testBit_iff_contains (s : BitSet w) (i j : Nat) (hi : i < numWords w) (hj : j < 64)
  : s.words[i].testBit (.ofNat j) ↔ ∃ h : 64 * i + j < w, s.contains ⟨64 * i + j, h⟩ := by
  grind [contains, s.hwf ⟨i, hi⟩ ⟨j, hj⟩]

theorem toFinset_is_subset (s1 s2 : BitSet w)
  : s1.is_subset s2 ↔ s1.toFinset ⊆ s2.toFinset := by
  simp [is_subset, Vector.isEqv_iff_rel, Finset.subset_iff, UInt64.and_not_eq_zero_iff]
  grind [contains, testBit_iff_contains]

theorem toFinset_union (s1 s2 : BitSet w)
  : ((s1.union s2).1.toFinset = s1.toFinset ∪ s2.toFinset)
  ∧ ((s1.union s2).2 = true ↔ (s1.union s2).1.toFinset ≠ s1.toFinset) := by
  have h : (s1.union s2).1.toFinset = s1.toFinset ∪ s2.toFinset := by
    ext k; simp [contains, union]
  refine ⟨h, ?_⟩
  rw [h, Ne, Finset.union_eq_left, ← toFinset_is_subset]
  simp [union, is_subset, Vector.isEqv_iff_rel, Vector.ext_iff, UInt64.or_eq_left_iff]

end BitSet

section Tests
open BitSet

#guard ((BitSet.empty 10).insert 3).contains 3
#guard !((BitSet.empty 10).insert 3).contains 4
#guard (((BitSet.empty 130).insert 3).union ((BitSet.empty 130).insert 129)).2
#guard (((BitSet.empty 130).insert 3).union ((BitSet.empty 130).insert 129)).1.contains 129
#guard !(((BitSet.empty 130).insert 3).union ((BitSet.empty 130).insert 3)).2
#guard !(((BitSet.empty 130).insert 3 |>.insert 129).union ((BitSet.empty 130).insert 129)).2

end Tests
