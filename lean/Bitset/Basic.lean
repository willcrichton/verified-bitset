import Mathlib.Data.Fintype.Basic
import Std.WP
import Bitset.UInt64

abbrev numWords (w : Nat) := (w + 63) / 64

abbrev wf {w : Nat} (words : Vector UInt64 (numWords w)) : Prop :=
  ∀ (idx : Fin (numWords w)) (bit : Fin 64),
  w ≤ 64 * idx + bit → words[idx].testBit (.ofNat bit) = false

structure Bitset (w : Nat) where
  words : Vector UInt64 (numWords w)
  hwf : wf words
deriving Repr

namespace Bitset

variable {w : Nat}

def empty (w : Nat) : Bitset w := {
  words := Vector.replicate (numWords w) 0,
  hwf := by simp [wf, UInt64.testBit]
}

@[grind] def coords (n : Fin w) : Fin (numWords w) × UInt64 :=
  (⟨n.val / 64, by grind⟩, UInt64.ofNat (n % 64))

def contains (this : Bitset w) (n : Fin w) : Bool :=
  let c := Bitset.coords n
  let word := this.words[c.fst]
  word.testBit c.snd

protected def insert (this : Bitset w) (n : Fin w) : Bitset w :=
  let c := coords n
  let new_word := this.words[c.fst].setBit c.snd
  let words := this.words.set c.fst new_word
  { words, hwf := by grind [this.hwf]}

def isSubset (this other : Bitset w) : Bool :=
  this.words.isEqv other.words UInt64.wordSubset

def unionImpWords {n} (this other : Vector UInt64 n) : Vector UInt64 n × Bool := Id.run do
  let mut this := this
  let mut changed := false
  for h : i in [0 : n], other_word in other do
    let old_word := this[i]
    let new_word := old_word ||| other_word
    changed := changed || new_word != old_word
    this := this.set i new_word
  return (this, changed)

open Std.WP in
set_option experimental.vcgen true in
theorem unionImpWords_spec {n} (this other : Vector UInt64 n) :
    (∀ j : Fin n, (unionImpWords this other).1[j] = this[j] ||| other[j])
    ∧ (unionImpWords this other).2 = !other.isEqv this UInt64.wordSubset := by
  generalize h : unionImpWords this other = r
  apply Id.of_run_eq_wp h
  simp only [Std.toStream, Std.Stream.next?, Std.Rii.Sliceable.mkSlice]
  vcgen invariants
  · fun pref _ (ws, changed, s) =>
      (∀ j (_ : j < n), ws[j] = if j < pref.length then this[j] ||| other[j] else this[j])
      ∧ (changed ↔ ∃ j, ∃ (_ : j < n), j < pref.length ∧ !(other[j].wordSubset this[j]))
      ∧ s = other.toArray.toSubarray pref.length
  with finish [Array.toSubarray, Vector.isEqv_iff_rel]

def unionImp (this other : Bitset w) : Bitset w × Bool :=
  let r := unionImpWords this.words other.words
  ({ words := r.1, hwf := by grind [unionImpWords_spec, this.hwf, other.hwf] }, r.2)

def unionFunc (this other : Bitset w) : Bitset w × Bool :=
  let changed := !other.isSubset this
  let words := this.words.mapFinIdx fun i word _ => word ||| other.words[i]
  ({ words, hwf := by grind [this.hwf, other.hwf] }, changed)

def unionInd (this other : Bitset w) (i := 0) (changed := false) : Bitset w × Bool :=
  if h : i < numWords w then
    let old := this.words[i]
    let new := old ||| other.words[i]
    let this := { words := this.words.set i new, hwf := by grind [this.hwf, other.hwf] }
    unionInd this other (i + 1) (changed || new != old)
  else (this, changed)

theorem unionInd_spec (this other : Bitset w) (i : Nat) (changed : Bool) :
  (∀ j : Fin (numWords w), (unionInd this other i changed).1.words[j] = if i ≤ j then this.words[j] ||| other.words[j] else this.words[j])
  ∧ ((unionInd this other i changed).2 ↔ changed ∨ ∃ j : Fin (numWords w), i ≤ j ∧ !(other.words[j].wordSubset this.words[j])) := by
  rw [Fin.forall_iff, Fin.exists_iff]
  fun_induction unionInd this other i changed <;> grind

def toFinset (this : Bitset w) : Finset (Fin w) :=
  Finset.univ.filter (this.contains ·)

@[simp]
theorem mem_toFinset {s : Bitset w} {k : Fin w} : k ∈ s.toFinset ↔ s.contains k
 := by simp [toFinset]

theorem toFinset_empty (w : Nat)
  : (Bitset.empty w).toFinset = ∅
  := by ext; simp [empty, contains, UInt64.testBit]

theorem toFinset_contains (s : Bitset w) (k : Fin w)
  : s.contains k = (k ∈ s.toFinset)
  := by simp

theorem toFinset_insert (s : Bitset w) (k : Fin w)
  : (s.insert k).toFinset = insert k s.toFinset
  := by ext; simp [contains, Bitset.insert]; grind

theorem toFinset_isSubset (s1 s2 : Bitset w)
  : s1.isSubset s2 ↔ s1.toFinset ⊆ s2.toFinset := by
  simp [isSubset, Vector.isEqv_iff_rel, Finset.subset_iff, UInt64.wordSubset_iff_testBit]
  refine ⟨by grind [contains], fun h i hi j hj hb => ?_⟩
  have := @h ⟨64 * i + j, by grind [s1.hwf ⟨i, hi⟩ ⟨j, hj⟩]⟩
  grind [contains]

theorem toFinset_unionImp_words (s1 s2 : Bitset w)
  : (s1.unionImp s2).1.toFinset = s1.toFinset ∪ s2.toFinset := by
  ext k; simp [contains, unionImp, (unionImpWords_spec s1.words s2.words).1 (coords k).1]

theorem toFinset_unionImp_changed (s1 s2 : Bitset w)
  : (s1.unionImp s2).2 ↔ (s1.unionImp s2).1.toFinset ≠ s1.toFinset := by
  rw [toFinset_unionImp_words]; simp [unionImp, unionImpWords_spec, isSubset, ← toFinset_isSubset]

theorem toFinset_unionFunc_words (s1 s2 : Bitset w)
  : (s1.unionFunc s2).1.toFinset = s1.toFinset ∪ s2.toFinset := by
  ext k; simp [contains, unionFunc]

theorem toFinset_unionFunc_changed (s1 s2 : Bitset w)
  : (s1.unionFunc s2).2 ↔ (s1.unionFunc s2).1.toFinset ≠ s1.toFinset := by
  rw [toFinset_unionFunc_words]; simp [unionFunc, ← toFinset_isSubset]

theorem toFinset_unionInd_words (s1 s2 : Bitset w)
  : (s1.unionInd s2).1.toFinset = s1.toFinset ∪ s2.toFinset := by
  ext k; simp [contains, (unionInd_spec s1 s2 0 false).1 (coords k).1]

theorem toFinset_unionInd_changed (s1 s2 : Bitset w)
  : (s1.unionInd s2).2 ↔ (s1.unionInd s2).1.toFinset ≠ s1.toFinset := by
  rw [toFinset_unionInd_words]; simp [unionInd_spec, isSubset, Vector.isEqv_iff_rel, Fin.exists_iff, ← toFinset_isSubset]

end Bitset

#guard ((Bitset.empty 10).insert 3).contains 3
#guard
  let s1 := (Bitset.empty 130).insert 3
  let s2 := (Bitset.empty 130).insert 129
  let (_, changed) := s1.unionImp s2
  changed
