module

public import Mathlib.Data.Fintype.Basic
public import Std.WP
public import Bitset.UInt64
meta import Bitset.UInt64
import all Init.Data.Vector.Stream
import all Init.Data.Array.Subarray

public section

abbrev Bitset.numWords (d : Nat) : Nat := (d + 63) / 64

abbrev Bitset.WF {d : Nat} (words : Vector UInt64 (Bitset.numWords d)) : Prop :=
  ∀ (idx : Fin (Bitset.numWords d)) (bit : Fin 64),
  d ≤ 64 * idx + bit → words[idx].testBit (.ofNat bit) = false

structure Bitset (d : Nat) where
  words : Vector UInt64 (Bitset.numWords d)
  wf : Bitset.WF words

namespace Bitset

variable {d : Nat}

def empty (d : Nat) : Bitset d where
  words := Vector.replicate (numWords d) 0
  wf := by simp [WF, UInt64.testBit]

@[grind] def coords (n : Fin d) : Fin (numWords d) × UInt64 :=
  (⟨n / 64, by grind⟩, UInt64.ofNat (n % 64))

def contains (s : Bitset d) (n : Fin d) : Bool :=
  let (idx, bit) := coords n
  let word := s.words[idx]
  word.testBit bit

protected def insert (s : Bitset d) (n : Fin d) : Bitset d :=
  let (eq := _) (idx, bit) := coords n
  let words := s.words.modify idx (·.setBit bit)
  { words, wf := by grind [s.wf] }

def isSubset (s t : Bitset d) : Bool :=
  s.words.isEqv t.words UInt64.wordSubset

def unionImpWords {n} (s t : Vector UInt64 n) : Vector UInt64 n × Bool := Id.run do
  let mut s' := s
  let mut Δ := false
  for h : i in [0 : n], tw in t do
    let sw := s'[i]
    let sw' := sw ||| tw
    Δ := Δ || sw' != sw
    s' := s'.set i sw'
  return (s', Δ)

open Std.WP in
set_option experimental.vcgen true in
theorem unionImpWords_spec {n} (s t : Vector UInt64 n) :
    let (words', Δ) := unionImpWords s t
    (∀ j : Fin n, words'[j] = s[j] ||| t[j])
    ∧ Δ = !t.isEqv s UInt64.wordSubset := by
  generalize h : unionImpWords s t = r
  apply Id.of_run_eq_wp h
  simp only [Std.toStream, Std.Stream.next?, Std.Rii.Sliceable.mkSlice]
  vcgen invariants
  · fun pref _ (ws, Δ, sub) =>
      (∀ j (_ : j < n), ws[j] = if j < pref.length then s[j] ||| t[j] else s[j])
      ∧ (Δ ↔ ∃ j, ∃ (_ : j < n), j < pref.length ∧ !(t[j].wordSubset s[j]))
      ∧ Subarray.array sub = t.toArray ∧ Subarray.start sub = pref.length ∧ Subarray.stop sub = n
  with finish [Subarray.array, Subarray.start, Subarray.stop, Vector.isEqv_iff_rel]

def unionImp (s t : Bitset d) : Bitset d × Bool :=
  let (eq := _) (words', Δ) := unionImpWords s.words t.words
  let s' := {
    words := words',
    wf := by grind [unionImpWords_spec, s.wf, t.wf]
  }
  (s', Δ)

def unionFunc (s t : Bitset d) : Bitset d × Bool :=
  let Δ := !t.isSubset s
  let words := s.words.mapFinIdx fun i word _ => word ||| t.words[i]
  ({ words, wf := by grind [s.wf, t.wf] }, Δ)

def unionInd (s t : Bitset d) : Bitset d × Bool :=
  go s 0 false
where
  go (s : Bitset d) (i : Nat) (Δ : Bool) : Bitset d × Bool :=
    if _ : i < numWords d then
      let sw := s.words[i]
      let sw' := sw ||| t.words[i]
      let s := {
        words := s.words.set i sw',
        wf := by grind [s.wf, t.wf]
      }
      go s (i + 1) (Δ || sw != sw')
    else (s, Δ)

private theorem unionInd.go_spec (t s : Bitset d) (i : Nat) (Δ : Bool) :
    let (s', Δ') := go t s i Δ
    (∀ j : Fin (numWords d), s'.words[j] = if i ≤ j then s.words[j] ||| t.words[j] else s.words[j])
    ∧ (Δ' ↔ Δ ∨ ∃ j : Fin (numWords d), i ≤ j ∧ !(t.words[j].wordSubset s.words[j])) := by
  simp only [Fin.forall_iff, Fin.exists_iff]
  fun_induction go t s i Δ <;> grind

def toFinset (s : Bitset d) : Finset (Fin d) :=
  Finset.univ.filter (s.contains ·)

@[simp]
theorem mem_toFinset {s : Bitset d} {n : Fin d} : n ∈ s.toFinset ↔ s.contains n := by
  simp [toFinset]

theorem toFinset_empty (d : Nat) : (empty d).toFinset = ∅ := by
  ext; simp [empty, contains, UInt64.testBit]

theorem toFinset_contains (s : Bitset d) (n : Fin d) : s.contains n = (n ∈ s.toFinset) := by
  simp

theorem toFinset_insert (s : Bitset d) (n : Fin d) :
    (s.insert n).toFinset = insert n s.toFinset := by
  ext; simp [contains, Bitset.insert]; grind

theorem toFinset_isSubset (s t : Bitset d) :
    s.isSubset t ↔ s.toFinset ⊆ t.toFinset := by
  simp [isSubset, Vector.isEqv_iff_rel, Finset.subset_iff, UInt64.wordSubset_iff_testBit, contains]
  refine ⟨by grind, fun h i hi j hj hb => ?_⟩
  have := @h ⟨64 * i + j, by grind [s.wf ⟨i, hi⟩ ⟨j, hj⟩]⟩
  grind

theorem toFinset_unionImp_words (s t : Bitset d) :
    let (s', _) := s.unionImp t
    s'.toFinset = s.toFinset ∪ t.toFinset := by
  have := unionImpWords_spec s.words t.words
  simp_all [unionImp, Finset.ext_iff, contains]

theorem toFinset_unionImp_Δ (s t : Bitset d) :
    let (s', Δ) := s.unionImp t
    Δ ↔ s'.toFinset ≠ s.toFinset := by
  have := toFinset_unionImp_words s t
  have := unionImpWords_spec s.words t.words
  simp_all [unionImp, isSubset, ← toFinset_isSubset]

theorem toFinset_unionFunc_words (s t : Bitset d) :
    let (s', _) := s.unionFunc t
    s'.toFinset = s.toFinset ∪ t.toFinset := by ext; simp [contains]

theorem toFinset_unionFunc_Δ (s t : Bitset d) :
    let (s', Δ) := s.unionFunc t
    Δ ↔ s'.toFinset ≠ s.toFinset := by
  have := toFinset_unionFunc_words s t
  simp_all [unionFunc, ← toFinset_isSubset]

theorem toFinset_unionInd_words (s t : Bitset d) :
    let (s', _) := s.unionInd t
    s'.toFinset = s.toFinset ∪ t.toFinset := by
  have := unionInd.go_spec t s 0 false
  ext; simp_all [contains]

theorem toFinset_unionInd_Δ (s t : Bitset d) :
    let (s', Δ) := s.unionInd t
    Δ ↔ s'.toFinset ≠ s.toFinset := by
  have := toFinset_unionInd_words s t
  have := unionInd.go_spec t s 0 false
  simp_all [unionInd, isSubset, Vector.isEqv_iff_rel, Fin.exists_iff, ← toFinset_isSubset]

end Bitset

end

#guard ((Bitset.empty 10).insert 3).contains 3
#guard
  let s1 := (Bitset.empty 130).insert 3
  let s2 := (Bitset.empty 130).insert 129
  let (_, Δ) := s1.unionImp s2
  Δ
