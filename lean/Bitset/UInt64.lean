module

public import Std.Tactic.BVDecide

@[expose] public section

namespace UInt64

def testBit (word : UInt64) (bit : UInt64) : Bool := word &&& (1 <<< bit) != 0

def setBit (word : UInt64) (bit : UInt64) : UInt64 := word ||| (1 <<< bit)

def wordSubset (a b : UInt64) : Bool := a &&& ~~~b == 0

@[grind =]
theorem testBit_setBit (word : UInt64) (i j : UInt64) (hi : i < 64) (hj : j < 64) :
    (word.setBit i).testBit j = (i == j || word.testBit j) := by
  simp [testBit, setBit, bne]; bv_decide

@[simp, grind =]
theorem testBit_or (a b j : UInt64) :
    (a ||| b).testBit j = (a.testBit j || b.testBit j) := by
  simp [testBit, bne]; bv_decide

theorem wordSubset_iff_testBit (a b : UInt64) :
    a.wordSubset b ↔ ∀ j < 64, a.testBit (.ofNat j) → b.testBit (.ofNat j) := by
  simp +contextual [wordSubset, testBit, ← UInt64.toBitVec_inj,
    ← BitVec.twoPow_eq, BitVec.eq_of_getElem_eq_iff, Nat.mod_eq_of_lt]

@[grind =]
theorem wordSubset_eq_or_beq (a b : UInt64) : a.wordSubset b = (b ||| a == b) := by
  simp [wordSubset]; bv_decide

end UInt64

end
