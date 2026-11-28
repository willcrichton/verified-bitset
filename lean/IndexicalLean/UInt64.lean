import Std.Tactic.BVDecide

namespace UInt64

def testBit (word : UInt64) (bit : UInt64) : Bool := word &&& (1 <<< bit) ≠ 0

def setBit (word : UInt64) (bit : UInt64) := word ||| (1 <<< bit)

@[grind =]
theorem testBit_setBit (word : UInt64) (i j : UInt64) (hi : i < 64) (hj : j < 64) :
  (word.setBit i).testBit j = (i == j || word.testBit j)
  := by simp [testBit, setBit]; bv_decide

@[simp, grind =]
theorem testBit_or (a b j : UInt64) :
  (a ||| b).testBit j = (a.testBit j || b.testBit j)
  := by simp [testBit]; bv_decide

theorem and_not_eq_zero_iff (a b : UInt64) :
    a &&& ~~~b = 0 ↔ ∀ j < 64, a.testBit (.ofNat j) → b.testBit (.ofNat j) := by
  simp +contextual [testBit, ← UInt64.toBitVec_inj, ← BitVec.twoPow_eq,
    BitVec.eq_of_getElem_eq_iff, Nat.mod_eq_of_lt]

theorem or_eq_left_iff (a b : UInt64) : a ||| b = a ↔ b &&& ~~~a = 0 := by
  bv_decide

end UInt64
