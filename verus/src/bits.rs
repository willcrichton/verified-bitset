use vstd::prelude::*;

verus! {

#[vstd::contrib::auto_spec]
pub fn has_bit(word: u64, bit: usize) -> bool
  requires bit < 64
{
  word & (1u64 << bit) != 0
}

pub open spec fn word_subset(a: u64, b: u64) -> bool {
  forall |bit: usize| bit < 64 && #[trigger] has_bit(a, bit) ==> has_bit(b, bit)
}

pub broadcast proof fn lemma_has_bit_zero(bit: usize)
  ensures !#[trigger] has_bit(0, bit)
{
  assert(!has_bit(0, bit)) by (bit_vector);
}

pub broadcast proof fn lemma_has_bit_single(bit: usize, i: usize)
  requires bit < 64, i < 64
  ensures #[trigger] has_bit(1u64 << bit, i) == (i == bit)
{
  assert(has_bit(1u64 << bit, i) == (i == bit)) by (bit_vector)
    requires bit < 64, i < 64;
}

pub broadcast proof fn lemma_has_bit_or(a: u64, b: u64, bit: usize)
  requires bit < 64
  ensures #[trigger] has_bit(a | b, bit) == (has_bit(a, bit) || has_bit(b, bit))
{
  assert(has_bit(a | b, bit) == (has_bit(a, bit) || has_bit(b, bit))) by (bit_vector)
    requires bit < 64;
}

pub broadcast proof fn lemma_word_subset(a: u64, b: u64)
  ensures
    #[trigger] word_subset(a, b) <==> a & !b == 0,
    word_subset(a, b) <==> b | a == b,
{
  assert((word_subset(a, b) <==> a & !b == 0) && (word_subset(a, b) <==> b | a == b)) by (bit_vector);
}

pub broadcast group group_has_bit {
  lemma_has_bit_zero,
  lemma_has_bit_single,
  lemma_has_bit_or,
  lemma_word_subset,
}

fn test_bits() {
  broadcast use group_has_bit;
  assert(has_bit(1u64 << 3usize, 3));
  assert(!has_bit(1u64 << 3usize, 4));
  assert(has_bit(0u64 | 1u64 << 5usize, 5));
  let a = 0b0101u64;
  let b = 0b0111u64;
  assert(a & !b == 0) by (bit_vector) requires a == 0b0101u64, b == 0b0111u64;
  assert(b & !a != 0) by (bit_vector) requires a == 0b0101u64, b == 0b0111u64;
  assert(word_subset(a, b) && !word_subset(b, a));
}

}
