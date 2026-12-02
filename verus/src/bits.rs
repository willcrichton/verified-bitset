use vstd::prelude::*;

verus! {

#[vstd::contrib::auto_spec]
pub fn test_bit(word: u64, bit: usize) -> bool
    requires
        bit < 64,
{
    word & (1u64 << bit) != 0
}

#[vstd::contrib::auto_spec]
pub fn set_bit(word: u64, bit: usize) -> u64
    requires
        bit < 64,
{
    word | 1u64 << bit
}

#[vstd::contrib::auto_spec]
pub fn word_subset(a: u64, b: u64) -> bool {
    a & !b == 0
}

pub open spec fn bits_subset(a: u64, b: u64) -> bool {
    forall|bit: usize| bit < 64 && #[trigger] test_bit(a, bit) ==> test_bit(b, bit)
}

pub broadcast proof fn lemma_test_bit_zero(bit: usize)
    ensures
        !#[trigger] test_bit(0, bit),
{
    assert(!test_bit(0, bit)) by (bit_vector);
}

pub broadcast proof fn lemma_test_bit_single(bit: usize, i: usize)
    requires
        bit < 64,
        i < 64,
    ensures
        #[trigger] test_bit(1u64 << bit, i) == (i == bit),
{
    assert(test_bit(1u64 << bit, i) == (i == bit)) by (bit_vector)
        requires
            bit < 64,
            i < 64,
    ;
}

pub broadcast proof fn lemma_test_bit_or(a: u64, b: u64, bit: usize)
    requires
        bit < 64,
    ensures
        #[trigger] test_bit(a | b, bit) == (test_bit(a, bit) || test_bit(b, bit)),
{
    assert(test_bit(a | b, bit) == (test_bit(a, bit) || test_bit(b, bit))) by (bit_vector)
        requires
            bit < 64,
    ;
}

pub broadcast proof fn lemma_word_subset_iff_test_bit(a: u64, b: u64)
    ensures
        #[trigger] word_subset(a, b) <==> bits_subset(a, b),
{
    assert(word_subset(a, b) <==> bits_subset(a, b)) by (bit_vector);
}

pub broadcast proof fn lemma_word_subset_eq_or(a: u64, b: u64)
    ensures
        #[trigger] word_subset(a, b) == (b | a == b),
{
    assert(word_subset(a, b) == (b | a == b)) by (bit_vector);
}

pub broadcast group group_test_bit {
    lemma_test_bit_zero,
    lemma_test_bit_single,
    lemma_test_bit_or,
    lemma_word_subset_iff_test_bit,
    lemma_word_subset_eq_or,
}

fn test_bits() {
    broadcast use group_test_bit;

    assert(test_bit(1u64 << 3usize, 3));
    assert(!test_bit(1u64 << 3usize, 4));
    assert(test_bit(0u64 | 1u64 << 5usize, 5));
    let a = 0b0101u64;
    let b = 0b0111u64;
    assert(a & !b == 0) by (bit_vector)
        requires
            a == 0b0101u64,
            b == 0b0111u64,
    ;
    assert(b & !a != 0) by (bit_vector)
        requires
            a == 0b0101u64,
            b == 0b0111u64,
    ;
    let a_in_b = word_subset(a, b);
    let b_in_a = word_subset(b, a);
    assert(a_in_b && !b_in_a);
    assert(word_subset(a, b));
    assert(bits_subset(a, b));
    assert((b | a) == b);
    assert(!word_subset(b, a));
    assert(!bits_subset(b, a));
    assert((a | b) != a);
}

} // verus!
