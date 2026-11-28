use vstd::prelude::*;
use crate::bits::*;
use crate::iters::*;

verus! {
broadcast use {group_has_bit, lemma_zip_refs_index};

pub struct BitSet {
  words: Vec<u64>,
  domain: usize
}

impl View for BitSet {
  type V = Set<nat>;
  closed spec fn view(&self) -> Set<nat> {
    Set::range(0 as nat, self.domain as nat)
      .filter(|n| {
        let (idx, bit) = Self::coords(n as usize);
        has_bit(self.words@[idx as int], bit)
    })
  }
}

impl BitSet {
  spec fn wf_padding(self) -> bool {
    forall |idx: int, bit: usize|
      0 <= idx < self.words.len() && bit < 64 && Self::coords_inverse(idx, bit) >= self.domain()
      ==> !#[trigger] has_bit(self.words[idx], bit)
  }
  
  // Tried using type_invariant, but it interacts poorly with some abstractions that require mutable borrows
  // like slice::iter_mut
  //
  // #[verifier::type_invariant]
  pub closed spec fn well_formed(self) -> bool {
    self.words.len() == (self.domain() + 63) / 64 && self.wf_padding()
  }

  pub fn new(domain: usize) -> (set: Self)
    ensures set.well_formed(), set@ == Set::empty(), set.domain() == domain
  {
    let len = domain.div_ceil(64);
    let words = vec![0u64; len];

    BitSet { domain, words }
  }

  // Unsure exactly why we can't just do #[auto_spec] on domain
  pub closed spec fn spec_domain(&self) -> usize {
    self.domain
  }

  #[verifier::when_used_as_spec(spec_domain)]
  pub fn domain(&self) -> (d: usize)
    ensures d == self.spec_domain()
  {
    self.domain
  }

  #[vstd::contrib::auto_spec]
  pub fn coords(n: usize) -> (usize, usize) {
    (n / 64, n % 64)
  }

  spec fn coords_inverse(idx: int, bit: usize) -> nat {
    (64 * idx + bit) as nat
  }

  pub fn contains(&self, n: usize) -> (b: bool)
    requires self.well_formed(), n < self.domain(),
    ensures b == self@.contains(n as nat)
  {
    let (idx, bit) = Self::coords(n);
    has_bit(self.words[idx], bit)
  }

  pub fn insert(&mut self, n: usize)
    requires self.well_formed(), n < self.domain(),
    ensures
      final(self).well_formed(),
      final(self).domain() == old(self).domain(),
      final(self)@ == old(self)@.insert(n as nat)
  {
    let (idx, bit) = Self::coords(n);
    self.words[idx] |= 1 << bit;
  }

  proof fn lemma_contains(self, idx: int, bit: usize)
    requires self.well_formed(), 0 <= idx < self.words.len(), bit < 64
    ensures self@.contains(Self::coords_inverse(idx, bit)) <==> has_bit(self.words[idx], bit)
  {}

  proof fn lemma_subset_of(self, other: BitSet)
    requires self.well_formed(), other.well_formed(), self.domain() == other.domain()
    ensures self@.subset_of(other@) <==>
      forall |i: int| 0 <= i < self.words.len() ==> word_subset(#[trigger] self.words[i], other.words[i])
  {
    if self@.subset_of(other@) {
      assert forall |i: int, bit: usize|
        0 <= i < self.words.len() && bit < 64 && #[trigger] has_bit(self.words[i], bit)
        implies has_bit(other.words[i], bit)
        by {
          self.lemma_contains(i, bit);
          other.lemma_contains(i, bit);
        }
    }
  }

  pub fn union(&mut self, other: &BitSet) -> (changed: bool)
    requires self.well_formed(), other.well_formed(), self.domain() == other.domain()
    ensures
      final(self).well_formed(),
      final(self).domain() == old(self).domain(),
      final(self)@ == old(self)@.union(other@),
      changed == !(final(self)@ =~= old(self)@)
  {
    // Have to bind these to ghost variables or else we get borrow conflicts (??)
    let ghost old_words = self.words@;
    let ghost new_words = final(self).words@;

    let mut changed = false;
    #[verifier::loop_isolation(false)]
    for (self_word, other_word) in iter: self.words.iter_mut().zip(&other.words)
      invariant
        forall |i: int| 0 <= i < iter.index() ==>
          #[trigger] new_words[i] == old_words[i] | other.words[i],
        changed == !forall |i: int| 0 <= i < iter.index() ==>
          word_subset(#[trigger] other.words[i], old_words[i]),
    {
      let orig_word = *self_word;
      *self_word |= *other_word;
      changed |= *self_word != orig_word;
    }

    proof { other.lemma_subset_of(*old(self)); }

    changed
  }

  pub fn subset_of(&self, other: &BitSet) -> (result: bool)
    requires self.well_formed(), other.well_formed(), self.domain() == other.domain()
    ensures result == self@.subset_of(other@)
  {
    proof { self.lemma_subset_of(*other); }

    self.words.iter().zip(&other.words).all(|(a, b)| -> (r: bool)
      ensures r == word_subset(*a, *b)
    {
      (*a & !*b) == 0
    })
  }
}

fn bitset_test() {
  let mut s = BitSet::new(16);
  s.insert(10);
  assert(s@.contains(10));

  let mut t = BitSet::new(16);
  t.insert(10);
  t.insert(3);
  let s_in_t = s.subset_of(&t);
  let t_in_s = t.subset_of(&s);
  assert(s_in_t);
  assert(!t_in_s) by { assert(t@.contains(3)); }

  let unchanged = t.union(&s);
  assert(!unchanged);
  let changed = s.union(&t);
  assert(changed && s@.contains(3));
}

}