use vstd::prelude::*;

verus! {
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
        Self::has_bit(self.words@[idx as int], bit)
    })
  }
}

impl BitSet {
  spec fn wf_padding(self) -> bool {
    forall |idx: int, bit: usize|
      0 <= idx < self.words.len() && bit < 64 && Self::coords_inverse(idx, bit) >= self.domain()
      ==> !#[trigger] Self::has_bit(self.words[idx], bit)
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

    // Verus can't reason about bit ops automatically, 
    // so we have to include bit_vector proofs where relevant.
    // Verus also can't reason about sequences in bit_vector mode,
    // so this assertion is lower-level than ideal.
    assert(forall|n: usize| !Self::has_bit(0, n)) by (bit_vector);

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

  #[vstd::contrib::auto_spec]
  pub fn has_bit(word: u64, bit: usize) -> bool
    requires bit < 64 
  {
    word & (1u64 << bit) != 0
  }

  pub fn contains(&self, n: usize) -> (b: bool)
    requires self.well_formed(), n < self.domain(),
    ensures b == self@.contains(n as nat)
  {
    let (idx, bit) = Self::coords(n);
    Self::has_bit(self.words[idx], bit)
  }

  pub fn insert(&mut self, n: usize)
    requires self.well_formed(), n < self.domain(),
    ensures final(self).well_formed(), final(self)@ =~= old(self)@.insert(n as nat)
  {
    let (idx, bit) = Self::coords(n);
    self.words[idx] |= 1 << bit;

    assert(forall |w: u64, i: usize| i < 64 ==>
      #[trigger] Self::has_bit(w | 1u64 << bit, i) == (i == bit || Self::has_bit(w, i))
    ) by (bit_vector)
      requires bit < 64;
  }

  proof fn lemma_contains(self, idx: int, bit: usize)
    requires self.well_formed(), 0 <= idx < self.words.len(), bit < 64
    ensures self@.contains(Self::coords_inverse(idx, bit)) <==> Self::has_bit(self.words[idx], bit)
  {}

  spec fn word_subset(a: u64, b: u64) -> bool {
    forall |bit: usize| bit < 64 && #[trigger] Self::has_bit(a, bit) ==> Self::has_bit(b, bit)
  }

  proof fn lemma_word_subset(a: u64, b: u64)
    by (bit_vector)
    ensures
      Self::word_subset(a, b) <==> a & !b == 0,
      Self::word_subset(a, b) <==> b | a == b,
  {}

  proof fn lemma_subset_of(self, other: BitSet)
    requires self.well_formed(), other.well_formed(), self.domain() == other.domain()
    ensures self@.subset_of(other@) <==>
      forall |i: int| 0 <= i < self.words.len() ==> Self::word_subset(#[trigger] self.words[i], other.words[i])
  {
    if self@.subset_of(other@) {
      assert forall |i: int, bit: usize|
        0 <= i < self.words.len() && bit < 64 && #[trigger] Self::has_bit(self.words[i], bit)
        implies Self::has_bit(other.words[i], bit)
        by {
          self.lemma_contains(i, bit);
          other.lemma_contains(i, bit);
        }
    }
  }

  fn union(&mut self, other: &BitSet) -> (changed: bool)
    requires self.well_formed(), other.well_formed(), self.domain() == other.domain()
    ensures
      final(self).well_formed(),
      final(self)@ =~= old(self)@.union(other@),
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
          Self::word_subset(#[trigger] other.words[i], old_words[i]),
    {
      let orig_word = *self_word;
      *self_word |= *other_word;
      changed |= *self_word != orig_word;
      proof { Self::lemma_word_subset(*other_word, orig_word); }
    }

    proof {
      assert(forall |a: u64, b: u64, bit: usize| bit < 64 ==>
        #[trigger] Self::has_bit(a | b, bit) == (Self::has_bit(a, bit) || Self::has_bit(b, bit)))
        by (bit_vector);
        
      other.lemma_subset_of(*old(self));
    }
    
    changed
  }

  pub fn subset_of(&self, other: &BitSet) -> (result: bool)
    requires self.well_formed(), other.well_formed(), self.domain() == other.domain()
    ensures result == self@.subset_of(other@)
  {
    proof { self.lemma_subset_of(*other); }

    #[verifier::loop_isolation(false)]
    for (self_word, other_word) in iter: self.words.iter().zip(&other.words)
      invariant
        forall |i: int| 0 <= i < iter.index() ==> Self::word_subset(#[trigger] self.words[i], other.words[i])
    {
      proof { Self::lemma_word_subset(*self_word, *other_word); }
      if (*self_word & !*other_word) != 0 {
        return false
      }
    }

    true
  }
}

fn bitset_test() {
  let mut s = BitSet::new(16);
  s.insert(10);
  assert(s@.contains(10));
}

}