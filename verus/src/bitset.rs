use crate::bits::*;
use crate::iters::*;
use vstd::prelude::*;

verus! {

broadcast use {group_test_bit, lemma_zip_refs_index};

pub struct Bitset {
    words: Vec<u64>,
    domain: usize,
}

impl View for Bitset {
    type V = Set<nat>;

    closed spec fn view(&self) -> Set<nat> {
        Set::range(0 as nat, self.domain as nat).filter(
            |n|
                {
                    let (idx, bit) = Self::coords(n as usize);
                    test_bit(self.words@[idx as int], bit)
                },
        )
    }
}

impl Bitset {
    spec fn wf_padding(self) -> bool {
        forall|idx: int, bit: usize|
            0 <= idx < self.words.len() && bit < 64 && self.domain() <= 64 * idx + bit
                ==> !#[trigger] test_bit(self.words[idx], bit)
    }

    #[vstd::contrib::auto_spec]
    fn num_words(d: usize) -> usize {
        d / 64 + if d % 64 != 0 {
            1
        } else {
            0
        }
    }

    // Tried using type_invariant, but it interacts poorly with some abstractions that require mutable borrows
    // like slice::iter_mut
    //
    // #[verifier::type_invariant]
    pub closed spec fn wf(self) -> bool {
        self.words.len() == Self::num_words(self.domain()) && self.wf_padding()
    }

    pub fn empty(d: usize) -> (set: Self)
        ensures
            set.wf(),
            set@ == Set::empty(),
            set.domain() == d,
    {
        let words = vec![0u64; Self::num_words(d)];
        Bitset { domain: d, words }
    }

    // Unsure exactly why we can't just do #[auto_spec] on domain
    pub closed spec fn spec_domain(&self) -> usize {
        self.domain
    }

    #[verifier::when_used_as_spec(spec_domain)]
    pub fn domain(&self) -> (d: usize)
        ensures
            d == self.spec_domain(),
    {
        self.domain
    }

    #[vstd::contrib::auto_spec]
    pub fn coords(n: usize) -> (usize, usize) {
        (n / 64, n % 64)
    }

    pub fn contains(&self, n: usize) -> bool
        requires
            self.wf(),
            n < self.domain(),
    {
        let (idx, bit) = Self::coords(n);
        test_bit(self.words[idx], bit)
    }

    pub fn contains_fast(&self, n: usize) -> bool
        requires
            self.wf(),
            n < self.domain(),
    {
        let (idx, bit) = Self::coords(n);
        let word = unsafe { self.words.get_unchecked(idx) };
        test_bit(*word, bit)
    }

    pub fn insert(&mut self, n: usize)
        requires
            self.wf(),
            n < self.domain(),
        ensures
            final(self).wf(),
            final(self).domain() == old(self).domain(),
            final(self)@ == old(self)@.insert(n as nat),
    {
        let (idx, bit) = Self::coords(n);
        self.words[idx] = set_bit(self.words[idx], bit);
    }

    proof fn lemma_is_subset(self, t: Bitset)
        requires
            self.wf(),
            t.wf(),
            self.domain() == t.domain(),
        ensures
            self@.subset_of(t@) <==> forall|i: int|
                0 <= i < self.words.len() ==> word_subset(#[trigger] self.words[i], t.words[i]),
    {
        if self@.subset_of(t@) {
            assert forall|i: int, bit: usize|
                0 <= i < self.words.len() && bit < 64 && #[trigger] test_bit(
                    self.words[i],
                    bit,
                ) implies test_bit(t.words[i], bit) by {
                assert(self@.contains((64 * i + bit) as nat));
            }
        }
    }

    pub fn is_subset(&self, t: &Bitset) -> (result: bool)
        requires
            self.wf(),
            t.wf(),
            self.domain() == t.domain(),
        ensures
            result == self@.subset_of(t@),
    {
        proof {
            self.lemma_is_subset(*t);
        }

        self.words.iter().zip(&t.words).all(
            |(a, b)| -> (r: bool)
                ensures
                    r == word_subset(*a, *b),
                { word_subset(*a, *b) },
        )
    }

    pub fn union(&mut self, t: &Bitset) -> (changed: bool)
        requires
            self.wf(),
            t.wf(),
            self.domain() == t.domain(),
        ensures
            final(self).wf(),
            final(self).domain() == old(self).domain(),
            final(self)@ == old(self)@.union(t@),
            changed == !(final(self)@ =~= old(self)@),
    {
        // Have to bind these to ghost variables or else we get borrow conflicts
        let ghost old_words = old(self).words@;
        let ghost new_words = final(self).words@;

        proof {
            t.lemma_is_subset(*self);
        }

        let mut changed = false;
        #[verifier::loop_isolation(false)]
        for (s_word, t_word) in iter: self.words.iter_mut().zip(&t.words)
            invariant
                forall|i: int|
                    0 <= i < iter.index() ==> #[trigger] new_words[i] == old_words[i] | t.words[i],
                changed == !forall|i: int|
                    0 <= i < iter.index() ==> word_subset(#[trigger] t.words[i], old_words[i]),
        {
            let orig_word = *s_word;
            *s_word |= *t_word;
            changed |= *s_word != orig_word;
        }

        changed
    }
}

} // verus!
