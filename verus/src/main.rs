#![allow(unused)]

use vstd::prelude::*;

use crate::bitset::Bitset;

mod bits;
mod bitset;
mod iters;

verus! {

fn main() {
    let mut s = Bitset::empty(16);
    s.insert(10);
    assert(s@.contains(10));

    let mut t = Bitset::empty(16);
    t.insert(10);
    t.insert(3);
    let s_in_t = s.is_subset(&t);
    let t_in_s = t.is_subset(&s);
    assert(s_in_t);
    assert(!t_in_s) by {
        assert(t@.contains(3));
    }

    let unchanged = t.union(&s);
    assert(!unchanged);
    let changed = s.union(&t);
    assert(changed && s@.contains(3));
}

} // verus!
