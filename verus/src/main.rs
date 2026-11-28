#![allow(unused)]

use vstd::prelude::*;

mod bits;
mod bitset;
mod iters;

verus! {

pub assume_specification[ usize::div_ceil ](lhs: usize, rhs: usize) -> (r: usize)
  requires rhs > 0,
  ensures r == (lhs as int + rhs as int - 1) / (rhs as int);


fn test_div_ceil() {
  let a = 0usize.div_ceil(64);
  let b = 64usize.div_ceil(64);
  let c = 65usize.div_ceil(64);
  let d = usize::MAX.div_ceil(1);
  assert(a == 0 && b == 1 && c == 2 && d == usize::MAX);
}

fn main() {
    assert(1 == 0 + 1);
}

} // verus!
