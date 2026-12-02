use vstd::prelude::*;

verus! {

pub broadcast proof fn lemma_zip_refs_index<A, B>(a: Seq<A>, b: Seq<B>, i: int)
    requires
        0 <= i < a.len(),
        0 <= i < b.len(),
    ensures
        #![trigger a.as_ref().zip_truncate(b.as_ref()), a[i]]
        #![trigger a.as_ref().zip_truncate(b.as_ref()), b[i]]
        a.as_ref().zip_truncate(b.as_ref())[i] == (&a[i], &b[i]),
{
}

fn test_zip_all() {
    broadcast use lemma_zip_refs_index;

    let a = [1u64, 2, 3];
    let b = [1u64, 2, 4];
    let r1 = a.iter().zip(&a).all(
        |(x, y)| -> (r: bool)
            ensures
                r == (*x == *y),
            { *x == *y },
    );
    assert(r1);
    let r2 = a.iter().zip(&b).all(
        |(x, y)| -> (r: bool)
            ensures
                r == (*x == *y),
            { *x == *y },
    );
    assert(!r2) by {
        let _ = a[2];
    }
}

} // verus!
