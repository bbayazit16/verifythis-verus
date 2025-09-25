use vstd::prelude::*;

verus! {

//datastructures
// TO-DO: why do we specify these? For Tree-like problems?
// [i32]
//enddatastructures

//preconditions
// Encodes: A non-empty integer array a.
pub fn precondition1(a: &[i32]) -> bool {
    0 < a.len() <= usize::MAX
}
//endpreconditions

//postconditions
// TO-DO: Wonder how we'll make the signatures compatible.
// Encodes: index re-turned by the method max() points to an element maximal in the array.
pub fn postcondition1(a: &[i32], max_idx: usize) {
    forall|i: int| 0 <= i < a.len() ==> a[max_idx as int] >= a[i]
}
//endpostconditions

//specs
spec pub fn preconditions(a: &[i32]) -> bool {
    precondtion1(a)
}

spec pub fn postconditions(a: &[i32], max_idx: usize) {
    postcondition1(a, max_idx)
}
//endspecs

#[allow(unused)]
//signature
pub fn max(a: &[i32]) -> (max_idx: usize)
//endsignature
    requires
        preconditions(a),
    ensures
        postconditions(a, max_idx),
{
    let mut x = 0usize;
    let mut y = a.len() - 1;

    while x != y
        invariant
            forall|i: int|
                0 <= i < a.len() && a[i] > a[x as int] && a[i] > a[y as int] ==> x < i < y,
            0 <= x <= y < a.len(),
        decreases y - x,
    {
        if a[x] <= a[y] {
            x += 1;
        } else {
            y -= 1;
        }
    }  // x == y

    x
}

} // verus!
