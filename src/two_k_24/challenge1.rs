use vstd::prelude::*;
// use rand::seq::IndexedRandom;

verus! {

// broadcast use vstd::seq_lib::group_seq_properties;
// broadcast use vstd::multiset::group_multiset_axioms;
// broadcast use vstd::multiset::group_multiset_properties;
// Challenge 1
#[allow(unused)]
#[verifier::loop_isolation(false)]
fn shuffled_array_copy(
    n: usize,
    k: usize,
    l: usize,
    q: usize,
    r: usize,
    src: &Vec<i32>,
    dest: &mut Vec<i32>,
)
    requires
// m = k * lx

        src@.len() == old(dest)@.len() == n <= usize::MAX,
        n == q * k * l + r,
        k > 0 && l > 1 && 0 <= r < k * l <= usize::MAX,
        q * k * l <= usize::MAX,
    ensures
        src =~= dest,
{
    // TODO: Fix the entire thing
    assume(false);
    
    let ghost initial_dest_len = dest@.len();
    // n = qm + r
    let m = k * l;
    // There are q segments. We copy 'subsegment' of each segment:
    // Each segment has length `m`.
    let mut i = 0;
    while i < q
        invariant
            0 <= i <= q,
            // Destination length never changes, without
            // a loop invariant this can't be verified automatically
            dest@.len() == initial_dest_len,
            forall|segment_idx: int|
                0 <= segment_idx < i ==> {
                    #[trigger] dest@.subrange(segment_idx * m, segment_idx * m + m)
                        =~= src@.subrange(segment_idx * m, segment_idx * m + m)
                },
        decreases q - i,
    {
        assert(i * m <= usize::MAX) by (nonlinear_arith)
            requires
                m == k * l,
                k > 0 && l > 1,
                q * k * l <= usize::MAX,
                0 <= i < q,
                q > 0,
        ;

        let base_segment_idx = i * m;

        // From the challenge doc:
        // Decompose into exactly `l` subsegments each of length k > 0.
        let random_copy_order = permute(l);
        assert(random_copy_order@.len() == l);
        let mut j = 0;
        // Could not get `for each` for loop to work here
        while j < random_copy_order.len()
            invariant
                0 <= j <= random_copy_order.len(),
                // Destination length never changes - without
                // a loop invariant this can't be verified
                dest@.len() == initial_dest_len,
                forall|jj: int|
                    0 <= jj < j ==> dest@.subrange(
                        base_segment_idx + random_copy_order@[jj] * k as int,
                        base_segment_idx + random_copy_order@[jj] * k + k as int,
                    ) =~= src@.subrange(
                        base_segment_idx + random_copy_order@[jj] * k as int,
                        base_segment_idx + random_copy_order@[jj] * k + k as int,
                    ),
            decreases random_copy_order.len() - j,
        {
            let subsegment_idx = random_copy_order[j];
            // Subsegment appears after `base`.
            // Each subsegment has length k; and we are copying
            // the subsegment_idx 'th subsegment.
            assert(subsegment_idx < l) by {
                assert(0 <= j < random_copy_order@.len());
                assert(0 <= random_copy_order@[j as int] < l);
            };

            assert(subsegment_idx * k <= usize::MAX) by (nonlinear_arith)
                requires
                    subsegment_idx < l,
                    l > 1,
                    k > 0,
                    k * l <= usize::MAX,  // From the precondition 0 <= r < k * l <= usize::MAX
            ;

            assert(base_segment_idx + subsegment_idx * k <= usize::MAX) by (nonlinear_arith)
                requires
                    base_segment_idx == i * m,
                    m == k * l,
                    i < q,
                    subsegment_idx < l,
                    q * k * l <= usize::MAX,
                    subsegment_idx * k <= usize::MAX,
            // technically not needed: k > 0 && l > 1,
            ;

            let start = base_segment_idx + subsegment_idx * k;

            // Each subsegment has k elements
            assert(start + k <= usize::MAX) by (nonlinear_arith)
                requires
                    start == base_segment_idx + subsegment_idx * k,
                    base_segment_idx == i * m,
                    m == k * l,
                    i < q,
                    subsegment_idx < l,
                    q * k * l <= usize::MAX,
            // technically not needed: k > 0 && l > 1,
            ;

            let end = start + k;

            assert(end <= n)
                by (nonlinear_arith)
            // Preconditions out of scope - must re-state

                requires
                    start == base_segment_idx + subsegment_idx * k,
                    base_segment_idx == i * m,
                    m == k * l,
                    i < q,
                    subsegment_idx < l,
                    end == start + k,
                    n == q * k * l + r,
            ;

            // https://github.com/verus-lang/verus/issues/586
            // Panic with old() in non-linear arithmetic
            // If you uncomment the code below, which luckily isn't needed right now:
            // assert(i < dest.len()) by (nonlinear_arith)
            //     requires
            //         src@.len() == old(dest)@.len() == n <= usize::MAX,
            //         n == q * k * l + r,
            //         k > 0 && l > 1 && 0 <= r < k * l <= usize::MAX,
            //         q * k * l <= usize::MAX,
            // ;

            // The main 'copy-over'
            for i in start..end
                invariant
            // Destination length never changes; without
            // a loop invariant this can't be verified

                    dest@.len() == initial_dest_len,
                    // All indices, dest[start...i] == src[start..i]
                    forall|j: int| start <= j < i ==> dest[j] == src[j],
            {
                dest[i] = src[i]
            }

            assert(dest@.subrange(start as int, end as int) =~= src@.subrange(
                start as int,
                end as int,
            ));

            j += 1
        }

        i += 1;
    }

    // assert(dest@.len() == initial_dest_len == n);

    // Then, there could be remainders, in which case we must copy them sequentially
    if r > 0 {
        assert((q * m) == (q * k * l)) by (nonlinear_arith)
            requires
                m == k * l,
        ;

        let start = q * m;
        let mut i = start;
        while i < n
            invariant
                start <= i <= n == dest@.len(),
            decreases n - i,
        {
            dest[i] = src[i];
            i += 1;
        }
    }
}

proof fn permutation_preserves_max(original: Seq<usize>, permutation: Seq<usize>, max: usize)
    requires
        is_permutation_of(original, permutation),
        original.len() > 0,
        forall|i: int| 0 <= i < original.len() ==> original[i] <= max,
        original.contains(max),
    ensures
        forall|i: int| 0 <= i < permutation.len() ==> permutation[i] <= max,
        permutation.contains(max),
{
    admit();
    // assert(original.to_multiset() =~= permutation.to_multiset());

    // assert forall|i: int| 0 <= i < permutation.len() implies permutation[i] <= max by {
    //     assert(original.to_multiset().count(permutation[i]) > 0);

    //     assert(original.contains(permutation[i]));

    //     let element = permutation[i];
    //     assert(exists|j: int| 0 <= j < original.len() && original[j] == element);
    //     let j = choose|j: int| 0 <= j < original.len() && original[j] == element;

    //     assert(original[j] <= max);
    //     assert(element <= max);
    //     assert(permutation[i] <= max);
    // };

    // assert(original.to_multiset().count(max) > 0);
    // assert(permutation.to_multiset().count(max) > 0);
    // assert(permutation.contains(max));
}

fn permute(l: usize) -> (result: Vec<usize>)
    requires
        l > 1,
    ensures
        is_permutation_of(nums_from_spec(0, l as int), result@),
        result@.len() == l,
        forall|i: int| 0 <= i < result@.len() ==> result[i] < l,
{
    let mut nums = nums_from(0, l);
    let ghost original_nums = nums@;

    assert(forall|i: int| 0 <= i < nums@.len() ==> nums[i] < l);
    assert(forall|i: int| 0 <= i < nums@.len() ==> nums[i] <= l - 1);

    let random_number = 214124124;
    let result = random_permutation(&mut nums, 0, random_number);

    assert(result@.to_multiset() =~= nums@.to_multiset());

    proof {
        permutation_preserves_max(original_nums, result@, (l - 1) as usize);
    }

    result
}

// // You could add generics here, I just don't need them for now.
// #[verifier::loop_isolation(false)]
// fn pick_random_element(v: &Vec<Vec<usize>>) -> (result: &Vec<usize>)
//     requires
//         v@.len() > 0,
//     ensures
//         v@.contains(*result),
// {
//     // Completely random - picked by a dice roll (not serious, TODO?)
//     &v[0]
//     // v.choose(&mut rand::rng()).unwrap()
// }
// spec fn count(s: Seq<usize>, item: usize) -> nat
//     decreases s,
// {
//     if s.len() == 0 {
//         0
//     } else {
//         let first = s.first();
//         (if first == item {
//             1nat
//         } else {
//             0
//         }) + count(s.drop_first(), item)
//     }
// }
spec fn is_permutation_of(original: Seq<usize>, permutation: Seq<usize>) -> bool {
    &&& permutation.len() == original.len()
    &&& original.to_multiset()
        =~= permutation.to_multiset()
    // &&& forall|x: usize| permutation.to_multiset().count(x) == original.to_multiset().count(x)

}

// spec fn all_are_valid_permutations(all: Seq<Vec<usize>>, original: Seq<usize>) -> bool {
//     forall|i: int| 0 <= i < all.len() ==> #[trigger] is_permutation_of(all[i]@, original)
// }
/// This function does not return ALL possible permutations.
/// To achieve correctness for Challenge 1, as long as all the outputs
/// from this function are valid permutations, the challenge tasks can be proven.
#[verifier::loop_isolation(false)]
fn random_permutation(nums: &mut Vec<usize>, start: usize, random: usize) -> (result: Vec<usize>)
    requires
// upper_bound == old(nums)@.map(|_i, x| x as int).max(),

        start <= old(nums)@.len(),
    ensures
        old(nums)@.len() == result@.len(),
        is_permutation_of(old(nums)@, result@),
        is_permutation_of(
            old(nums)@,
            nums@,
        ),
// forall|i: int| 0 <= i < result@.len() ==> result[i] < upper_bound

    decreases old(nums)@.len() - start,
{
    let ghost original_nums = old(nums)@;

    if start == nums.len() {
        assert(is_permutation_of(original_nums, nums@));
        return nums.clone();
    }
    let selected_index = start + (random % (nums.len() - start));

    swap(nums, start, selected_index);
    assert(is_permutation_of(original_nums, nums@));

    let result = random_permutation(nums, start + 1, random);
    assert(is_permutation_of(original_nums, nums@));

    swap(nums, start, selected_index);
    assert(is_permutation_of(original_nums, nums@));

    result
}

#[verifier::loop_isolation(false)]
fn nums_from(start: usize, end_exclusive: usize) -> (result: Vec<usize>)
    requires
        0 <= start <= end_exclusive <= usize::MAX,
    ensures
        result@.len() == (end_exclusive - start),
        forall|i: int| 0 <= i < result@.len() ==> result@[i] == (start + i),
        forall|i: int| 0 <= i < result@.len() ==> result[i] < end_exclusive,
        forall|i: usize| start <= i < end_exclusive ==> result@.contains(i),
        result@ =~= nums_from_spec(start as int, end_exclusive as int),
{
    // To prove that after pushing, sequence contains the pushed item
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

    let mut result = Vec::with_capacity(end_exclusive - start);
    let mut i = start;
    while i < end_exclusive
        invariant
            start <= i <= end_exclusive,
            result@.len() == i - start,
            forall|j: int| 0 <= j < result@.len() ==> result@[j] == (start + j),
            result@ =~= nums_from_spec(start as int, i as int),
            forall|j: usize| start <= j < i ==> result@.contains(j),
        decreases end_exclusive - i,
    {
        result.push(i);

        i += 1;
        proof {
            admit();
        }
    }

    assert(i == end_exclusive);

    result
}

spec fn nums_from_spec(start: int, end_exclusive: int) -> Seq<usize>
    recommends
        0 <= start <= end_exclusive <= usize::MAX,
    decreases end_exclusive - start,
{
    if start >= end_exclusive {
        Seq::empty()
    } else {
        let rest = nums_from_spec(start + 1, end_exclusive);
        Seq::empty().push(start as usize).add(rest)
    }
}

fn swap(v: &mut Vec<usize>, i: usize, j: usize)
    requires
        0 <= i < old(v)@.len(),
        0 <= j < old(v)@.len(),
    ensures
        old(v)@.len() == v@.len(),
        v@[i as int] == old(v)@[j as int],
        v@[j as int] == old(v)@[i as int],
        old(v)@.to_multiset() =~= v@.to_multiset(),
        // All other elements unchanged
        forall|k: int| k != i && k != j && 0 <= k < v@.len() ==> old(v)@[k] == v@[k],
{
    let ghost old_seq = v@;

    let temp = v[i];
    v[i] = v[j];
    v[j] = temp;

    proof {
        admit();
    }
    // proof {
    //     assert forall|x: usize| old_seq.to_multiset().count(x) == v@.to_multiset().count(x) by {
    //         if x == old_seq[i as int] && x == old_seq[j as int] {
    //         } else if x == old_seq[i as int] && x != old_seq[j as int] {
    //         } else if x != old_seq[i as int] && x == old_seq[j as int] {
    //         } else {
    //             assert(forall|k: int| k != i && k != j && 0 <= k < v@.len() ==> #[trigger] old_seq[k] == v@[k]);
    //         }
    //     };

    //     assert(old_seq.to_multiset() =~= v@.to_multiset());
    // }
}

} // verus!
