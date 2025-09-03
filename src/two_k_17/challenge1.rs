use vstd::prelude::*;

verus! {

spec fn is_sorted(a: Seq<i32>) -> bool {
    forall|k: int, l: int| 0 <= k <= l < a.len() ==> #[trigger] a[k] <= #[trigger] a[l]
}

spec fn is_sorted_range(a: Seq<i32>, start: int, end: int) -> bool {
    forall|k: int, l: int| start <= k <= l < end ==> #[trigger] a[k] <= #[trigger] a[l]
}

#[verifier::loop_isolation(false)]
fn pair_insertion_sort(a: &mut Vec<i32>)
    requires
        0 <= old(a)@.len() < i32::MAX,
    ensures
        is_sorted(a@),
        a@.len() == old(a)@.len(),
        a@.to_multiset() =~= old(a)@.to_multiset(),
{
    broadcast use vstd::seq_lib::group_seq_properties;

    let n = a.len();

    let mut i = 0i32;
    while i < n as i32 - 1
        invariant
            0 <= i <= n == a.len(),
            is_sorted_range(a@, 0, i as int)
        decreases a.len() - i
    {
        let i_p_1 = i as usize + 1;
        let mut x = a[i as usize];
        let mut y = a[i_p_1];

        if x < y {
            let temp = x;
            x = y;
            y = temp;
        }

        let mut j = i as i32 - 1;
        while j >= 0
            invariant
                -1 <= j < i <= n == a.len(),
                forall|k: int, l: int| 0 <= k <= l < j ==> a@[k] <= a@[l],
                forall|k: int, l: int| 0 <= k <= j ==> j + 2 < l < i + 2 ==> a@[k] <= a@[l],
                forall|k: int, l: int| j + 2 < k <= l < i + 2 ==> a@[k] <= a@[l],
                forall|l: int| j + 2 < l < i + 2 ==> x < a@[l]
            decreases j + 1
        {
            if a[j as usize] <= x {
                break;
            }

            let j_plus_2 = (j + 2) as usize;
            a[j_plus_2] = a[j as usize];
            j -= 1;

            assert(a@.update((j + 2) as int, x).update(j as int + 1, x) == 
                   a@.update(j as int + 1, x).update((j + 2) as int, x));

            assert(a@.update((j + 1) as int, y).update((j + 2) as int, a@[j as int + 1]).update(j as int + 1, x) == 
                   a@.update(j as int + 1, y).update((j + 1) as int, x).update((j + 2) as int, a@[j as int + 1]));
        }

        let j_plus_2 = (j + 2) as usize;
        a[j_plus_2] = x;

        while j >= 0
            invariant
                -1 <= j < i <= n == a.len(),
                forall|k: int, l: int| 0 <= k <= l <= j ==> a@[k] <= a@[l],
                forall|k: int, l: int| 0 <= k <= j ==> j + 1 < l < i + 2 ==> a@[k] <= a@[l],
                forall|k: int, l: int| j + 1 < k <= l < i + 2 ==> a@[k] <= a@[l],
                // forall|l: int| j + 1 < l < i + 2 ==> y <= a[l]
            decreases j + 1
        {
            if a[j as usize] <= y {
                break;
            }

            let j_plus_1 = (j + 1) as usize;
            a[j_plus_1] = a[j as usize];
            j -= 1;
        }

        let j_plus_1 = (j + 1) as usize;
        a[j_plus_1] = y;

        i += 2;
    }

    if i == n as i32 - 1 {
        assert(i == n as i32 - 1);
        assert(i < a.len());
        let y = a[i as usize];
        let mut j = i as i32 - 1;

        while j >= 0
            invariant
                -1 <= j < i <= n == a.len(),
                forall|k: int, l: int| 0 <= k <= l <= j ==> a@[k] <= a@[l],
                forall|k: int, l: int| 0 <= k <= j ==> j + 1 < l < n ==> a@[k] <= a@[l],
                forall|k: int, l: int| j + 1 < k <= l < n ==> a@[k] <= a@[l],
                forall|l: int| j + 1 < l < n ==> y < a@[l]
            decreases j + 1
        {
            if a[j as usize] <= y {
                break;
            }

            let j_plus_1 = (j + 1) as usize;
            a[j_plus_1] = a[j as usize];
            j -= 1;
        }
        
        a[(j + 1) as usize] = y;
    }
}

}
