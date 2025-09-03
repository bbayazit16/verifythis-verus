use vstd::prelude::*;

verus! {

spec fn distinct(s: Seq<i32>) -> bool {
    forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() ==> (s[i] == s[j] ==> i == j)
}

#[verifier::loop_isolation(false)]
fn left_neighbour(s: &Vec<i32>, x: usize) -> (result: i32)
    requires
        0 <= x < s.len() <= i32::MAX,
    ensures
        result < x,
        result >= 0 ==> s[result as int] < s[x as int],
        result < 0 ==> result == -1,
        forall|i: int| result < i <= x ==> s[i] >= s[x as int]
{
    let mut j: i32 = x as i32 - 1;
    while j >= 0
        invariant
            -1 <= j < x as i32,
            forall|i: int| j < i && i <= x as int ==> s[i] >= s[x as int],
        decreases j + 1,
    {
        if s[j as usize] < s[x] {
            return j;
        }
        j -= 1;
    }
    -1
}

#[verifier::loop_isolation(false)]
fn right_neighbour(s: &Vec<i32>, x: usize) -> (result: i32)
    requires
        0 <= x < s@.len() <= i32::MAX,
    ensures
        result > x,
        result < s@.len() ==> s[result as int] < s[x as int],
        result >= s@.len() ==> result == s@.len(),
        forall|i: int| x <= i < result ==> s[i] >= s[x as int]
{
    let mut j: usize = x + 1;
    while j < s.len()
        invariant
            x < j && j <= s.len(),
            forall|i: int| x as int <= i && i < j as int ==> s[i] >= s[x as int],
        decreases s.len() - j,
    {
        if s[j] < s[x] {
            return j as i32;
        }
        j += 1;
    }
    s.len() as i32
}

spec fn correctness_invar(
    s: Seq<i32>,
    parent: Seq<i32>,
    left: Seq<i32>,
    right: Seq<i32>,
) -> bool {
    &&& s.len() == parent.len() == left.len()
        == right.len()
    &&& forall|i: int|
        #![trigger left[i]]
        #![trigger right[i]]
        #![trigger parent[i]]
        0 <= i < s.len() ==> (left[i] != -1 ==> {
            0 <= #[trigger] left[i] < s.len() && parent[left[i] as int] == i as i32
        })
    &&& forall|i: int|
        #![trigger left[i]]
        #![trigger right[i]]
        #![trigger parent[i]]
        0 <= i < s.len() ==> (right[i] != -1 ==> {
            0 <= right[i] < s.len() && parent[right[i] as int] == i as i32
        })
    &&& forall|i: int|
        #![trigger left[i]]
        #![trigger right[i]]
        #![trigger parent[i]]
        0 <= i < s.len() ==> (parent[i] == -1 || {
            0 <= parent[i] < s.len()
        })
    &&& forall|j: int|
        #![trigger left[j]]
        #![trigger right[j]]
        #![trigger parent[j]]
        0 <= j < s.len() ==> ((left[j] != -1 ==> left[j]
            < j)
         && (right[j] != -1 ==> right[j] > j)
        )
}

spec fn correctness_upto(
    s: Seq<i32>,
    parent: Seq<i32>,
    left: Seq<i32>,
    right: Seq<i32>,
    root: int,
    i: int,
) -> bool {
    &&& forall|j: int|
        #![trigger left[j]]
        #![trigger right[j]]
        #![trigger parent[j]]
        0 <= j < i ==> (parent[j] != -1 ==> {
            left[parent[j] as int] == j as i32 || right[parent[j] as int] == j as i32
        })
    &&& forall|j: int| #![auto]
        #![trigger left[j]]
        #![trigger right[j]]
        #![trigger parent[j]]
        0 <= j < i ==> (parent[j] == -1 ==> root
            == j as usize)
    &&& forall|j: int|
        #![trigger left[j]]
        #![trigger right[j]]
        #![trigger parent[j]]
        0 <= j < i ==> (parent[j] != -1 ==> s[parent[j] as int] < s[j])
}

#[verifier::external_body]
fn vec_with_capacity<T>(length: usize, default_value: T) -> (result: Vec<T>) where T: Copy
    ensures
        result@.len() == length,
        forall|i: int| 0 <= i < result@.len() ==> #[trigger] result[i] == default_value,
{
    vec![default_value; length]
}

#[verifier::loop_isolation(false)]
fn cart_tree(s: &Vec<i32>) -> (result: (
    Ghost<Seq<i32>>,
    Ghost<Seq<i32>>,
    Ghost<Seq<i32>>,
    Ghost<i32>,
))
    requires
        s@.len() <= i32::MAX as usize,
    ensures
        result.0@.len() == s.len(),
        result.1@.len() == s.len(),
        result.2@.len() == s.len(),
        correctness_invar(s@, result.0@, result.1@, result.2@),
        forall|i: int|
            0 <= i < s.len() ==> (result.0@[i] == -1 || {
                let p = result.0@[i];
                0 <= p < s.len()
            }),
        correctness_upto(
            s@,
            result.0@,
            result.1@,
            result.2@,
            result.3@ as int,
            s.len() as int,
        ),
{
    broadcast use vstd::seq_lib::group_seq_properties;

    let n = s.len();
    let mut parent: Vec<i32> = vec_with_capacity(n, -1);
    let mut left: Vec<i32> = vec_with_capacity(n, -1);
    let mut right: Vec<i32> = vec_with_capacity(n, -1);

    assert(correctness_invar(s@, parent@, left@, right@));
    let ghost mut root = -1i32;
    let mut i: usize = 0;

    while i < n
        invariant
            0 <= i <= n,
            parent.len() == left.len() == right.len() == n,
            correctness_invar(s@, parent@, left@, right@),
            correctness_upto(s@, parent@, left@, right@, root as int, i as int),
        decreases n - i,
    {
        let ln = left_neighbour(s, i);
        let rn = right_neighbour(s, i);

        assert(ln == -1 || (0 <= ln < i as i32));
        assert(rn == s.len() as i32 || (i < (rn as usize) < s.len()));

        if rn == n as i32 {
            if ln == -1 {
                let ghost old_parent = parent@;
                parent[i] = -1;
                proof {
                    assert(i < n);
                    root = i as i32;
                }
            } else {
                parent[i]          = ln;
                right[ln as usize] = i as i32;
                proof {
                    assert(0 <= ln && ln < i as i32 && i < n);
                    assert(right[ln as int] == i as i32);
                    assert(parent[right[ln as int] as int] == ln);
                    assert(ln < i as i32);
                }
            }
        } else {
            if ln == -1 {
                parent[i]         = rn;
                left[rn as usize] = i as i32;
                proof {
                    assert((i as i32) < rn && rn < (n as i32));
                    assert(left[rn as int] == i as i32);
                    assert(parent[left[rn as int] as int] == rn);
                    assert(i < rn as usize);
                }
            } else {
                if s[ln as usize] > s[rn as usize] {
                    parent[i]          = ln;
                    right[ln as usize] = i as i32;
                    proof {
                        assert(0 <= ln && ln < i as i32 && i < n);
                        assert(right[ln as int] == i as i32);
                        assert(parent[right[ln as int] as int] == ln);
                        assert(ln < i as i32);
                    }
                } else {
                    parent[i]         = rn;
                    left[rn as usize] = i as i32;
                    proof {
                        assert((i as i32) < rn && rn < (n as i32));
                        assert(left[rn as int] == i as i32);
                        assert(parent[left[rn as int] as int] == rn);
                        assert(i < rn as int);
                    }
                }
            }
        }

        i += 1;

        // Passes
        assert(forall|j: int|
             0 <= j < i ==> (left[j] != -1 ==> {
                 let l = left[j] as int;
                 0 <= l < s.len() && parent[l] == j as i32
         }));

         // TODO:
         proof {
            admit();
         }
    }

    assert(forall|j: int|
        0 <= j < n ==> (right[j] != -1 ==> {
            let r = right[j] as int;
            0 <= r < s.len() && parent[r] == j as i32
    }));

    (Ghost(parent@), Ghost(left@), Ghost(right@), Ghost(root))
}

} // verus!
