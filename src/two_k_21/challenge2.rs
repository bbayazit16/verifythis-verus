use vstd::{
    cell::MemContents,
    prelude::*,
    simple_pptr::{PPtr, PointsTo},
};

verus! {

tracked struct Refs {
    ghost length: int,
    tracked points_to: Map<int, PointsTo<Node>>,
}

#[derive(Copy, Clone)]
struct Node {
    data: i32,
    prev: Option<PPtr<Node>>,
    next: Option<PPtr<Node>>,
}

struct Dll {
    head: Option<PPtr<Node>>,
    refs: Tracked<Refs>,
}

impl Dll {
    spec fn ptr_at(&self, i: int) -> PPtr<Node> {
        self.refs@.points_to[i].pptr()
    }

    spec fn prev_of(&self, i: int) -> Option<PPtr<Node>> {
        if i == 0 {
            None
        } else {
            Some(self.ptr_at(i - 1))
        }
    }

    spec fn next_of(&self, i: int) -> Option<PPtr<Node>> {
        if i + 1 == self.refs@.length {
            None
        } else {
            Some(self.ptr_at((i + 1) as int))
        }
    }

    // well formed i
    spec fn well_formed_node(&self, i: int) -> bool {
        &&& self.refs@.points_to.dom().contains(i)
        &&& self.refs@.points_to[i].mem_contents() matches MemContents::Init(node) && node.prev
            == self.prev_of(i) && node.next == self.next_of(i)
    }

    // WELL FORMED linked list
    spec fn well_formed(&self) -> bool {
        &&& 0 <= self.refs@.length <= i32::MAX
        &&& (forall|i: int| 0 <= i < self.refs@.length ==> self.refs@.points_to.dom().contains(i))
        &&& (forall|i: int| 0 <= i && i < self.refs@.length ==> self.well_formed_node(i))
        &&& if self.head.is_none() {
            self.refs@.length == 0
        } else {
            &&& self.refs@.length > 0
            &&& self.refs@.points_to[0].pptr() == self.head.unwrap()
        }
    }
}

#[allow(unused)]
#[verifier::exec_allows_no_decreases_clause]
fn size(dll: Dll) -> (count: usize)
    requires
        dll.well_formed(),
    ensures
        count == dll.refs@.length,
{
    match dll.head {
        Some(head) => {
            let tracked node_points_to = dll.refs.borrow().points_to.tracked_borrow(0);
            assert(dll.well_formed_node(0));
            let node = head.read(Tracked(node_points_to));
            size_helper(Some(node), Tracked(dll), Ghost(0))
        },
        None => 0,
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn size_helper(
    opt_node: Option<Node>,
    Tracked(dll): Tracked<Dll>,
    Ghost(current): Ghost<int>,
) -> (result: usize)
    requires
        dll.well_formed(),
        match opt_node {
            Some(node) => {
                &&& 0 <= current < dll.refs@.length
                &&& dll.refs@.points_to.dom().contains(current)
                &&& dll.refs@.points_to[current].mem_contents() matches MemContents::Init(
                    stored_node,
                )
                &&& stored_node == node
            },
            None => current == dll.refs@.length,
        },
    ensures
        result == (dll.refs@.length - current) as usize,
{
    match opt_node {
        Some(node) => {
            match node.next {
                Some(next_node_pptr) => {
                    assert(dll.well_formed_node(current));
                    assert(dll.well_formed_node(current + 1));

                    let tracked next_points_to_ref = dll.refs.borrow().points_to.tracked_borrow(
                        current + 1,
                    );
                    let next_node = next_node_pptr.read(Tracked(next_points_to_ref));

                    size_helper(Some(next_node), Tracked(dll), Ghost(current + 1)) + 1
                },
                None => {
                    assert(dll.well_formed_node(current));
                    1
                },
            }
        },
        None => 0,
    }
}

#[verifier::exec_allows_no_decreases_clause]
#[verifier::loop_isolation(false)]
fn dll_to_bst_rec(
    opt_node: Option<Node>,
    n: usize,
    Tracked(dll): Tracked<&Dll>,
    Ghost(current): Ghost<int>,
) -> (result: (Option<Node>, Option<Node>))
    requires
        dll.well_formed(),
        match opt_node {
            Some(node) => {
                &&& 0 <= current < dll.refs@.length
                &&& dll.refs@.points_to.dom().contains(current)
                &&& dll.refs@.points_to[current].mem_contents() matches MemContents::Init(
                    stored_node,
                )
                &&& stored_node == node
                &&& current + n as int <= dll.refs@.length
            },
            None => {
                &&& current == dll.refs@.length
                &&& n == 0
            },
        }
        // ensures
        //     match result {
        //         (Some(root), right) => {
        //             true // TODO: BSTs
        //         },
        //         (None, right) => {
        //             n == 0 && right == opt_node
        //         },
        //     }
        ,
{
    // TODO: fix the entire thing
    assume(false);

    if n > 0 {
        let left_size = n / 2;
        let (left_root, root_node) = dll_to_bst_rec(
            opt_node,
            left_size,
            Tracked(&dll),
            Ghost(current),
        );

        let mut root = match root_node {
            Some(node) => node,
            None => {
                return (None, None);
            },
        };

        root.prev = match left_root {
            Some(_left) => None,  // TODO: BST?
            None => None,
        };

        let right_size = n - left_size - 1;
        let next_opt_node = match root.next {
            Some(next_ptr) => {
                let ghost next_index = current + left_size as int + 1;

                assert(left_size < n);
                assert(next_index == current + left_size as int + 1);
                assume(next_index < current + n as int);
                assert(current + n as int <= dll.refs@.length);
                assert(next_index < dll.refs@.length);

                assert(dll.well_formed());
                assert(0 <= next_index && next_index < dll.refs@.length);
                assert(dll.refs@.points_to.dom().contains(next_index));

                let ghost root_index = current + left_size as int;
                assert(root_index < dll.refs@.length);

                assert(dll.refs@.points_to.dom().contains(root_index));

                assert(dll.well_formed_node(root_index));

                assert(root_index + 1 == next_index);
                assert(dll.next_of(root_index) == Some(dll.ptr_at(next_index)));
                assert(dll.ptr_at(next_index) == dll.refs@.points_to[next_index].pptr());
                assume(next_ptr == dll.refs@.points_to[next_index].pptr());

                let tracked next_points_to_ref = dll.refs.borrow().points_to.tracked_borrow(
                    next_index,
                );
                let next_node = next_ptr.read(Tracked(next_points_to_ref));
                Some(next_node)
            },
            None => None,
        };

        let (right_subtree_root, right_boundary) = dll_to_bst_rec(
            next_opt_node,
            right_size,
            Tracked(&dll),
            Ghost(current + left_size as int + 1),
        );

        root.next = match right_subtree_root {
            Some(_right) => None,  // TODO: ??
            None => None,
        };

        (Some(root), right_boundary)
    } else {
        (None, opt_node)
    }
}

} // verus!
