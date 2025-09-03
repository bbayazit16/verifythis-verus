use vstd::prelude::*;
use vstd::simple_pptr::*;

verus! {

// At 4 hours;
struct TreeNode {
    left: Option<PPtr<TreeNode>>,
    right: Option<PPtr<TreeNode>>,
    parent: Option<PPtr<TreeNode>>,
    mark: bool,
}

pub struct Tree {
    root: Option<PPtr<TreeNode>>,
    ghost_state: Tracked<TreeGhostState>,
}

pub tracked struct TreeGhostState {
    ghost node_count: int,
    tracked points_to_map: Map<int, PointsTo<TreeNode>>,
    ghost node_to_id: Map<PPtr<TreeNode>, int>,
}

impl Tree {
    closed spec fn node_count(&self) -> int {
        self.ghost_state@.node_count
    }

    spec fn ptr_at(&self, id: int) -> PPtr<TreeNode> {
        self.ghost_state@.points_to_map[id].pptr()
    }

    spec fn ptr_value_at(&self, id: int) -> TreeNode {
        self.ghost_state@.points_to_map[id].value()
    }

    spec fn well_formed_node(&self, id: int) -> bool {
        &&& self.ghost_state@.points_to_map.dom().contains(id)
        &&& self.ghost_state@.points_to_map[id].mem_contents() matches MemContents::Init(node) && {
            let ptr = self.ptr_at(id);
            &&& (node.left.is_some() ==> self.ghost_state@.node_to_id.dom().contains(
                node.left.unwrap(),
            ) && (
            self.ghost_state@.points_to_map[self.ghost_state@.node_to_id[node.left.unwrap()]].mem_contents() matches MemContents::Init(
                left_child,
            ) && left_child.parent == Some(ptr)))
            &&& (node.right.is_some() ==> self.ghost_state@.node_to_id.dom().contains(
                node.right.unwrap(),
            ) && (
            self.ghost_state@.points_to_map[self.ghost_state@.node_to_id[node.right.unwrap()]].mem_contents() matches MemContents::Init(
                right_child,
            ) && right_child.parent == Some(
                ptr,
            )))
            &&& (node.parent.is_some() ==> self.ghost_state@.node_to_id.dom().contains(
                node.parent.unwrap(),
            ) && (
            self.ghost_state@.points_to_map[self.ghost_state@.node_to_id[node.parent.unwrap()]].mem_contents() matches MemContents::Init(
                parent_node,
            ) && (parent_node.left == Some(ptr) || parent_node.right == Some(
                ptr,
            ))))
            // Each node has 0 or 2 children
            &&& (node.left.is_some() <==> node.right.is_some())
        }
    }

    /// Tree is well-formed
    spec fn well_formed(&self) -> bool {
        &&& self.ghost_state@.node_count
            >= 0
        // All nodes from 0 to node_count-1 exist in points_to_map
        &&& (forall|i: int|
            0 <= i < self.ghost_state@.node_count
                ==> self.ghost_state@.points_to_map.dom().contains(
                i,
            ))
        // All nodes are well-formed
        &&& (forall|i: int|
            0 <= i < self.ghost_state@.node_count ==> self.well_formed_node(
                i,
            ))
        // Root has no parent (if it exists)
        &&& (self.root.is_some() ==> self.ghost_state@.node_to_id.dom().contains(self.root.unwrap())
            && (
        self.ghost_state@.points_to_map[self.ghost_state@.node_to_id[self.root.unwrap()]].mem_contents() matches MemContents::Init(
            root_node,
        )
            && root_node.parent.is_none()))
        // If tree is empty, root is None
        &&& (self.ghost_state@.node_count == 0
            <==> self.root.is_none())
        // node_to_id is 'bijective'
        &&& (forall|i: int| #![auto]
            0 <= i < self.ghost_state@.node_count ==> self.ghost_state@.node_to_id[self.ptr_at(i)]
                == i)
    }
}

} // verus!
// pub fn new() -> (tree: Self)
//     ensures
//         tree.well_formed(),
//         tree.ghost_state@.node_count == 0,
// {
//     Tree {
//         root: None,
//         ghost_state: Tracked(TreeGhostState {
//             node_count: 0,
//             points_to_map: Map::tracked_empty(),
//             node_to_id: Map::empty(),
//         }),
//     }
// }
// pub fn create_root(&mut self, mark: bool)
//     requires
//         old(self).well_formed(),
//         old(self).ghost_state@.node_count == 0,
//     ensures
//         self.well_formed(),
//         self.ghost_state@.node_count == 1,
// {
//     let (ptr, Tracked(points_to)) = PPtr::<TreeNode>::new(
//         TreeNode {
//             left: None,
//             right: None,
//             parent: None,
//             mark: mark,
//         }
//     );
//     self.root = Some(ptr);
//     proof {
//         self.ghost_state.borrow_mut().node_count = 1;
//         self.ghost_state.borrow_mut().points_to_map.tracked_insert(0, points_to);
//         self.ghost_state.borrow_mut().node_to_id = self.ghost_state@.node_to_id.insert(ptr, 0);
//     }
// }
// pub fn add_children(&mut self, parent_id: int, left_mark: bool, right_mark: bool)
//     requires
//         old(self).well_formed(),
//         0 <= parent_id < old(self).ghost_state@.node_count,
//         old(self).ghost_state@.points_to_map[parent_id].mem_contents() matches MemContents::Init(parent)
//             && parent.left.is_none() && parent.right.is_none(),
//     ensures
//         self.well_formed(),
//         self.ghost_state@.node_count == old(self).ghost_state@.node_count + 2,
// {
//     let parent_ptr = self.ptr_at(parent_id);
//     let (left_ptr, Tracked(left_points_to)) = PPtr::<TreeNode>::new(
//         TreeNode {
//             left: None,
//             right: None,
//             parent: Some(parent_ptr),
//             mark: left_mark,
//         }
//     );
//     let (right_ptr, Tracked(right_points_to)) = PPtr::<TreeNode>::new(
//         TreeNode {
//             left: None,
//             right: None,
//             parent: Some(parent_ptr),
//             mark: right_mark,
//         }
//     );
//     let tracked mut parent_points_to =
//         self.ghost_state.borrow_mut().points_to_map.tracked_remove(parent_id);
//     let mut parent_node = parent_ptr.take(Tracked(&mut parent_points_to));
//     parent_node.left = Some(left_ptr);
//     parent_node.right = Some(right_ptr);
//     parent_ptr.put(Tracked(&mut parent_points_to), parent_node);
//     proof {
//         self.ghost_state.borrow_mut().points_to_map.tracked_insert(parent_id, parent_points_to);
//         let left_id = self.ghost_state@.node_count;
//         let right_id = self.ghost_state@.node_count + 1;
//         self.ghost_state.borrow_mut().points_to_map.tracked_insert(left_id, left_points_to);
//         self.ghost_state.borrow_mut().points_to_map.tracked_insert(right_id, right_points_to);
//         self.ghost_state.borrow_mut().node_to_id = self.ghost_state@.node_to_id
//             .insert(left_ptr, left_id)
//             .insert(right_ptr, right_id);
//         self.ghost_state.borrow_mut().node_count = self.ghost_state@.node_count + 2;
//     }
// }
// fn get_mark(&self, node_id: int) -> (mark: bool)
//     requires
//         self.well_formed(),
//         0 <= node_id < self.node_count(),
//     ensures
//         mark == self.ptr_value_at(node_id).mark,
// {
//     let ptr = self.ptr_at(node_id);
//     let tracked points_to_ref = self.ghost_state.borrow().points_to_map.tracked_borrow(node_id);
//     let node_ref = ptr.borrow(Tracked(points_to_ref));
//     node_ref.mark
// }
// fn set_mark(&mut self, node_id: int, new_mark: bool)
//     requires
//         old(self).well_formed(),
//         0 <= node_id < old(self).ghost_state@.node_count,
//     ensures
//         self.well_formed(),
//         self.ghost_state@.node_count == old(self).ghost_state@.node_count,
//         self.ghost_state@.points_to_map[node_id].value().mark == new_mark,
// {
//     let ptr = self.ptr_at(node_id);
//     let tracked mut points_to = self.ghost_state.borrow_mut().points_to_map.tracked_remove(node_id);
//     let mut node = ptr.take(Tracked(&mut points_to));
//     node.mark = new_mark;
//     ptr.put(Tracked(&mut points_to), node);
//     proof {
//         self.ghost_state.borrow_mut().points_to_map.tracked_insert(node_id, points_to);
//     }
// }
