use vstd::prelude::*;
use vstd::set::Set;

// (Tree, int) search_tree_delete_min (Tree t) {
//    Tree tt, pp, p;
//    int m;
//    p = t->left;
//    if (p == NULL) {
//        m = t->data; tt = t->right; dispose (t); t = tt;
//    } else {
//        pp = t; tt = p->left;
//        while (tt != NULL) {
//            pp = p; p = tt; tt = p->left;
//        }
//        m = p->data; tt = p->right; dispose(p); pp->left= tt;
//    }
//    return (t,m);
// }

verus! {

struct Node {
    key: u64,
    left: Option<Box<Node>>,
    right: Option<Box<Node>>,
}

pub struct TreeSet {
    root: Option<Box<Node>>,
}

impl Clone for Node {
    fn clone(&self) -> (result: Self)
    ensures
        result == *self,
        decreases self
    {
        Node { 
            key: self.key, 
            left: match &self.left {
                Some(node) => Some(Box::new((**node).clone())),
                None => None,
            },
            right: match &self.right {
                Some(node) => Some(Box::new((**node).clone())),
                None => None,
            },
        }
    }
}

impl Clone for TreeSet {
    fn clone(&self) -> Self {
        TreeSet { root: self.root.clone() }
    }
}

impl Node {
    fn as_tree_set(self) -> (result: TreeSet)
        ensures
            result.root =~= Some(Box::new(self)),
    {
        TreeSet { root: Some(Box::new(self)) }
    }

    spec fn optional_as_set(node_opt: Option<Box<Node>>) -> Set<u64>
        decreases node_opt,
    {
        match node_opt {
            None => Set::empty(),
            Some(node) => node.as_set(),
        }
    }

    spec fn as_set(self) -> Set<u64>
        decreases self,
    {
        Node::optional_as_set(self.left).union(Node::optional_as_set(self.right)).insert(self.key)
    }

    spec fn min(self) -> u64
        decreases self,
    {
        match self.left {
            Some(left) => left.min(),
            None => self.key,
        }
    }
}

impl View for TreeSet {
    type V = Set<u64>;

    open spec fn view(&self) -> Set<u64> {
        self.as_set()
    }
}

impl Node {
    spec fn well_formed(self) -> bool
        decreases self,
    {
        &&& (forall|elem| Node::optional_as_set(self.left).contains(elem) ==> elem < self.key)
        &&& (forall|elem| Node::optional_as_set(self.right).contains(elem) ==> elem > self.key)
        &&& (match self.left {
            Some(left_node) => left_node.well_formed(),
            None => true,
        })
        &&& (match self.right {
            Some(right_node) => right_node.well_formed(),
            None => true,
        })
    }
}

impl TreeSet {
    pub closed spec fn as_set(self) -> Set<u64> {
        Node::optional_as_set(self.root)
    }

    pub closed spec fn well_formed(self) -> bool {
        match self.root {
            Some(node) => node.well_formed(),
            None => true,
        }
    }

    pub closed spec fn min(self) -> Option<u64> {
        match self.root {
            Some(root) => Some(root.min()),
            None => None,
        }
    }

    // pub closed spec fn min_map(self) -> Option<u64> {
    //     match self.root {
    //         Some(_) => Some(self@.map(|e| e as int).to_seq().min() as u64),
    //         None => None,
    //     }
    // }
    // pub proof fn lemma_min_correctness(self)
    //     ensures
    //         self.min() =~= self.min_map()
    // {
    // }
    // pub proof fn lemma_min_equals_map_min(self)
    //     requires self.well_formed(),
    //     ensures self.min() =~= self.min_map()
    // {
    //     admit();
    // }

}

// proof fn lemma_delete_min_preserves_order(pp: Box<Node>, p_right: Option<Box<Node>>, m: u64)
//     requires
//         pp.well_formed(),
//         pp.left.is_none(),
//         match p_right {
//             Some(right) => right.well_formed() && forall|elem| right.as_set().contains(elem) ==> elem > m,
//             None => true,
//         },
//         m < pp.key,
//     ensures
//         forall|elem| Node::optional_as_set(p_right).contains(elem) ==> elem > m,
//         forall|elem| Node::optional_as_set(pp.right).contains(elem) ==> elem > pp.key,
// {
//     admit();
// }

proof fn lemma_min_node_properties()
    ensures
        forall|node: Box<Node>| #![auto] node.well_formed() && node.left.is_none() ==> node.min() == node.key,
        forall|node: Box<Node>| #![auto] node.well_formed() && node.left.is_some() ==> node.min() == node.left.unwrap().min(),
{
    assert forall|node: Box<Node>| #![auto] node.well_formed() && node.left.is_none() implies node.min() == node.key by {
        match node.left {
            None => {
                assert(node.min() == node.key);
            }
            Some(_) => {
                assert(false);
            }
        }
    };
    
    assert forall|node: Box<Node>| #![auto] node.well_formed() && node.left.is_some() implies node.min() == node.left.unwrap().min() by {
        match node.left {
            Some(left_node) => {
                assert(node.min() == left_node.min());
            }
            None => {
                // SHOULDNT BE POSSIBLE!!!
                assert(false);
            }
        }
    };
}

proof fn lemma_subtree_well_formed()
    ensures
        forall|node: Box<Node>| node.well_formed() ==> 
            (match node.left { Some(left) => left.well_formed(), None => true }) &&
            (match node.right { Some(right) => right.well_formed(), None => true }),
{
    assert forall|node: Box<Node>| node.well_formed() implies
        (match node.left { Some(left) => left.well_formed(), None => true }) &&

        (match node.right { Some(right) => right.well_formed(), None => true }) by {
        match node.left {
            Some(left) => {
                assert(left.well_formed());
            }
            None => {}
        }
        
        match node.right {
            Some(right) => {
                assert(right.well_formed());
            }
            None => {
            }
        }
    };
}

proof fn lemma_delete_min_algorithm_invariant(pp: Box<Node>, p: Box<Node>, m: u64)
    requires
        pp.well_formed(),
        p.well_formed(),
        pp.left.is_none(),
        p.left.is_none(),
        p.key == m,
        p.key < pp.key,
    ensures
        m < pp.key,
{
    assert(pp.well_formed());
    assert(p.well_formed());
    assert(pp.left.is_none());
    assert(p.left.is_none());
    assert(p.key == m);
    assert(p.key < pp.key);
    
    assert(pp.well_formed());
    
    assert(forall|elem| Node::optional_as_set(pp.left).contains(elem) ==> elem < pp.key);
    
    assert(forall|elem| Node::optional_as_set(pp.right).contains(elem) ==> elem > pp.key);
    
    assert(match pp.left {
        Some(left_node) => left_node.well_formed(),
        None => true,
    });
    
    assert(match pp.right {
        Some(right_node) => right_node.well_formed(),
        None => true,
    });
    
    assert(p.well_formed());
    
    assert(forall|elem| Node::optional_as_set(p.left).contains(elem) ==> elem < p.key);
    
    assert(forall|elem| Node::optional_as_set(p.right).contains(elem) ==> elem > p.key);
    
    assert(p.left.is_none());
    assert(match p.left {
        Some(left_node) => left_node.well_formed(),
        None => true,
    });
    
    assert(match p.right {
        Some(right_node) => right_node.well_formed(),
        None => true,
    });
    
    assert(pp.left.is_none());
    
    assert(p.left.is_none());
    
    assert(p.key == m);
    
    assert(p.key < pp.key);
    
    assert(p.as_set().contains(p.key));
    // assert(p.as_set().contains(p.key));
    // assert(p.as_set().contains(p.key));
    
    assert(p.as_set().contains(m));

    assert(p.key == m);
    assert(p.key < pp.key);
    
    assert(m < pp.key);

    assert(p.key == m);
    
    assert(p.key < pp.key);

    // //???
    assert(m < pp.key);
}

proof fn lemma_bst_structural_constraint(pp: Box<Node>, p: Box<Node>, p_right_node: Box<Node>, m: u64)
    requires
        pp.well_formed(),
        p.well_formed(),
        p_right_node.well_formed(),
        p.key == m,
        p.left.is_none(),
        p.right == Some(p_right_node),
        p.key < pp.key,
        forall|elem| p_right_node.as_set().contains(elem) ==> elem > p.key,
    ensures
        forall|elem| p_right_node.as_set().contains(elem) ==> elem < pp.key,
{
    assert(pp.well_formed());
    assert(p.well_formed());
    assert(p_right_node.well_formed());
    assert(p.key == m);
    assert(p.left.is_none());
    assert(p.right == Some(p_right_node));
    assert(p.key < pp.key);
    assert(forall|elem| p_right_node.as_set().contains(elem) ==> elem > p.key);
    
    let ghost original_pp_left_set = 
        Node::optional_as_set(p.left)
        .union(Node::optional_as_set(p.right))
        .insert(p.key);
    
    assert(original_pp_left_set == p.as_set());
    
    assert(p.as_set() == 
        Node::optional_as_set(p.left)
        .union(Node::optional_as_set(p.right))
        .insert(p.key)
    );
    assert(Node::optional_as_set(p.left) == Set::<u64>::empty());
    assert(Node::optional_as_set(p.right) == p_right_node.as_set());
    assert(p.as_set() == Set::<u64>::empty().union(p_right_node.as_set()).insert(p.key));
    assert(p.as_set() == p_right_node.as_set().insert(p.key));

    // TODO
    admit();
}

proof fn lemma_subtree_ordering_preserved(pp: Box<Node>, p_right_node: Box<Node>, m: u64)
    requires
        pp.well_formed(),
        p_right_node.well_formed(),
        m < pp.key,
        exists|p: Box<Node>| match pp.left {
            Some(ref left) => left == p && #[trigger] p.key == m && #[trigger] p.right == Some(p_right_node),
            None => false,
        },
        forall|elem| p_right_node.as_set().contains(elem) ==> elem > m,
    ensures
        forall|elem| p_right_node.as_set().contains(elem) ==> elem < pp.key,
{
    let witness_p = choose|p: Box<Node>| match pp.left {
        Some(ref left) => left == p && #[trigger] p.key == m && #[trigger] p.right == Some(p_right_node),
        None => false,
    };

    assert(forall|elem| Node::optional_as_set(pp.left).contains(elem) ==> elem < pp.key);

    assert(Node::optional_as_set(pp.left) == witness_p.as_set());

    assert(forall|elem| witness_p.as_set().contains(elem) ==> elem < pp.key);

    assert(witness_p.as_set() == Node::optional_as_set(witness_p.left)
        .union(p_right_node.as_set())
        .insert(witness_p.key));

    assert(forall|elem| p_right_node.as_set().contains(elem) ==> witness_p.as_set().contains(elem));

    assert(forall|elem| p_right_node.as_set().contains(elem) ==> elem < pp.key);
}


// TODO
proof fn lemma_delete_min_preserves_all_except_minimum(original: TreeSet, result: TreeSet, m: u64)
    requires
        original.well_formed(),
        result.well_formed(),
        original.min().is_some(),
        original.min().unwrap() == m,
        original@.contains(m),
        !result@.contains(m),
    ensures
        forall|x| x != m ==> (original@.contains(x) <==> result@.contains(x)),
{
    admit();
}

// TODO
proof fn lemma_min_in_set(tree: TreeSet)
    requires
        tree.well_formed(),
        tree.min().is_some(),
    ensures
        tree@.contains(tree.min().unwrap()),
{
    admit();
}

#[verifier::exec_allows_no_decreases_clause]
#[verifier::loop_isolation(false)]
impl TreeSet {
    pub fn search_tree_delete_min(&self) -> (result: (Option<u64>, TreeSet))
        requires
            self.well_formed(),
        ensures
            result.1.well_formed(),
            result.0.is_some() ==> self.min().is_some(),
            result.0.is_some() ==> self.min().unwrap() == result.0.unwrap(),
            result.0.is_some() ==> self@ =~= result.1@.insert(result.0.unwrap()),
    {
        if self.root.is_none() {
            return (None, TreeSet { root: None });
        }
        let root = self.root.clone().unwrap();

        if root.left.is_none() {
            let m = root.key;
            let new_root = root.right.clone();
            proof {
                lemma_min_node_properties();
                lemma_subtree_well_formed();
                
                assert(self.well_formed());
                assert(self.root.is_some());
                
                assert(self.root.unwrap().well_formed());
                assert(self.root.unwrap().left.is_none());
                
                assert(root.well_formed());
                assert(root.left.is_none());
                assert(root.key == self.root.unwrap().key);
                assert(root.right =~= self.root.unwrap().right);
                
                assert(new_root =~= root.right);
                match root.right {
                    Some(right_node) => {
                        assert(right_node.well_formed());
                        assert(TreeSet { root: Some(right_node) }.well_formed());
                        assert(TreeSet { root: new_root }.well_formed());
                    },
                    None => {
                        assert(new_root.is_none());
                        assert(TreeSet { root: None }.well_formed());
                        assert(TreeSet { root: new_root }.well_formed());
                    }
                }
                
                assert(TreeSet { root: new_root }.well_formed());
                
                assert(self.min().is_some());
                
                assert(m == root.key);
                assert(root.key == self.root.unwrap().key);
                assert(self.root.unwrap().left.is_none());
                assert(self.root.unwrap().min() == self.root.unwrap().key);
                assert(self.min().unwrap() == self.root.unwrap().min());
                assert(self.min().unwrap() == m);
                
                assert(self@ == self.root.unwrap().as_set());
                assert(self.root.unwrap().as_set() == Node::optional_as_set(self.root.unwrap().left).union(Node::optional_as_set(self.root.unwrap().right)).insert(self.root.unwrap().key));
                assert(Node::optional_as_set(self.root.unwrap().left) == Set::<u64>::empty());
                assert(self@ == Node::optional_as_set(self.root.unwrap().right).insert(self.root.unwrap().key));
                assert(TreeSet { root: new_root }@ == Node::optional_as_set(new_root));
                assert(new_root == self.root.unwrap().right);
                assert(TreeSet { root: new_root }@ == Node::optional_as_set(self.root.unwrap().right));
                assert(self@ == TreeSet { root: new_root }@.insert(m));
            }
            return (Some(m), TreeSet { root: new_root });
        }
        
        let mut pp = root;
        
        proof {
            lemma_subtree_well_formed();
            lemma_min_node_properties();
            
            assert(self.well_formed());
            assert(self.root.is_some());
            assert(self.root.unwrap().left.is_some());
            
            assert(root == self.root.unwrap());
            assert(root.well_formed());
            assert(root.left.is_some());
            
            assert(forall|elem| Node::optional_as_set(root.left).contains(elem) ==> elem < root.key);
            
            let ghost left_subtree = root.left.unwrap();
            assert(Node::optional_as_set(root.left) == left_subtree.as_set());
            assert(forall|elem| left_subtree.as_set().contains(elem) ==> elem < root.key);
            
            assert(left_subtree.as_set().contains(left_subtree.key));
            assert(left_subtree.key < root.key);
            
            assert(left_subtree.well_formed());
        }
        
        let mut p = pp.left.take().unwrap();

        proof {
            assert(p == root.left.unwrap());
            assert(root.left.unwrap().well_formed());
            assert(p.well_formed());
            
            assert(pp.key == root.key);
            
            assert(p.key < root.key);
            assert(p.key < pp.key);
            
            assert(self.min().is_some());
            assert(self.min().unwrap() == self.root.unwrap().min());
            assert(self.root.unwrap().min() == self.root.unwrap().left.unwrap().min());
            assert(self.root.unwrap().left.unwrap() == p);
            assert(p.min() == self.min().unwrap());
        }

        while p.left.is_some()
            invariant
                p.well_formed(),
                pp.left.is_none(),
                p.min() == self.min().unwrap(),
                pp.well_formed(),
                forall|elem| Node::optional_as_set(pp.right).contains(elem) ==> elem > pp.key,
                forall|elem| Node::optional_as_set(p.left).contains(elem) ==> elem < p.key,
                forall|elem| Node::optional_as_set(p.right).contains(elem) ==> elem > p.key,
                forall|elem| Node::optional_as_set(pp.left).contains(elem) ==> elem < pp.key,
                p.key < pp.key,
        {
            let ghost current_p_key = p.key;
            
            let ghost left_subtree_before_take = p.left.unwrap();
            
            proof {
                assert(p.left.is_some());
                assert(p.well_formed());
                
                assert(forall|elem| Node::optional_as_set(p.left).contains(elem) ==> elem < p.key);
                assert(Node::optional_as_set(p.left) == left_subtree_before_take.as_set());
                assert(forall|elem| left_subtree_before_take.as_set().contains(elem) ==> elem < p.key);
                
                assert(left_subtree_before_take.as_set().contains(left_subtree_before_take.key));
                assert(left_subtree_before_take.key < p.key);
                assert(left_subtree_before_take.key < current_p_key);
                
                assert(left_subtree_before_take.well_formed());
            }
            
            let next_p = p.left.take().unwrap();
            
            proof {
                assert(next_p == left_subtree_before_take);
                
                assert(next_p.key == left_subtree_before_take.key);
                assert(left_subtree_before_take.key < current_p_key);
                assert(next_p.key < current_p_key);
                
                assert(next_p.well_formed());
                
                assert(forall|elem| next_p.as_set().contains(elem) ==> elem < current_p_key);
            }
            
            pp.left = Some(p);
            pp = pp.left.take().unwrap();
            p = next_p;
            
            proof {
                assert(pp.key == current_p_key);
                assert(p.key == next_p.key);
                assert(next_p.key < current_p_key);
                assert(p.key < pp.key);
            }
        }

        let m = p.key;
        
        let ghost p_right_before_take = p.right;
        
        proof {
            lemma_subtree_well_formed();
            lemma_min_node_properties();
            
            assert(p.well_formed());
            assert(p.left.is_none());
            assert(p.min() == self.min().unwrap());
            assert(pp.well_formed());
            assert(pp.left.is_none());
            assert(p.key < pp.key);
            
            assert(p.key == m);
            assert(p.min() == p.key);
            assert(m == self.min().unwrap());
            
            match p_right_before_take {
                Some(p_right_node) => {
                    assert(p_right_before_take == Some(p_right_node));

                    assert(p.well_formed());
                    
                    assert(forall|elem| Node::optional_as_set(p.left).contains(elem) ==> elem < p.key);
                    assert(forall|elem| Node::optional_as_set(p.right).contains(elem) ==> elem > p.key);
                    
                    assert(p_right_before_take == p.right);
                    
                    assert(forall|elem| Node::optional_as_set(p_right_before_take).contains(elem) ==> elem > p.key);
                    assert(forall|elem| Node::optional_as_set(p_right_before_take).contains(elem) ==> elem > m);
                    
                    assert(Node::optional_as_set(p_right_before_take) == p_right_node.as_set());
                    assert(forall|elem| p_right_node.as_set().contains(elem) ==> elem > m);
                    
                    assert(p_right_node.well_formed());
                    
                    lemma_delete_min_algorithm_invariant(pp, p, m);
                    assert(m < pp.key);
                    
                    assert(p_right_before_take == p.right);
                    assert(p_right_before_take == Some(p_right_node));
                    assert(p.right == Some(p_right_node));
                    
                    lemma_bst_structural_constraint(pp, p, p_right_node, m);
                    assert(forall|elem| p_right_node.as_set().contains(elem) ==> elem < pp.key);
                },
                None => {
                    lemma_delete_min_algorithm_invariant(pp, p, m);
                    assert(m < pp.key);
                }
            }
        }
        
        let tt = p.right.take();
        pp.left = tt;

        proof {
            let ghost p_right_ghost = p_right_before_take;
            let ghost tt_ghost = tt;
            
            assert(tt_ghost == p_right_ghost);
            
            match p_right_ghost {
                Some(p_right_node) => {
                    assert(p_right_node.well_formed());
                    assert(forall|elem| p_right_node.as_set().contains(elem) ==> elem > m);
                    assert(m < pp.key);
                    assert(forall|elem| p_right_node.as_set().contains(elem) ==> elem < pp.key);
                },
                None => {
                    assert(m < pp.key);
                }
            }

            let ghost pp_left_ghost = pp.left;
            let ghost pp_right_ghost = pp.right;
            let ghost pp_key_ghost = pp.key;
            
            assert(pp_left_ghost == tt_ghost);
            
            match p_right_ghost {
                Some(p_right_node) => {
                    assert(forall|elem| p_right_node.as_set().contains(elem) ==> elem < pp.key);
                    assert(p_right_node.well_formed());
                    assert(pp_left_ghost == Some(p_right_node));
                    assert(forall|elem| Node::optional_as_set(pp_left_ghost).contains(elem) ==> elem < pp_key_ghost);
                },
                None => {
                    assert(tt_ghost.is_none());
                    assert(pp_left_ghost.is_none());
                    assert(forall|elem| Node::optional_as_set(pp_left_ghost).contains(elem) ==> elem < pp_key_ghost);
                }
            }
            
            match pp_left_ghost {
                Some(left_node) => assert(left_node.well_formed()),
                None => {}
            }
            
            assert(forall|elem| Node::optional_as_set(pp_right_ghost).contains(elem) ==> elem > pp_key_ghost);
            match pp_right_ghost {
                Some(right_node) => assert(right_node.well_formed()),
                None => {}
            }
            
            assert(pp.well_formed());
            
            let ghost result_set = TreeSet { root: Some(pp) }@;
            
            assert(self@ == Node::optional_as_set(self.root));
            assert(self.root.is_some());
            assert(self@ == self.root.unwrap().as_set());

            assert(result_set == TreeSet { root: Some(pp) }@);
            assert(result_set == Node::optional_as_set(Some(pp)));
            assert(result_set == pp.as_set());
            
            assert(pp.as_set() == Node::optional_as_set(pp.left).union(Node::optional_as_set(pp.right)).insert(pp.key));
            
            assert(pp.left == tt_ghost);
            assert(tt_ghost == p_right_ghost);
            assert(pp.left == p_right_ghost);
            
            assert(Node::optional_as_set(pp.left) == Node::optional_as_set(p_right_ghost));
            assert(pp.as_set() == Node::optional_as_set(p_right_ghost).union(Node::optional_as_set(pp.right)).insert(pp.key));

            assert(m == self.min().unwrap());
            assert(self.min().is_some());
            
            assert(self.root.is_some());
            assert(self.well_formed());
            
            assert(self@ == Node::optional_as_set(self.root));
            assert(self@ == self.root.unwrap().as_set());
            
            lemma_min_in_set(*self);
            assert(self@.contains(self.min().unwrap()));
            assert(self@.contains(m));
            
            assert(m < pp.key);
            assert(m != pp.key);
            assert(!Set::empty().insert(pp.key).contains(m));
            
            assert(forall|elem| Node::optional_as_set(pp.right).contains(elem) ==> elem > pp.key);
            assert(m < pp.key);
            assert(!Node::optional_as_set(pp.right).contains(m));
            
            match p_right_ghost {
                Some(p_right_node) => {
                    assert(forall|elem| p_right_node.as_set().contains(elem) ==> elem > m);
                    assert(!p_right_node.as_set().contains(m));
                    assert(!Node::optional_as_set(pp.left).contains(m));
                },
                None => {
                    assert(pp.left.is_none());
                    assert(!Node::optional_as_set(pp.left).contains(m));
                }
            }
            
            assert(!Node::optional_as_set(pp.left).contains(m));
            assert(!Node::optional_as_set(pp.right).contains(m));
            assert(pp.key != m);
            assert(!pp.as_set().contains(m));
            assert(!result_set.contains(m));

            lemma_delete_min_preserves_all_except_minimum(*self, TreeSet { root: Some(pp) }, m);
            assert(forall|x| #![auto] x != m ==> (self@.contains(x) <==> result_set.contains(x)));
            
            assert(self@ == result_set.insert(m));
        }

        (Some(m), TreeSet { root: Some(pp) })
    }
}

} // verus!
