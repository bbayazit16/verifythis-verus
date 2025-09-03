use std::{sync::{Arc, atomic::{AtomicI32, Ordering}}, thread::JoinHandle};

use vstd::prelude::*;

verus! {

// THIS IS NOT THE CORRECT WAY TO VERIFY - I DID THIS BEFORE READING PARALLELISM DOCS
// SEE https://verus-lang.github.io/verus/state_machines/

spec fn gcd(a: int, b: int) -> int
    decreases vstd::math::abs(b),
{
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

// Challenge 2
#[allow(unused)]
fn parallel_gcd(a: i32, b: i32) -> i32 {
    let a = Arc::new(AtomicI32::new(a));
    let b = Arc::new(AtomicI32::new(b));

    let handle_1: JoinHandle<()> = {
        let a_t1 = Arc::clone(&a);
        let b_t1 = Arc::clone(&b);
        // Note: Do NOT use a while loop, introduces a deadlock
        std::thread::spawn(move || {
            loop {
                let a = a_t1.load(Ordering::SeqCst);
                let b = b_t1.load(Ordering::SeqCst);

                if a == b {
                    break;
                }
                if a > b {
                    a_t1.fetch_sub(b, Ordering::SeqCst);
                }
            }
        })
    };

    let handle_2: JoinHandle<()> = {
        let a_t2 = Arc::clone(&a);
        let b_t2 = Arc::clone(&b);
        std::thread::spawn(move || {
            loop {
                let a = a_t2.load(Ordering::SeqCst);
                let b = b_t2.load(Ordering::SeqCst);

                if a == b {
                    break;
                }
                if b > a {
                    b_t2.fetch_sub(a, Ordering::SeqCst);
                }
            }
        })
    };

    handle_1.join().unwrap();
    handle_2.join().unwrap();

    let result = a.load(Ordering::SeqCst);
    result
}

} // verus!
