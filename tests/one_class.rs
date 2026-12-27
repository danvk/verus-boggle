// Runs the verified breaker on one 4x4 class, to time it. This part isn't verified.
// words, class, split order, cutoff, switchover, number of paths to make an index for (or none)
#[path = "../src/arena.rs"]
mod arena;
#[path = "../src/breaker.rs"]
mod breaker;
#[path = "../src/build.rs"]
mod build;
#[path = "../src/dedup.rs"]
mod dedup;
#[path = "../src/fastbuild.rs"]
mod fastbuild;
#[path = "../src/trees.rs"]
mod trees;
use std::time::Instant;
use vstd::prelude::Ghost;

const SCORES: [u32; 9] = [0, 0, 0, 1, 1, 2, 3, 5, 11];

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let text = std::fs::read_to_string(&a[1]).unwrap();
    let ok = |w: &&str| w.len() >= 3 && w.bytes().all(|c| c.is_ascii_lowercase()) && !w.replace("qu", "").contains('q');
    let words: std::collections::BTreeSet<&str> = text.split_whitespace().filter(ok).collect();
    let dict: Vec<(Vec<usize>, u32)> = words.into_iter().map(|w| (w.replace("qu", "q").bytes().map(|c| (c - b'a') as usize).collect(), SCORES[w.len().min(8)])).collect();
    let trie = build::make_trie(&dict);
    let near: Vec<Vec<usize>> = (0..16i32).map(|a| (0..16i32).filter(|&b| a != b && (a / 4 - b / 4).abs() <= 1 && (a % 4 - b % 4).abs() <= 1).map(|b| b as usize).collect()).collect();
    let cls: Vec<Vec<usize>> = a[2].split_whitespace().map(|c| c.bytes().map(|x| (x - b'a') as usize).collect()).collect();
    let order: Vec<usize> = a[3].split(',').map(|x| x.parse().unwrap()).collect();
    let start = Instant::now();
    let mut found = fastbuild::break_class_fast(&trie, dict.len(), &near, &cls, &order, a[4].parse().unwrap(), a[5].parse().unwrap(), true, a.get(6).map_or(usize::MAX, |x| x.parse().unwrap()), Ghost::assume_new(), Ghost::assume_new()).unwrap();
    let t = start.elapsed().as_secs_f64();
    found.sort_by(|a, b| b.bound.cmp(&a.bound).then(a.board.cmp(&b.board)));
    println!("{t:.2}s, {} boards on the tree, best {:?}", found.len(), found.first().map(|f| f.bound));
}
