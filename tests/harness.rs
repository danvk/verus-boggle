// Runs the verified code and compares it with files that dump.cc wrote. This part isn't verified.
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
use arena::{force_node, Arena};
use build::*;
use dedup::drop_beaten;
use fastbuild::{break_class_fast, build_arena};
use std::collections::HashMap;
use std::rc::Rc;
use trees::*;
use vstd::prelude::Ghost;

const SCORES: [u32; 9] = [0, 0, 0, 1, 1, 2, 3, 5, 11];

// The dictionary, with "qu" as one letter that counts as two.
fn read_words(path: &str) -> Vec<(Vec<usize>, u32)> {
    let text = std::fs::read_to_string(path).unwrap();
    let mut words: Vec<&str> = text.split_whitespace().collect();
    words.sort();
    words.dedup();
    let ok = |w: &&str| w.len() >= 3 && w.bytes().all(|c| c.is_ascii_lowercase()) && !w.replace("qu", "").contains('q');
    words.into_iter().filter(ok).map(|w| (w.replace("qu", "q").bytes().map(|c| (c - b'a') as usize).collect(), SCORES[w.len().min(8)])).collect()
}
fn neighbors(cell: usize) -> Vec<usize> {
    let (x, y) = (cell as i32 / 4, cell as i32 % 4);
    (0..16).filter(|&c| c != cell && (c as i32 / 4 - x).abs() <= 1 && (c as i32 % 4 - y).abs() <= 1).collect()
}
// Same format as dump.cc.
fn dump(s: &SumN, out: &mut String) {
    let cells: u32 = s.kids.iter().enumerate().filter(|(_, k)| k.is_some()).map(|(i, _)| 1 << i).sum();
    out.push_str(&format!("{} {} {}\n", s.points, s.bound, cells));
    for c in s.kids.iter().flatten() {
        let letters: u32 = c.kids.iter().enumerate().filter(|(_, k)| k.is_some()).map(|(i, _)| 1 << i).sum();
        out.push_str(&format!("{} {}\n", c.bound, letters));
        for s in c.kids.iter().flatten() { dump(s, out); }
    }
}
// The same, for a node in an arena.
fn dump_arena(ar: &Arena, s: u32, out: &mut String) {
    let node = |i: u32| {
        let i = i as usize;
        (ar.v[i], ar.v[i + 1], i + 2)
    };
    let (bound, y, kids) = node(s);
    out.push_str(&format!("{} {} {}\n", y >> 16, bound, y & 0xffff));
    for &c in &ar.v[kids..][..(y & 0xffff).count_ones() as usize] {
        let (bound, letters, kids) = node(c);
        out.push_str(&format!("{bound} {letters}\n"));
        for &s in &ar.v[kids..][..letters.count_ones() as usize] { dump_arena(ar, s, out); }
    }
}
fn check(what: &str, got: &str, file: &str) {
    assert!(got == std::fs::read_to_string(file).unwrap(), "{what} doesn't match the C++");
    println!("  {what}: {} nodes, same as the C++", got.lines().count());
}
// F(T, B), from the paper.
fn force(s: &SumN, b: &[usize]) -> u32 { s.points + s.kids.iter().enumerate().map(|(c, k)| k.as_ref().and_then(|k| k.kids.get(b[c])).and_then(|x| x.as_ref()).map_or(0, |x| force(x, b))).sum::<u32>() }
// M(B): a plain Boggle search that can find a word more than once.
fn multi(t: &TrieN, bd: &[usize], near: &[Vec<usize>], cell: usize, used: u32) -> u32 {
    let Some(Some(t)) = t.kids.get(bd[cell]) else { return 0 };
    let used = used | 1 << cell;
    t.points + near[cell].iter().filter(|&&c| used >> c & 1 == 0).map(|&c| multi(t, bd, near, c, used)).sum::<u32>()
}
fn main() {
    // words, split order, class, cutoff, prefix of dump.cc's files
    let a: Vec<String> = std::env::args().collect();
    let order: Vec<usize> = a[2].split(',').map(|x| x.parse().unwrap()).collect();
    let cells: Vec<&[u8]> = a[3].split(' ').map(|x| x.as_bytes()).collect();
    let class: Vec<usize> = cells.iter().map(|c| c.len()).collect();
    let cutoff: u32 = a[4].parse().unwrap();
    let file = |name: &str| format!("{}{name}", a[5]);

    let dict = read_words(&a[1]);
    // dict_ok
    assert!(dict.iter().map(|w| w.1 as u64).sum::<u64>() <= u32::MAX as u64);
    let trie = make_trie(&dict);
    let near: Vec<Vec<usize>> = (0..16).map(neighbors).collect();
    let cls: Vec<Vec<usize>> = cells.iter().map(|c| c.iter().map(|x| (x - b'a') as usize).collect()).collect();
    let mut pos = vec![0; 16];
    for (i, &c) in order.iter().enumerate() { pos[c] = i; }
    let build = |dedup| build_tree(&trie, dict.len(), &near, &cls, &pos, dedup, Ghost::assume_new()).unwrap();
    println!("{}", a[3]);

    let (root, raw) = (Rc::new(build(true)), build(false));
    let dumped = |s: &SumN| { let mut out = String::new(); dump(s, &mut out); out };
    check("tree with dedup", &dumped(&root), &file("tree"));
    check("tree without dedup", &dumped(&raw), &file("raw"));
    let mut forced = String::new();
    for l in 0..class[order[0]] {
        let one = force_cell(&root, order[0], l, Ghost::assume_new());
        dump(&one, &mut forced);
        dump(&force_cell(&one, order[1], 0, Ghost::assume_new()), &mut forced);
    }
    check("forced trees", &forced, &file("forced"));

    // The same three, on nodes in an arena.
    let build = |dedup| build_arena(&trie, dict.len(), &near, &cls, &pos, dedup, dedup.then_some((order[0], order[1], 0)), Ghost::assume_new()).unwrap();
    let dumped = |ar: &Arena, s| { let mut out = String::new(); dump_arena(ar, s, &mut out); out };
    let (raw_ar, raw_root, _) = build(false);
    check("arena tree without dedup", &dumped(&raw_ar, raw_root), &file("raw"));
    let (mut ar, fast, idx) = build(true);
    check("arena tree with dedup", &dumped(&ar, fast), &file("tree"));
    let mut forced = String::new();
    for l in 0..class[order[0]] {
        let one = force_node(&mut ar, fast, order[0] as u32, l as u32).unwrap();
        dump_arena(&ar, one, &mut forced);
        let two = force_node(&mut ar, one, order[1] as u32, 0).unwrap();
        dump_arena(&ar, two, &mut forced);
    }
    check("arena forced trees", &forced, &file("forced"));
    // Force each pair of letters on the first two cells, then drop the paths that the index lists.
    let idx = idx.unwrap();
    let mut mark = vec![0; idx.paths.len()];
    let mut dropped = String::new();
    for l0 in 0..class[order[0]] {
        let one = force_node(&mut ar, fast, order[0] as u32, l0 as u32).unwrap();
        for l1 in 0..class[order[1]] {
            let two = force_node(&mut ar, one, order[1] as u32, l1 as u32).unwrap();
            let less = drop_beaten(&mut ar, two, &idx, &mut mark, l0, l1, Ghost::assume_new()).unwrap();
            dump_arena(&ar, less, &mut dropped);
        }
    }
    check("arena trees after the index", &dropped, &file("dropped"));
    check("arena tree after forcing", &dumped(&ar, fast), &file("tree"));

    let name = |b: &[usize]| b.iter().zip(&cells).map(|(&l, c)| c[l] as char).collect::<String>();
    let show = |out: Vec<Found>| { let mut lines: Vec<String> = out.iter().map(|f| format!("{} {}", f.bound, name(&f.board))).collect(); lines.sort(); lines };
    let lines = show(orderly_bound(&root, &order, &class, cutoff, Ghost::assume_new()));
    // Force everything, force some cells, and force none.
    for switchover in [0, root.bound / 2, root.bound] {
        let found = |dedup| show(break_class(&trie, dict.len(), &near, &cls, &order, cutoff, switchover, dedup, Ghost::assume_new(), Ghost::assume_new()).unwrap());
        assert!(show(break_tree(&root, &order, &class, cutoff, switchover, Ghost::assume_new())) == lines, "switchover {switchover}");
        assert!(found(true) == lines, "switchover {switchover}");
        let fast = |dedup| show(break_class_fast(&trie, dict.len(), &near, &cls, &order, cutoff, switchover, dedup, usize::MAX, Ghost::assume_new(), Ghost::assume_new()).unwrap());
        assert!(fast(true) == lines && fast(false) == found(false), "switchover {switchover}");
        assert!(found(false) == show(orderly_bound(&raw, &order, &class, cutoff, Ghost::assume_new())), "switchover {switchover}");
    }
    let mut cpp: Vec<String> = std::fs::read_to_string(file("boards")).unwrap().lines().map(String::from).collect();
    cpp.sort();
    assert!(lines == cpp, "boards don't match the C++");

    // Every board in the class: S(B), from the C++'s ordinary Boggle solver, <= F(T, B) <= M(B).
    let mut all = vec![];
    // With the index, a board's score on the tree can come out anywhere from S(B) to F(T, B).
    let indexed: Vec<HashMap<String, u32>> = [0, root.bound / 2, root.bound].into_iter().map(|switchover| {
        break_class_fast(&trie, dict.len(), &near, &cls, &order, cutoff, switchover, true, 0, Ghost::assume_new(), Ghost::assume_new()).unwrap().iter().map(|f| (name(&f.board), f.bound)).collect()
    }).collect();
    let (mut n, mut repeats, mut dropped) = (0, 0, 0);
    for line in std::fs::read_to_string(file("scores")).unwrap().lines() {
        let (score, board) = line.split_once(' ').unwrap();
        let score: u32 = score.parse().unwrap();
        let b: Vec<usize> = board.bytes().zip(&cells).map(|(x, c)| c.iter().position(|&y| x == y).unwrap()).collect();
        let bd: Vec<usize> = board.bytes().map(|x| (x - b'a') as usize).collect();
        let m: u32 = (0..16).map(|c| multi(&trie, &bd, &near, c, 0)).sum();
        let f = force(&root, &b);
        assert!(score <= f && f <= m && force(&raw, &b) == m && f <= root.bound, "{board}: {score} {f} {m}");
        for found in &indexed {
            match found.get(board) { Some(&x) => assert!(x >= cutoff && score <= x && x <= f, "{board}: {score} {x} {f}"), None => assert!(score < cutoff, "{board} is missing") }
        }
        n += 1;
        repeats += (score < m) as u32;
        dropped += (f < m) as u32;
        if f >= cutoff { all.push(format!("{f} {board}")); }
    }
    assert!(n == class.iter().product::<usize>());
    all.sort();
    assert!(lines == all, "boards don't match brute force");
    println!("  {} boards at or above {cutoff}, same as the C++ and brute force over {n} boards", lines.len());
    println!("  with the index, {} to {} boards, with every one that really scores {cutoff}", indexed.iter().map(|x| x.len()).min().unwrap(), indexed.iter().map(|x| x.len()).max().unwrap());
    println!("  S <= F <= M on every board; S < M on {repeats}, and dedup helps on {dropped}");
}
