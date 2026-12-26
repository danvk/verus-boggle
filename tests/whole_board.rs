// Runs the verified search on whole board sizes. This part isn't verified.
#[path = "../src/arena.rs"]
mod arena;
#[path = "../src/breaker.rs"]
mod breaker;
#[path = "../src/build.rs"]
mod build;
#[path = "../src/fastbuild.rs"]
mod fastbuild;
#[path = "../src/score.rs"]
mod score;
#[path = "../src/solve.rs"]
mod solve;
#[path = "../src/trees.rs"]
mod trees;
use build::*;
use solve::*;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use trees::*;
use vstd::prelude::Ghost;

const SCORES: [u32; 9] = [0, 0, 0, 1, 1, 2, 3, 5, 11];

fn read_words(path: &str) -> Vec<(Vec<usize>, u32)> {
    let text = std::fs::read_to_string(path).unwrap();
    let ok = |w: &&str| w.len() >= 3 && w.bytes().all(|c| c.is_ascii_lowercase()) && !w.replace("qu", "").contains('q');
    let words: std::collections::BTreeSet<&str> = text.split_whitespace().filter(ok).collect();
    words.into_iter().map(|w| (w.replace("qu", "q").bytes().map(|c| (c - b'a') as usize).collect(), SCORES[w.len().min(8)])).collect()
}
// The same format as break_all: "a b, corner:c d".
fn read_buckets(text: &str) -> Buckets {
    let list = |s: &str| -> Vec<Vec<usize>> { s.split_whitespace().map(|b| b.bytes().map(|c| (c - b'a') as usize).collect()).collect() };
    let mut out = Buckets { center: vec![], edge: vec![], corner: vec![] };
    for clause in text.split(',') {
        match clause.trim().split_once(':') {
            None => out = Buckets { center: list(clause), edge: list(clause), corner: list(clause) },
            Some(("center", b)) => out.center = list(b),
            Some(("edge", b)) => out.edge = list(b),
            Some(("corner", b)) => out.corner = list(b),
            _ => panic!("bad buckets"),
        }
    }
    out
}
fn name(b: &[usize]) -> String { b.iter().map(|&l| (b'a' + l as u8) as char).collect() }

// Every 2x2 board, scored without any of the verified code: all four cells touch, so a word
// can be found if each of its letters is on a different cell.
fn check_2x2(dict: &Vec<(Vec<usize>, u32)>) {
    let mut points: HashMap<Vec<usize>, u32> = HashMap::new();
    for (w, p) in dict { if w.len() <= 4 { let mut k = w.clone(); k.sort(); *points.entry(k).or_default() += p; } }
    for (cutoff, buckets) in [(5, "aeiosuy bcdfghjklmnpqrtvwxz"), (3, "aeijou bcdfgmpqvwxz hklnrsty")] {
        let found = find_boards(dict, 2, 2, &read_buckets(buckets), &vec![2, 0, 3, 1], cutoff, 2 * cutoff, true, Ghost::assume_new()).unwrap();
        let found: HashMap<Vec<usize>, u32> = found.into_iter().map(|f| (f.board, f.bound)).collect();
        let (mut wanted, mut used) = (0, HashSet::new());
        for i in 0..26usize.pow(4) {
            let b = [i % 26, i / 26 % 26, i / 676 % 26, i / 17576];
            let subsets: HashSet<Vec<usize>> = (0..16).map(|m| { let mut s: Vec<usize> = (0..4).filter(|c| m >> c & 1 == 1).map(|c| b[c]).collect(); s.sort(); s }).collect();
            let score: u32 = subsets.iter().filter_map(|s| points.get(s)).sum();
            let [p, q, r, s] = b;
            let images = [[p, q, r, s], [q, p, s, r], [r, s, p, q], [s, r, q, p], [p, r, q, s], [r, p, s, q], [q, s, p, r], [s, q, r, p]];
            let listed: Vec<_> = images.iter().filter_map(|m| found.get(&m[..]).map(|f| (m, f))).collect();
            assert!((score >= cutoff) == !listed.is_empty(), "{}", name(&b));
            for (m, f) in listed { assert!(*f == score); used.insert(*m); }
            wanted += (score >= cutoff) as u32;
        }
        assert!(used.len() == found.len());
        println!("2x2: {} boards listed stand for all {wanted} at or above {cutoff}, out of 456976", found.len());
    }
}
// Each line has a size, an ID, and what board_id.py says: is it canonical, and its buckets.
fn check_ids(buckets: &str, file: &str) {
    let bk = read_buckets(buckets);
    let mut setups = HashMap::new();
    let (mut n, mut yes) = (0, 0);
    for line in std::fs::read_to_string(file).unwrap().lines() {
        let v: Vec<&str> = line.split('\t').collect();
        let (w, h) = (v[0][..1].parse::<usize>().unwrap(), v[0][1..].parse::<usize>().unwrap());
        let s = setups.entry((w, h)).or_insert_with(|| set_up(&vec![(vec![0], 1)], w, h, &bk).unwrap());
        let ks = digits(v[1].parse().unwrap(), &s.nums);
        let canon = is_canonical(&ks, &s.nums, w, h, Ghost::assume_new());
        assert!(canon == (v[2] == "1"), "{line}");
        let cls: Vec<String> = class_letters(&bk, &ks, &s.nums, w, h).iter().map(|c| name(c)).collect();
        assert!(cls.join(" ") == v[3], "{line}");
        n += 1;
        yes += canon as u32;
    }
    println!("IDs: {n} classes match board_id.py; {yes} are canonical");
}
// Every canonical class on several threads, or every nth and those that break_all found
// boards in. The theorem doesn't mind how they're split up.
fn check_3x3(dict: &Vec<(Vec<usize>, u32)>, buckets: &str, cutoff: u32, file: &str, every: u64) {
    let bk = read_buckets(buckets);
    let s = set_up(dict, 3, 3, &bk).unwrap();
    let text = std::fs::read_to_string(file).unwrap();
    let wanted: Vec<(u64, &str)> = text.lines().filter_map(|l| l.split_once('\t')).map(|(id, b)| (id.parse().unwrap(), b)).collect();
    let ids: Vec<u64> = (0..s.total).filter(|id| id % every == 0 || wanted.iter().any(|w| w.0 == *id)).collect();
    let threads: usize = std::env::var("THREADS").map_or(3, |t| t.parse().unwrap());
    let next = AtomicUsize::new(0);
    let work = || {
        let mut out = vec![];
        loop {
            let Some(&id) = ids.get(next.fetch_add(1, Ordering::Relaxed)) else { return out };
            assert!(search_class(id, &s, &bk, &vec![4, 5, 3, 1, 7, 0, 2, 6, 8], cutoff, cutoff * 17 / 10, true, &mut out, Ghost::assume_new(), Ghost::assume_new()));
        }
    };
    let mut found: Vec<Found> = std::thread::scope(|t| { let ts: Vec<_> = (0..threads).map(|_| t.spawn(work)).collect(); ts.into_iter().flat_map(|t| t.join().unwrap()).collect() });
    found.sort_by(|a, b| b.bound.cmp(&a.bound).then(a.board.cmp(&b.board)));
    let mut names: Vec<String> = found.iter().map(|f| name(&f.board)).collect();
    names.sort();
    let mut wanted: Vec<&str> = wanted.into_iter().map(|w| w.1).collect();
    wanted.sort();
    assert!(names == wanted);
    println!("3x3: searched {} of {} classes, {} boards at or above {cutoff}, same as break_all; best is {} with {}", ids.len(), s.total, found.len(), name(&found[0].board), found[0].bound);
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "2x2" => check_2x2(&read_words(&a[2])),
        "ids" => check_ids(&a[2], &a[3]),
        "3x3" => check_3x3(&read_words(&a[2]), &a[3], a[4].parse().unwrap(), &a[5], a[6].parse().unwrap()),
        _ => panic!(),
    }
}
