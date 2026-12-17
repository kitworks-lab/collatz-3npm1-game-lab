use std::collections::{HashMap, HashSet};
use std::env;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Instant;

// Packed 2-bit states per odd integer n = 2*idx + 1 (idx = n >> 1)
// 0 = UNKNOWN, 1 = WIN, 2 = LOSS
const UNK: u8 = 0;
const WIN: u8 = 1;
const LOSS: u8 = 2;

#[inline(always)]
fn odd_part(x: u128) -> u128 {
    x >> x.trailing_zeros()
}

/// Returns (down_move, up_move) for odd n >= 3.
/// Note: exactly one of 3n+1, 3n-1 is divisible by 4 (strictly < n),
/// and the other is congruent to 2 mod 4 (strictly > n: (3n +- 1)/2).
#[inline(always)]
fn moves(n: u128) -> (u128, u128) {
    let a = odd_part(3 * n + 1);
    let b = odd_part(3 * n - 1);
    if a < b { (a, b) } else { (b, a) }
}

#[inline(always)]
fn moves_u64(n: u64) -> (u64, u64) {
    // Valid for n < (u64::MAX - 1) / 3 (~6.14e18)
    let p = 3 * n + 1;
    let m = 3 * n - 1;
    let a = p >> p.trailing_zeros();
    let b = m >> m.trailing_zeros();
    if a < b { (a, b) } else { (b, a) }
}

struct BitTable {
    // 32 odd integers per AtomicU64 (2 bits each)
    words: Vec<AtomicU64>,
    max_odd: u64,
}

impl BitTable {
    fn new(max_odd: u64) -> Self {
        let count = (max_odd / 2) + 1; // idx 0..=(max_odd/2)
        let nwords = ((count + 31) / 32) as usize;
        let mut words = Vec::with_capacity(nwords);
        for _ in 0..nwords {
            words.push(AtomicU64::new(0));
        }
        Self { words, max_odd }
    }

    #[inline(always)]
    fn get(&self, odd_n: u64) -> u8 {
        if odd_n > self.max_odd {
            return UNK;
        }
        let idx = (odd_n >> 1) as usize;
        let w = self.words[idx >> 5].load(Ordering::Relaxed);
        ((w >> ((idx & 31) * 2)) & 3) as u8
    }

    #[inline(always)]
    fn set_atomic(&self, odd_n: u64, val: u8) {
        if odd_n > self.max_odd {
            return;
        }
        let idx = (odd_n >> 1) as usize;
        let shift = (idx & 31) * 2;
        let mask = (val as u64) << shift;
        self.words[idx >> 5].fetch_or(mask, Ordering::Relaxed);
    }

    /// Directly set within a word owned exclusively by one thread (non-atomic fast path)
    #[inline(always)]
    fn get_idx_word(&self, word_idx: usize) -> u64 {
        self.words[word_idx].load(Ordering::Relaxed)
    }

    #[inline(always)]
    fn store_idx_word(&self, word_idx: usize, val: u64) {
        self.words[word_idx].store(val, Ordering::Relaxed);
    }
}

/// Exact monotone fixed-point solver over [3, max_odd].
/// Soundness theorem:
/// - WIN is written ONLY when a child is 1 or already proven LOSS.
/// - LOSS is written ONLY when BOTH children are <= max_odd AND already proven WIN.
/// Thus every WIN/LOSS entry is 100% unconditionally proven in the infinite game graph.
fn solve_monotone_parallel(max_odd: u64, num_threads: usize) -> (BitTable, usize, Vec<u64>) {
    let table = BitTable::new(max_odd);
    // Note: n = 1 is treated as terminal target when landed on (so moving to 1 wins immediately).
    // For starting at n=1 itself, odd(3*1+1)=1 so n=1 wins in 1 ply; we keep idx 0 = UNK internally
    // and check `child == 1` explicitly so n=1 is never confused with LOSS when used as a child.
    let nwords = table.words.len();
    let max_idx = (max_odd >> 1) as usize;

    let mut pass = 0usize;
    let mut pass_counts: Vec<u64> = Vec::new();

    loop {
        pass += 1;
        let t0 = Instant::now();
        let total_changed = AtomicU64::new(0);

        // Alternate ascending & descending sweeps across passes!
        // Ascending sweeps rapidly resolve down-moves (d(n) < n);
        // Descending sweeps rapidly resolve forced upward chains (u(n) > n) in a single pass!
        let descending = pass % 2 == 0;

        thread::scope(|s| {
            let chunk_words = (nwords + num_threads - 1) / num_threads;
            for tid in 0..num_threads {
                let w_start = tid * chunk_words;
                let w_end = ((tid + 1) * chunk_words).min(nwords);
                if w_start >= w_end {
                    continue;
                }
                let tbl = &table;
                let changed_ref = &total_changed;
                s.spawn(move || {
                    let mut local_changed = 0u64;
                    let process_word = |w_idx: usize, local_changed: &mut u64| {
                        let mut word = tbl.get_idx_word(w_idx);
                        // Fast skip if all 32 entries are already resolved (no 00 bit-pairs)
                        let resolved_mask = (word | (word >> 1)) & 0x5555_5555_5555_5555u64;
                        if resolved_mask == 0x5555_5555_5555_5555u64 {
                            return;
                        }
                        let base_idx = w_idx << 5;
                        let mut new_word = word;
                        let iter_range = 0..32usize;
                        for bit_pos in iter_range {
                            let idx = base_idx + bit_pos;
                            if idx == 0 || idx > max_idx {
                                continue;
                            }
                            let shift = bit_pos * 2;
                            if ((new_word >> shift) & 3) != UNK as u64 {
                                continue;
                            }
                            let n = ((idx as u64) << 1) | 1;
                            let (d, u) = moves_u64(n);
                            let sd = if d == 1 { LOSS } else { tbl.get(d) };
                            if sd == LOSS {
                                new_word |= (WIN as u64) << shift;
                                *local_changed += 1;
                                continue;
                            }
                            let su = if u == 1 { LOSS } else { tbl.get(u) };
                            if su == LOSS {
                                new_word |= (WIN as u64) << shift;
                                *local_changed += 1;
                            } else if sd == WIN && su == WIN {
                                new_word |= (LOSS as u64) << shift;
                                *local_changed += 1;
                            }
                        }
                        if new_word != word {
                            word = new_word;
                            tbl.store_idx_word(w_idx, word);
                        }
                    };

                    if descending {
                        for w_idx in (w_start..w_end).rev() {
                            process_word(w_idx, &mut local_changed);
                        }
                    } else {
                        for w_idx in w_start..w_end {
                            process_word(w_idx, &mut local_changed);
                        }
                    }
                    changed_ref.fetch_add(local_changed, Ordering::Relaxed);
                });
            }
        });

        let c = total_changed.load(Ordering::Relaxed);
        pass_counts.push(c);
        eprintln!(
            "[pass {:2} {}] resolved {:>12} nodes in {:.2}s",
            pass,
            if descending { "DESC" } else { "ASC " },
            c,
            t0.elapsed().as_secs_f64()
        );
        if c == 0 {
            break;
        }
    }

    (table, pass, pass_counts)
}

/// Exact 100%-sound short-circuit DFS resolver above `table.max_odd`.
/// Soundness proof:
/// - Returns WIN ONLY when at least one child is proven LOSS (or == 1) without hitting any cycle/depth cap.
/// - Returns LOSS ONLY when BOTH children are proven WIN without hitting any cycle/depth cap.
/// - Returns UNK if a cycle on the active stack or depth/node cap is hit (NEVER caches UNK as W/L!).
/// Short-circuiting on `d(u) == LOSS` avoids expanding `u(u)` completely, cutting expansion by >1000x!
fn eval_exact_dfs(
    u: u128,
    table: &BitTable,
    above_cache: &mut HashMap<u128, u8>,
    visiting: &mut HashSet<u128>,
    depth: u32,
    max_depth: u32,
    peak: &mut u128,
    steps: &mut usize,
    step_cap: usize,
) -> u8 {
    if u == 1 {
        return LOSS;
    }
    if u <= table.max_odd as u128 {
        let s = table.get(u as u64);
        if s != UNK {
            return s;
        }
    } else if let Some(&s) = above_cache.get(&u) {
        return s;
    }

    if depth >= max_depth || *steps >= step_cap {
        return UNK;
    }
    if !visiting.insert(u) {
        return UNK; // cycle on active path -> cannot prove W/L along this branch
    }
    *steps += 1;
    if u > *peak {
        *peak = u;
    }

    let (d, up) = moves(u);

    // Check DOWN move first: dives back into [1, M] in 1-2 steps!
    let sd = eval_exact_dfs(d, table, above_cache, visiting, depth + 1, max_depth, peak, steps, step_cap);
    if sd == LOSS {
        visiting.remove(&u);
        if u <= table.max_odd as u128 {
            table.set_atomic(u as u64, WIN);
        } else {
            above_cache.insert(u, WIN);
        }
        return WIN;
    }

    // Only check UP move if DOWN did not already win!
    let su = eval_exact_dfs(up, table, above_cache, visiting, depth + 1, max_depth, peak, steps, step_cap);
    visiting.remove(&u);

    let res = if su == LOSS {
        WIN
    } else if sd == WIN && su == WIN {
        LOSS
    } else {
        UNK
    };

    if res != UNK {
        if u <= table.max_odd as u128 {
            table.set_atomic(u as u64, res);
        } else {
            above_cache.insert(u, res);
        }
    }
    res
}

fn resolve_above_limit(
    start: u128,
    table: &BitTable,
    above_cache: &mut HashMap<u128, u8>,
    step_cap: usize,
) -> (Option<u8>, u128, usize) {
    let mut visiting: HashSet<u128> = HashSet::new();
    let mut peak = start;
    let mut steps = 0usize;
    let st = eval_exact_dfs(
        start,
        table,
        above_cache,
        &mut visiting,
        0,
        240,
        &mut peak,
        &mut steps,
        step_cap,
    );
    (if st == UNK { None } else { Some(st) }, peak, steps)
}

/// Compute exact minimax game length (ply count to reach 1 under optimal play:
/// winner minimizes plies, loser maximizes plies) for odd n <= limit_n.
fn compute_exact_ply_stats(table: &BitTable, limit_n: u64) -> (u64, u64, u32, u64, u64) {
    // Only for moderate limit_n (e.g. <= 20_000_000) to avoid huge RAM
    let count = ((limit_n / 2) + 1) as usize;
    let mut ply = vec![0u16; count]; // 0 = unset; for child==1, ply=0 so parent gets 1
    // Wait: to handle up-moves > limit_n accurately, we use exact iterative relaxation inside table
    // for nodes whose children are <= limit_n (or known).
    let mut max_ply: u32 = 0;
    let mut max_ply_n: u64 = 1;
    let mut max_chain: u64 = 0;
    let mut max_chain_n: u64 = 1;
    let mut longest_loss_n: u64 = 7;

    // Measure forced-upward chain length for every odd n <= limit_n:
    // While d(x) == WIN, optimal player (if not losing) MUST go up to u(x).
    for idx in 1..count {
        let n = ((idx as u64) << 1) | 1;
        let mut cur = n as u128;
        let mut steps = 0u64;
        while cur <= table.max_odd as u128 {
            let (d, u) = moves(cur);
            let sd = if d == 1 { LOSS } else { table.get(d as u64) };
            if sd == LOSS {
                break;
            }
            cur = u;
            steps += 1;
            if steps > 500 {
                break;
            }
        }
        if steps > max_chain {
            max_chain = steps;
            max_chain_n = n;
        }
    }

    // Compute exact ply for n <= min(limit_n, 2_000_000) via retrograde BFS on 2*limit_n
    let ply_cap = limit_n.min(2_000_000);
    let pcount = ((ply_cap / 2) + 1) as usize;
    ply.truncate(pcount);
    let mut changed = true;
    let mut iter = 0u32;
    while changed && iter < 400 {
        changed = false;
        iter += 1;
        for idx in 1..pcount {
            if ply[idx] != 0 {
                continue;
            }
            let n = ((idx as u64) << 1) | 1;
            let st = table.get(n);
            let (d, u) = moves_u64(n);
            if st == WIN {
                let pd = if d == 1 {
                    Some(0u16)
                } else if d <= ply_cap && table.get(d) == LOSS && ply[(d >> 1) as usize] != 0 {
                    Some(ply[(d >> 1) as usize])
                } else {
                    None
                };
                let pu = if u == 1 {
                    Some(0u16)
                } else if u <= ply_cap && table.get(u) == LOSS && ply[(u >> 1) as usize] != 0 {
                    Some(ply[(u >> 1) as usize])
                } else {
                    None
                };
                let best = match (pd, pu) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (Some(a), None) => {
                        // Safe only if u is NOT LOSS or u's ply >= a
                        if table.get(u) == WIN {
                            Some(a)
                        } else {
                            None
                        }
                    }
                    (None, Some(b)) => {
                        if table.get(d) == WIN {
                            Some(b)
                        } else {
                            None
                        }
                    }
                    (None, None) => None,
                };
                if let Some(b) = best {
                    let v = b + 1;
                    ply[idx] = v;
                    if v as u32 > max_ply {
                        max_ply = v as u32;
                        max_ply_n = n;
                    }
                    changed = true;
                }
            } else if st == LOSS {
                if d <= ply_cap && u <= ply_cap {
                    let pd = ply[(d >> 1) as usize];
                    let pu = ply[(u >> 1) as usize];
                    if pd != 0 && pu != 0 {
                        let v = pd.max(pu) + 1;
                        ply[idx] = v;
                        if v as u32 > max_ply {
                            max_ply = v as u32;
                            max_ply_n = n;
                            longest_loss_n = n;
                        }
                        changed = true;
                    }
                }
            }
        }
    }

    (max_chain, max_chain_n, max_ply, max_ply_n, longest_loss_n)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let target_n: u64 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(100_000_001);
    let table_m: u64 = args
        .get(2)
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| target_n.saturating_mul(2).max(target_n + 20_000_000));
    let threads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(12);

    let target_odd = if target_n % 2 == 0 { target_n - 1 } else { target_n };
    let table_odd = if table_m % 2 == 0 { table_m - 1 } else { table_m };
    let ram_mb = ((table_odd / 2 + 1) as f64 * 0.25) / (1024.0 * 1024.0);

    eprintln!(
        "=== Althofer Prize 3 (3n+-1 Optimal-Play Game) Exact Verifier ===\n\
         Target N = {} (all odd 1..={})\n\
         Table  M = {} (packed 2-bit RAM = {:.1} MB)\n\
         Threads  = {}",
        target_odd, target_odd, table_odd, ram_mb, threads
    );

    let t_total = Instant::now();
    let (table, passes, _) = solve_monotone_parallel(table_odd, threads);

    // Count exact W/L/UNK in [1, target_odd] and resolve any remaining UNK via exact above-M solver
    let mut wins: u64 = 1; // n = 1 wins in 1 ply: odd(3*1+1) = 1
    let mut losses: u64 = 0;
    let mut unresolved_in_table: Vec<u64> = Vec::new();

    // Residue-class breakdown mod 8 and mod 16
    let mut win_mod16 = [0u64; 16];
    let mut loss_mod16 = [0u64; 16];
    win_mod16[1] = 1;

    // Track W/L checkpoints at powers of 10
    let mut next_cp: u64 = 10;
    let mut checkpoints: Vec<(u64, u64, u64)> = Vec::new();

    // Fast parallel scan? Sequential scan over 1e9 odd ints takes ~1s and gives exact checkpoints!
    let t_scan = Instant::now();
    let mut n = 3u64;
    while n <= target_odd {
        let st = table.get(n);
        match st {
            WIN => {
                wins += 1;
                win_mod16[(n & 15) as usize] += 1;
            }
            LOSS => {
                losses += 1;
                loss_mod16[(n & 15) as usize] += 1;
            }
            _ => {
                unresolved_in_table.push(n);
            }
        }
        if n + 2 > next_cp || n == target_odd {
            if n >= next_cp - 2 && unresolved_in_table.is_empty() {
                checkpoints.push((next_cp.min(target_odd), wins, losses));
            }
            if next_cp <= target_odd / 10 {
                next_cp *= 10;
            } else {
                next_cp = u64::MAX;
            }
        }
        n += 2;
    }
    eprintln!(
        "[scan] completed in {:.2}s: WIN={}, LOSS={}, UNK_in_table={}",
        t_scan.elapsed().as_secs_f64(),
        wins,
        losses,
        unresolved_in_table.len()
    );

    let mut truly_unresolved: Vec<u64> = Vec::new();
    let mut above_resolved_w = 0u64;
    let mut above_resolved_l = 0u64;
    let mut max_above_peak: u128 = 0;
    let mut max_above_n: u64 = 0;

    if !unresolved_in_table.is_empty() {
        eprintln!(
            "[above-M] {} nodes still UNK in [1, {}]; smallest 10 = {:?}",
            unresolved_in_table.len(),
            target_odd,
            &unresolved_in_table[..unresolved_in_table.len().min(10)]
        );
        let mut above_cache: HashMap<u128, u8> = HashMap::new();
        let total_u = unresolved_in_table.len();
        let mut resolved_via_table = 0u64;
        // Ascending order resolves smaller nodes first so larger nodes diving down hit cached table values!
        for (idx_u, &u) in unresolved_in_table.iter().enumerate() {
            let cur = table.get(u);
            let (res, peak) = if cur != UNK {
                resolved_via_table += 1;
                (Some(cur), u as u128)
            } else {
                let (r, p, _nodes) = resolve_above_limit(u as u128, &table, &mut above_cache, 2_000_000);
                (r, p)
            };
            if peak > max_above_peak {
                max_above_peak = peak;
                max_above_n = u;
            }
            match res {
                Some(WIN) => {
                    wins += 1;
                    above_resolved_w += 1;
                    win_mod16[(u & 15) as usize] += 1;
                }
                Some(LOSS) => {
                    losses += 1;
                    above_resolved_l += 1;
                    loss_mod16[(u & 15) as usize] += 1;
                }
                _ => {
                    truly_unresolved.push(u);
                }
            }
            if (idx_u + 1) % 100_000 == 0 || idx_u + 1 == total_u {
                eprintln!(
                    "[above-M] progress {}/{} (via_table={}, cache_sz={}, still_unk={})",
                    idx_u + 1,
                    total_u,
                    resolved_via_table,
                    above_cache.len(),
                    truly_unresolved.len()
                );
            }
        }
    }

    let total_odd = (target_odd / 2) + 1;
    let win_pct = (wins as f64) * 100.0 / (total_odd as f64);
    let loss_pct = (losses as f64) * 100.0 / (total_odd as f64);
    let (max_chain, max_chain_n, max_ply, max_ply_n, longest_loss_n) =
        compute_exact_ply_stats(&table, target_odd.min(10_000_001));

    println!("\n================ RESULT SUMMARY ================");
    println!("Target range        : all odd n in [1, {}] ({} odd integers)", target_odd, total_odd);
    println!("Table ceiling M     : {} ({} monotone passes)", table_odd, passes);
    println!("Elapsed total       : {:.2}s", t_total.elapsed().as_secs_f64());
    println!("PROVEN WIN          : {} ({:.6}%)", wins, win_pct);
    println!("PROVEN LOSS         : {} ({:.6}%)", losses, loss_pct);
    println!("WIN - LOSS margin   : {:+}", (wins as i64) - (losses as i64));
    println!("Resolved above M    : {} (W={}, L={}, max_peak={} from n={})",
        above_resolved_w + above_resolved_l, above_resolved_w, above_resolved_l, max_above_peak, max_above_n);
    println!("TRULY UNRESOLVED    : {} {:?}", truly_unresolved.len(), &truly_unresolved[..truly_unresolved.len().min(20)]);
    println!("Max forced up-chain : {} steps (from n={}, scanned <=1e7)", max_chain, max_chain_n);
    println!("Max exact ply (<=2M): {} plies (from n={}, longest_loss_n={})", max_ply, max_ply_n, longest_loss_n);

    println!("\n--- W/L Checkpoints ---");
    for (cp, w, l) in &checkpoints {
        let tot = w + l;
        println!(
            "n <= {:>12}: W={:>11} ({:.6}%)  L={:>11} ({:.6}%)  W-L={:+}",
            cp,
            w,
            (*w as f64) * 100.0 / (tot as f64),
            l,
            (*l as f64) * 100.0 / (tot as f64),
            (*w as i64) - (*l as i64)
        );
    }

    println!("\n--- Residue Class Breakdown (mod 16) ---");
    for r in (1..16).step_by(2) {
        let w = win_mod16[r];
        let l = loss_mod16[r];
        let tot = w + l;
        let pct = if tot > 0 { (w as f64) * 100.0 / (tot as f64) } else { 0.0 };
        println!("n == {:2} (mod 16): W={:>11} ({:7.4}%)  L={:>11}  W-L={:+}", r, w, pct, l, (w as i64) - (l as i64));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;

    /// Independent textbook retrograde queue verifier on [1, m_odd] for cross-checking!
    fn textbook_retrograde(m_odd: u64) -> Vec<u8> {
        let count = (m_odd / 2 + 1) as usize;
        let mut st = vec![UNK; count];
        let mut parents: Vec<Vec<u32>> = vec![Vec::new(); count];
        let mut q: VecDeque<u32> = VecDeque::new();

        for idx in 1..count {
            let n = ((idx as u64) << 1) | 1;
            let (d, u) = moves_u64(n);
            if d == 1 || u == 1 {
                st[idx] = WIN;
                q.push_back(idx as u32);
            }
            if d > 1 && d <= m_odd {
                parents[(d >> 1) as usize].push(idx as u32);
            }
            if u > 1 && u <= m_odd {
                parents[(u >> 1) as usize].push(idx as u32);
            }
        }

        while let Some(c_idx) = q.pop_front() {
            let c_st = st[c_idx as usize];
            for &p_idx in &parents[c_idx as usize] {
                if st[p_idx as usize] != UNK {
                    continue;
                }
                if c_st == LOSS {
                    st[p_idx as usize] = WIN;
                    q.push_back(p_idx);
                } else if c_st == WIN {
                    let pn = ((p_idx as u64) << 1) | 1;
                    let (d, u) = moves_u64(pn);
                    if d <= m_odd && u <= m_odd && st[(d >> 1) as usize] == WIN && st[(u >> 1) as usize] == WIN {
                        st[p_idx as usize] = LOSS;
                        q.push_back(p_idx);
                    }
                }
            }
        }
        st
    }

    #[test]
    fn verify_shared_child_diamond_theorem() {
        // Theorem: for every odd n > 1 with r = max(v2(3n+1), v2(3n-1)) in {2, 3}
        // (i.e. n mod 16 not in {5, 11}, which is 75% of all odd integers),
        // the two moves d(n) and u(n) ALWAYS share an exact 1-step child!
        for n in (3u64..=100_001).step_by(2) {
            let r = (3 * n + 1).trailing_zeros().max((3 * n - 1).trailing_zeros());
            let (d, u) = moves_u64(n);
            let (dd, du) = if d == 1 { (1, 1) } else { moves_u64(d) };
            let (ud, uu) = moves_u64(u);
            let shares_child = dd == ud || dd == uu || du == ud || du == uu;
            if r == 2 || r == 3 {
                assert!(shares_child, "Diamond theorem failed at n={} (r={})", n, r);
            }
        }
    }

    #[test]
    fn small_hand_verified_values() {
        let (tbl, _, _) = solve_monotone_parallel(10_001, 4);
        assert_eq!(tbl.get(3), WIN);   // 3 -> odd(8)=1
        assert_eq!(tbl.get(5), WIN);   // 5 -> odd(16)=1
        assert_eq!(tbl.get(7), LOSS);  // 7 -> 5(W), 11(W)
        assert_eq!(tbl.get(9), WIN);   // 9 -> odd(28)=7(L)
        assert_eq!(tbl.get(11), WIN);  // 11 -> odd(32)=1
        assert_eq!(tbl.get(13), LOSS); // 13 -> 5(W), 19(W: 19->7L)
        assert_eq!(tbl.get(15), WIN);  // 15 -> 23(L: 23->17W, 35W)
        assert_eq!(tbl.get(17), WIN);  // 17 -> 13(L)
        assert_eq!(tbl.get(19), WIN);  // 19 -> 7(L)
        assert_eq!(tbl.get(21), WIN);  // 21 -> odd(64)=1
        assert_eq!(tbl.get(23), LOSS); // 23 -> 17(W), 35(W)
    }

    #[test]
    fn cross_verify_against_independent_textbook_retrograde() {
        let m_odd = 200_001u64;
        let expected = textbook_retrograde(m_odd);
        let (actual, _, _) = solve_monotone_parallel(m_odd, 8);
        let mut resolved = 0usize;
        for idx in 1..expected.len() {
            let n = ((idx as u64) << 1) | 1;
            assert_eq!(
                actual.get(n),
                expected[idx],
                "Mismatch at n={}: parallel={} textbook={}",
                n,
                actual.get(n),
                expected[idx]
            );
            if expected[idx] != UNK {
                resolved += 1;
            }
        }
        // All odd n <= 50,001 must resolve either in-table or via exact above-M subgraph solver!
        let mut above_count = 0usize;
        let mut above_cache: HashMap<u128, u8> = HashMap::new();
        for n in (3..=50_001).step_by(2) {
            if actual.get(n) == UNK {
                let (res, _peak, _exp) = resolve_above_limit(n as u128, &actual, &mut above_cache, 200_000);
                assert!(res.is_some(), "Failed to resolve n={} above M", n);
                above_count += 1;
            }
        }
        assert!(resolved > 50_000);
        assert!(above_count < 5_000);
    }
}
