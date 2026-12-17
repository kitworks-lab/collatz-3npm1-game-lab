# collatz-3npm1-game-lab

Exact, zero-truncation-error parallel Rust verifier and structural analyzer for **Ingo Althöfer's 2-Player Optimal-Play $3n \pm 1$ Game** ([Prize 3 — €500](https://althofer.de/collatz-prizes.html), `PPL 119`).

## Game Rules

- State: an odd positive integer $n \ge 1$.
- On each turn, the active player chooses either:
  - $f_+(n) = \mathrm{odd}(3n + 1)$, or
  - $f_-(n) = \mathrm{odd}(3n - 1)$,
  where $\mathrm{odd}(x) = x / 2^{v_2(x)}$.
- If the resulting odd integer is $1$, the player who made that move **wins immediately**.
- **Open Conjecture (Althöfer, 2023)**: Under optimal play by both players, does every odd starting integer $n \ge 1$ terminate at $1$ (i.e., are there zero draw / infinite-loop positions)?

---

## Verified Result up to $N = 2,000,000,000$ (1,000,000,000 Odd Integers)

Using a sound 2-bit packed parallel monotone fixed-point table ($M = 10^{10}$, 1.19 GB RAM) paired with an exact cycle-guarded short-circuit DFS above $M$, we verified **every odd integer $n \in [1, 1,999,999,999]$** (2× the previously published $10^9 - 1$ verification bound) with **zero unresolved positions** in **149.39 seconds** on an AMD Ryzen 9 9950X3D (12 threads, Rust 1.100.1 `--release`).

| Metric | Verified Value |
|---|---|
| Verified Range | All odd $n \in [1, 1,999,999,999]$ (`1,000,000,000` odd integers) |
| Table Ceiling $M$ | `9,999,999,999` (131 monotone passes, `1,192.1 MB` RAM) |
| Above-$M$ Exact DFS Resolutions | `4,796,083` (`cache_sz = 14,517,681`) |
| **Unresolved / Draw Candidates** | **`0`** (`100.000000%` proven termination) |
| Proven First-Player Wins (`WIN`) | `526,722,425` (**`52.672243%`**) |
| Proven First-Player Losses (`LOSS`) | `473,277,575` (**`47.327757%`**) |
| `WIN − LOSS` Margin | `+53,444,850` |
| Max Observed Excursion Peak | `4,790,016,695,467` (~4.79 trillion, `2,432× n`, from `n = 1,969,309,593`) |
| Total Wall Time | `149.39 s` |

Full output log: [`results/result-2B-verified.txt`](results/result-2B-verified.txt).

---

## Structural Discoveries

### 1. The Collatz Shared-Child Diamond Theorem

If the two moves from $n$ had independent win probabilities $p$, the fixed point $1 - p = p^2$ would give the Golden Ratio $p = \frac{\sqrt{5}-1}{2} \approx \mathbf{61.803\%}$. Instead, the observed win rate is **`52.672%`**, and varies dramatically by residue class $\bmod 16$:

| Residue $\bmod 16$ | $r = \max(v_2(3n\pm 1))$ | Shares 1-Step Child? | Verified `WIN` % ($n < 2\times 10^9$) |
|---:|:---:|:---:|---:|
| `1`, `15` | $r = 2$ | **Yes** ($u = 2d \mp 1$) | `51.9289%` / `51.9287%` |
| `3`, `13` | $r = 3$ | **Yes** ($u = 4d \pm 1$) | `50.7656%` / `50.7621%` |
| `5`, `11` | $r \ge 4$ | **No** | **`57.8689%` / `57.8674%`** |
| `7`, `9` | $r = 2$ | **Yes** ($u = 2d \pm 1$) | `50.1294%` / `50.1269%` |

**Proof (1 line).** Let $d(n) < n < u(n)$ be the two legal moves from odd $n > 1$, and $r = \max(v_2(3n+1), v_2(3n-1)) \ge 2$. Since $2 u(n) - 2^r d(n) = \pm 2$, we have $u(n) = 2^{r-1} d(n) \pm 1$:
- When **$r = 2$** ($n \equiv 1, 7, 9, 15 \pmod{16}$): $u(n) = 2 d(n) \mp 1 \implies 3 u(n) \pm 1 = 2(3 d(n) \mp 1) \implies f_\pm(u(n)) = f_\mp(d(n))$.
- When **$r = 3$** ($n \equiv 3, 13 \pmod{16}$): $u(n) = 4 d(n) \pm 1 \implies 3 u(n) \pm 1 = 4(3 d(n) \pm 1) \implies f_\pm(u(n)) = f_\pm(d(n))$.

Thus for **75% of all odd integers**, the two moves $d(n)$ and $u(n)$ share a common 1-step child $z$. Whenever $z \in L$, both $d(n)$ and $u(n)$ are simultaneously `WIN`, forcing $n \in L$ and compressing the first-player win rate from $61.80\%$ down toward $50\%$. Only on $n \equiv 5, 11 \pmod{16}$ ($r \ge 4$, 25% of odd integers) does this 1-step diamond break, jumping the win rate by **+7.7 percentage points** to `57.87%`.

### 2. Exact 2-Adic Negation Symmetry

Because $f_\pm(-n) = -f_\mp(n)$ on $\mathbb{Z}_2^\times$, win probabilities satisfy $P(W \mid r) = P(W \mid 16 - r)$ to 5 significant digits (`1↔15`, `3↔13`, `5↔11`, `7↔9`).

---

## Soundness & Verification

1. **Monotone Induction Soundness**: Inside $[3, M]$, `WIN` is written *only* when at least one child is `1` or already proven `LOSS`; `LOSS` is written *only* when *both* children lie in $[1, M]$ and are already proven `WIN`. No truncation assumption is ever made.
2. **Above-$M$ Cycle-Safe Exact DFS**: Residual unknown nodes are resolved by short-circuit DFS (`d(u)` checked first) tracking the active recursion stack; any cycle or depth-cap hit returns `UNK` and is never cached as `WIN`/`LOSS`.
3. **Independent Cross-Verification (`cargo test --release`)**:
   - `verify_shared_child_diamond_theorem`: verifies the Shared-Child Diamond identity for all $n \le 100,001$.
   - `small_hand_verified_values`: verifies $n = 3, 5, 7, \dots, 23$ against manual derivation.
   - `cross_verify_against_independent_textbook_retrograde`: verifies 100.000% bit-for-bit agreement against an independent textbook parent-list retrograde queue solver across all $100,000$ odd integers up to $200,001$.

## Usage

```bash
# Run all 3 verification unit tests (0 warnings)
cargo test --release

# Build and verify up to N = 100,000,000 (table M = 1,000,000,000, ~12s, 119 MB RAM)
cargo build --release
./target/release/althofer-3n-pm1 100000000 1000000000 12

# Reproduce the 2,000,000,000 verification (table M = 10,000,000,000, ~150s, 1.19 GB RAM)
./target/release/althofer-3n-pm1 2000000000 10000000000 12
```

## License

MIT License — KitWorks Lab (2026)
