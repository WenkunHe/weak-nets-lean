# Weak ε-nets in the plane

Two papers by Wenkun He, with Lean 4 proofs of their main results.

* **[A]** *Small weak ε-nets in the plane: the exact constant for three points is 1/2, and tighter bounds for more*
  ([PDF](papers/three-points.pdf), [LaTeX source](papers/three-points))
* **[B]** *Weak ε-nets in the plane: an $O(\varepsilon^{-3/2})$ upper bound and an $\Omega(\varepsilon^{-1}\log^4\frac1\varepsilon/(\log\log\frac1\varepsilon)^3)$ lower bound*
  ([PDF](papers/general-k.pdf), [LaTeX source](papers/general-k))

Let $\varepsilon_k$ be the least real number with the following property. For every finite set $P$ in the
plane there are at most $k$ points of the plane that meet every convex set containing more than
$\varepsilon_k|P|$ points of $P$.

## Results

| Result | Paper | Statement | Proof |
| --- | --- | --- | --- |
| $\varepsilon_3 = 1/2$, attained | [A] Theorem 1 | [ThreeValue](WeakNets/ThreeValue/Statement.lean) | [proof](WeakNets/ThreeValue/Proof.lean) |
| three points meet every convex strict majority | [A] Theorem 1(a) | [ThreeUpper](WeakNets/ThreeUpper/Statement.lean) | [proof](WeakNets/ThreeUpper/Proof.lean) |
| no ratio below $1/2$ works for three points | [A] Theorem 1(b) | [ThreeLower](WeakNets/ThreeLower/Statement.lean) | [proof](WeakNets/ThreeLower/Proof.lean) |
| $\varepsilon_4 \le 6/13$ | [A] Theorem 2(a) | [FourUpper](WeakNets/FourUpper/Statement.lean) | [proof](WeakNets/FourUpper/Proof.lean) |
| $\varepsilon_4 \ge 4/9$ | [A] Theorem 2(a) | [FourLower](WeakNets/FourLower/Statement.lean) | [proof](WeakNets/FourLower/Proof.lean) |
| $\varepsilon_5 \le 5/12$ | [A] Theorem 2(b) | [FiveUpper](WeakNets/FiveUpper/Statement.lean) | [proof](WeakNets/FiveUpper/Proof.lean) |
| $\varepsilon_5 \ge 2/5$ | [A] Theorem 2(b) | [FiveLower](WeakNets/FiveLower/Statement.lean) | [proof](WeakNets/FiveLower/Proof.lean) |
| $\varepsilon_6 \ge 5/14$, $\varepsilon_7 \ge 149/450$ | [A] Theorem 2(c) | [SixSevenLower](WeakNets/SixSevenLower/Statement.lean) | [proof](WeakNets/SixSevenLower/Proof.lean) |
| $\varepsilon_8 \ge 11/36$, $\varepsilon_9 \ge 5/18$ | [A] Theorem 2(c) | [EightNineLower](WeakNets/EightNineLower/Statement.lean) | [proof](WeakNets/EightNineLower/Proof.lean) |
| for $k\ge1$, no $\varepsilon \in (0,1)$ with $k\varepsilon < \frac{3}{4\ln 2}\log_2(1/\varepsilon)$ works for $k$ points | [B] Theorem 4 | [EveryKLower](WeakNets/EveryKLower/Statement.lean) | [proof](WeakNets/EveryKLower/Proof.lean) |
| lower bounds for $10 \le k \le 21$, and $\varepsilon_k > 4/(k+5)$ for $k \ge 22$ | [B] Section 3 and Theorem 5 | [TenUpLower](WeakNets/TenUpLower/Statement.lean) | [proof](WeakNets/TenUpLower/Proof.lean) |
| $k\varepsilon_k \ge (\ln k)^2/(60\ln\ln k)$ for $k \ge 3$ | [B] Theorem 6 | [GrowthLower](WeakNets/GrowthLower/Statement.lean) | [proof](WeakNets/GrowthLower/Proof.lean) |
| $k\varepsilon_k \ge (\ln k/\ln\ln k)^4/(896\cdot 128^4)$ for $k \ge 3$ | [B] Theorem 2(a) | [QuarticLower](WeakNets/QuarticLower/Statement.lean) | [proof](WeakNets/QuarticLower/Proof.lean) |
| $k\varepsilon_k \ge c(\ln k)^4/(\ln\ln k)^3$ for some $c>0$ and all $k \ge 3$ | [B] Theorem 2(b) | [QuarticLowerLog](WeakNets/QuarticLowerLog/Statement.lean) | [proof](WeakNets/QuarticLowerLog/Proof.lean) |
| $\varepsilon_k \le 100(\ln k)^{5/3}k^{-2/3}$ for $k \ge 2$ | [B] Theorem 3 | [ManyUpper](WeakNets/ManyUpper/Statement.lean) | [proof](WeakNets/ManyUpper/Proof.lean) |
| $\varepsilon_k \le Ck^{-2/3}$ for some $C$ and all $k \ge 1$ | [B] Theorem 1 | [NoLog](WeakNets/NoLog/Statement.lean) | [proof](WeakNets/NoLog/Proof.lean) |
| three candidates suffice for a Condorcet-winning set | [A] Corollary 5.1 | [Condorcet](WeakNets/Condorcet/Statement.lean) | [proof](WeakNets/Condorcet/Proof.lean) |

Each `Statement.lean` defines `P.Target`, and each `Proof.lean` proves `P.main : P.Target`, inside the
namespace `WeakNets.<Result>`. Most statements use the predicate

```lean
def Works (k : ℕ) (ε : ℝ) : Prop :=
  ∀ P : Finset Plane, ∃ Q : Finset Plane, Q.card ≤ k ∧
    ∀ C : Set Plane, Convex ℝ C →
      ε * P.card < (P.filter (· ∈ C)).card → ∃ q ∈ Q, q ∈ C
```

with `Plane := EuclideanSpace ℝ (Fin 2)`.

Some points to note:

* The recurrence calculations in Appendix E of [A] and the discrete Voronoi game in Corollary 5.2 of [A] are outside the formalized results.
* In `Condorcet` the winning set can be empty only when there are no voters.

## Build and check

Install [elan](https://github.com/leanprover/elan) and run

```sh
lake exe cache get Mathlib
lake build
lake env lean Axioms.lean
```

The toolchain is Lean 4.37.1 with Mathlib `v4.37.1`. `Axioms.lean` checks every `P.main` against its
`P.Target` and prints the axioms. Every proof depends only on `propext`, `Classical.choice` and `Quot.sound`.

Run the following checks from the package root. The two Python programs in [`certificates`](certificates)
check the lower-bound certificates and the four-probe upper certificate. They use only the standard library.

```sh
(cd certificates && python3 check_certificates.py && python3 check613.py)
```

The C++ program `check512.cpp` with the files `table512.bin` and `trees512.txt` checks the finite statements in the
proof of $\varepsilon_5\le5/12$. It takes about fifteen minutes of processor time.

```sh
(cd certificates && c++ -std=c++17 -O3 -pthread check512.cpp -o check512 && ./check512 table512.bin trees512.txt)
```

## Credits and license

The upper bound for three points adapts the method of Dohyeon Lee
([arXiv:2612.11695](https://arxiv.org/abs/2612.11695)). The election proof uses the reduction of Gabriel de
Azevedo and Ulysse Hennebelle ([arXiv:2608.27653](https://arxiv.org/abs/2608.27653)). The grid constructions for
large $k$ go back to Boris Bukh, Jiří Matoušek and Gabriel Nivasch
([arXiv:0812.5039](https://arxiv.org/abs/0812.5039)). The bounds in `GrowthLower`, `QuarticLower` and `QuarticLowerLog` use ideas of
Chaya Keller ([hexagonmath.org/2612.03333](https://hexagonmath.org/2612.03333v1)) and of Sujoy Bhore, Reilly Browne and Da Wei Zheng
([arXiv:2610.40982](https://arxiv.org/abs/2610.40982)). The upper bounds `ManyUpper` and `NoLog` follow Natan Rubin
([arXiv:1808.02686](https://arxiv.org/abs/1808.02686)).

The proofs were found and written in Lean by GPT-6.3 Astra (OpenAI) and Claude Opus 5.6 (Anthropic).

Copyright 2026 Wenkun He. The Lean code and the certificates are licensed under the [Apache License 2.0](LICENSE).
This license does not cover the papers in [`papers`](papers).
