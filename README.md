# Small weak ε-nets in the plane

Lean 4 proofs for the paper *Small weak ε-nets in the plane: the exact constant for three points and
bounds for four, five and more* by Wenkun He.

Let $\varepsilon_k$ be the least real number with the following property. For every finite set $P$ in the
plane there are at most $k$ points of the plane that meet every convex set containing more than
$\varepsilon_k|P|$ points of $P$.

## Results

| Result | Paper | Statement | Proof |
| --- | --- | --- | --- |
| $\varepsilon_3 = 1/2$, attained | Theorem 1 | [ThreeValue](WeakNets/ThreeValue/Statement.lean) | [proof](WeakNets/ThreeValue/Proof.lean) |
| three points meet every convex strict majority | Theorem 1(a) | [ThreeUpper](WeakNets/ThreeUpper/Statement.lean) | [proof](WeakNets/ThreeUpper/Proof.lean) |
| no ratio below $1/2$ works for three points | Theorem 1(b) | [ThreeLower](WeakNets/ThreeLower/Statement.lean) | [proof](WeakNets/ThreeLower/Proof.lean) |
| $\varepsilon_4 \le 7/15$ | Theorem 2 | [FourUpper](WeakNets/FourUpper/Statement.lean) | [proof](WeakNets/FourUpper/Proof.lean) |
| $\varepsilon_4 \ge 4/9$ | Theorem 2 | [FourLower](WeakNets/FourLower/Statement.lean) | [proof](WeakNets/FourLower/Proof.lean) |
| $\varepsilon_5 \le 4/9$ | Theorem 3 | [FiveUpper](WeakNets/FiveUpper/Statement.lean) | [proof](WeakNets/FiveUpper/Proof.lean) |
| $\varepsilon_5 \ge 2/5$ | Theorem 3 | [FiveLower](WeakNets/FiveLower/Statement.lean) | [proof](WeakNets/FiveLower/Proof.lean) |
| $\varepsilon_6 \ge 5/14$, $\varepsilon_7 \ge 149/450$ | Theorem 4 | [SixSevenLower](WeakNets/SixSevenLower/Statement.lean) | [proof](WeakNets/SixSevenLower/Proof.lean) |
| $\varepsilon_8 \ge 11/36$, $\varepsilon_9 \ge 5/18$ | Theorem 4 | [EightNineLower](WeakNets/EightNineLower/Statement.lean) | [proof](WeakNets/EightNineLower/Proof.lean) |
| no $\varepsilon \in (0,1)$ with $k\varepsilon < \log_2(1/\varepsilon)$ works for $k$ points | Theorem 5 | [EveryKLower](WeakNets/EveryKLower/Statement.lean) | [proof](WeakNets/EveryKLower/Proof.lean) |
| lower bounds for $10 \le k \le 20$ | Theorem 6 | [TenToTwentyLower](WeakNets/TenToTwentyLower/Statement.lean) | [proof](WeakNets/TenToTwentyLower/Proof.lean) |
| $\varepsilon_k \ge 4/(k+5)$ for $k \ge 22$ | Theorem 7 | [LargeKLower](WeakNets/LargeKLower/Statement.lean) | [proof](WeakNets/LargeKLower/Proof.lean) |
| three candidates suffice for a Condorcet-winning set | Corollary 12.1 | [Condorcet](WeakNets/Condorcet/Statement.lean) | [proof](WeakNets/Condorcet/Proof.lean) |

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

* `FourUpper` states that some ratio below $10/21$ works for four points, and `FiveUpper` that some ratio
  below $7/15$ works for five. The proofs supply $7/15$ and $4/9$.
* The strict inequality $\varepsilon_k > 4/(k+5)$ of the paper, the bounds in Section 11 and the corollary on
  the discrete Voronoi game are not formalized.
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

The directory [`certificates`](certificates) contains the integer certificates of the paper and a Python program
that checks them without Lean. It uses only the standard library.

```sh
cd certificates && python3 check_certificates.py
```

## Credits and license

The upper bound for three points adapts the method of Dohyeon Lee
([arXiv:2612.11695](https://arxiv.org/abs/2612.11695)). The election proof uses the reduction of Gabriel de
Azevedo and Ulysse Hennebelle ([arXiv:2608.27653](https://arxiv.org/abs/2608.27653)). The grid constructions for
large $k$ go back to Boris Bukh, Jiří Matoušek and Gabriel Nivasch
([arXiv:0812.5039](https://arxiv.org/abs/0812.5039)).

The proofs were found and written in Lean by GPT-6.3 Astra (OpenAI) and Claude Opus 5.6 (Anthropic).

Copyright 2026 Wenkun He. Licensed under the [Apache License 2.0](LICENSE).
