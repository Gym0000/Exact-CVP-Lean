# Breaking the $2^n$ Barrier for the Closest Vector Problem: Lean 4 formalization

This repository contains a Lean 4 (`v4.36.0`) formalization of Theorem 1.2 of

> Yiming Gao and Honggang Hu, *Breaking the $2^n$ Barrier for the Closest Vector Problem* (2026).

The formalization constructs a concrete program on a randomized machine from any two programs for
exact SVP and Zero-Weight Triangle, and proves its time, space and success bounds without
assumptions beyond Lean's three standard axioms.

## What is proved

| Paper theorem | Formal statement | Proof | Axiom check |
|---|---|---|---|
| Theorem 1.2 (Transfer) | [`Spec.Theorem12`](src/ReleaseSpec.lean#L116) | [`CVPRelease.theorem12`](src/ReleaseTheorem12.lean#L50) | [`Theorem12Client.lean`](src/Theorem12Client.lean#L64) |

In words, let $\rho < 1$ and $\delta > 0$, and suppose we have two randomized programs on the
log-cost RAM:

* **Exact Euclidean SVP ([`Spec.ExactSVP`](src/ReleaseSpec.lean#L84)):** given a rational matrix
  $B \in \mathbb{Q}^{m \times n}$ of rank $n \ge 1$ with linearly independent columns and bit
  length $b_{\mathrm{in}}$, every run uses at most $2^{\rho n + o(n)}\mathrm{poly}(b_{\mathrm{in}})$
  time and space, and finds a nonzero $z \in \mathbb{Z}^n$ minimizing $\|Bz\|_2$ with probability at
  least $2/3$.
* **Zero-Weight Triangle ([`Spec.Triangle`](src/ReleaseSpec.lean#L92)):** given $N \ge 2$ and three
  $N \times N$ integer matrices $A, B, C$ with entries in $[-N^{11}, N^{11}]$, every run uses at
  most $O(N^{3-\delta})$ time and space, and decides whether $A_{ij} + B_{jk} + C_{ik} = 0$ for some
  $i, j, k$ with probability at least $2/3$.

Then there is a randomized program solving **Exact Euclidean CVP
([`Spec.ExactCVP`](src/ReleaseSpec.lean#L101))** with exponent
$\tau \le 1 - 5 \cdot 10^{-16}\min\{1, 1-\rho, \delta\} < 1$
([`CheckCVP12.quantitative`](src/Theorem12Client.lean#L54)): on any rational matrix
$B \in \mathbb{Q}^{m \times n}$ with linearly independent columns and any target
$t \in \mathbb{Q}^m$, every run halts within $2^{\tau n + o(n)}\mathrm{poly}(b_{\mathrm{in}})$ time
and space, and returns $z \in \mathbb{Z}^n$ minimizing $\|Bz - t\|_2$ with probability at least
$2/3$.

The program builder uses no axioms; the theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. Theorem 1.1 is deduced in the paper by instantiating the two hypotheses.

## Machine model

All three specifications use the **randomized log-cost RAM**
(`vendor/linfty/FastersvpLean/CostModel/RAM.lean`):

* Memory is a finitely supported map $M \colon \mathbb{N} \to \mathbb{Z}$, and programs are finite
  instruction lists (with a fair random-bit instruction), not uncharged Lean functions.
* An instruction costs $1$ plus the bit lengths of its addresses and operands; multiplication,
  division and remainder cost $(\ell(x)+1)(\ell(y)+1)$, where $\ell$ denotes bit length.
* Space is the peak over the run of $\sum_{a \in \mathrm{supp}(M)} (\ell(a) + \ell(M(a)) + 1)$,
  including input and output buffers.

## Differences from the paper

* **Machine model.** The paper uses a word RAM with $O(n + \log(2 + b_{\mathrm{in}}))$-bit words;
  here costs are counted directly on the log-cost integer RAM.
* **Preprocessing from SVP.** In the paper's proof of Theorem 1.2, centered Gaussian sampling is
  reduced to SVP via Stephens-Davidowitz's reduction. Here the short-vector movement net is built
  directly from random prime-index sublattice queries to the SVP program
  (`src/ExactCVP/NetIsolation.lean`).
* **Input/output conventions.** `ExactSVP` and `ExactCVP` output integer basis coefficients
  $z \in \mathbb{Z}^n$ rather than the rational coordinates of $Bz \in \mathbb{Q}^m$ (equivalent up
  to polynomial time when $B$ has full column rank), and `Triangle` fixes the concrete weight bound
  $|w| \le N^{11}$ used by the reduction.

## Building

We recommend **64 GB of RAM** (Lean `v4.36.0` and Mathlib `v4.36.0` are pinned in
[`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)):

```sh
lake exe cache get       # prebuilt Mathlib
bash scripts/verify.sh   # builds the proof and checks #print axioms
```

With prebuilt Mathlib, a clean build takes about 25 minutes on a multi-core machine.

## Repository layout

| Path | Contents |
|---|---|
| [`src/ReleaseSpec.lean`](src/ReleaseSpec.lean) | Specifications of exact SVP, Zero-Weight Triangle and exact CVP |
| [`src/ReleaseTheorem12.lean`](src/ReleaseTheorem12.lean) | Proof of Theorem 1.2 (`CVPRelease.theorem12`) |
| [`src/Theorem12Client.lean`](src/Theorem12Client.lean) | Unfolded statement check and `#print axioms` |
| `src/ExactCVP/`, `src/GDD/`, ... | Reduction proofs and RAM implementations |
| `vendor/` | Machine model, rational linear algebra, LLL and RAM library |

The tree is the dependency cone of Theorem 1.2 (5,169 files, about 682,000 lines of Lean).

## Notes

The formalization was developed with substantial AI assistance. Lean's kernel checks all proofs.

## License

Released under the [Apache License 2.0](LICENSE). Third-party and upstream Apache-2.0 attributions
are listed in [NOTICE.md](NOTICE.md).
