# Fractional clique decompositions of dense partite graphs in Lean 4

Author and maintainer of the formalization: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0
(see `LICENSE`).

A Lean 4 / Mathlib formalization of the main theorem of

> R. Montgomery, *Fractional clique decompositions of dense partite graphs*, arXiv:1603.01039
> (3 March 2016); Combinatorics, Probability and Computing 26 (2017), 911–943.

The formalization is by a different author than the article and has not been reviewed by its
author.

An `r`-partite graph is a simple graph `G` on a finite type `V` together with `part : V → Fin r`
such that adjacent vertices lie in different parts; it is balanced with parts of size `n` when
every part has `n` vertices. `G` is `K_r`-divisible when every vertex has as many neighbours in
each of the other parts. A fractional `K_r`-decomposition assigns nonnegative weights to the
`r`-cliques so that the cliques through each edge have total weight one.

| Lean (namespace `Montgomery2016`) | Statement |
|---|---|
| `theorem_1_1` | For `r ≥ 3`, every balanced `K_r`-divisible `r`-partite graph with parts of size `n` in which every vertex has at least `(1 − 1/(10⁶r³))n` neighbours in every other part has a fractional `K_r`-decomposition (Theorem 1.1). |
| `fracCliqueDecomp_of_minDegree` | For `r ≥ 3`, every graph on `n` vertices with minimum degree at least `(1 − 1/(10⁶r³))n` has a fractional `K_r`-decomposition (the non-partite consequence noted in the introduction, through the `r`-fold blow-up). |

Theorem 1.2 of the article (integral `K_r`-decompositions of `K_r`-divisible partite graphs) is not
formalized: it combines Theorem 1.1 with the fractional-to-exact transfer of Barber, Kühn, Lo,
Osthus and Taylor for partite graphs.

## Files

- [`MontgomeryChallenge.lean`](MontgomeryChallenge.lean): the definitions and the two statements;
  it imports only Mathlib.
- [`MontgomerySolution.lean`](MontgomerySolution.lean): the same definitions, copied verbatim, and
  a proof of each statement from the library.
- [`Montgomery/`](Montgomery): the library (namespace `Montgomery`).
- [`comparator.json`](comparator.json), [`MATHLIB_DEFINITIONS.md`](MATHLIB_DEFINITIONS.md),
  [`formalization.yaml`](formalization.yaml).

## How the proof is organized

Weightings of the cliques are functions `ψ : Finset V → ℝ`; the weight they put on a pair of
vertices (`load`), on a vertex (`vload`) and in total (`total`) are linear in `ψ`.

| Module | Content |
|---|---|
| `Basic`, `Counting` | The partite setting; Proposition 3.2 (`k_I / n ≤ k_{I∖{i}} ≤ (1 + 2δr) k_I / n`) and Lemma 3.3 (every edge lies in `(1 ± 9δr) k/n²` cliques), through a bijection between the cliques containing a fixed clique and the cliques of its common neighbourhood. |
| `Gadgets` | Lemmas 4.2 and 4.3: the two zero-sum gadgets, as averages of explicit combinations of clique indicators; their loads are identities between polynomials in membership indicators. |
| `Split` | Lemma 4.4 with the absolute identity (5.1), by induction on the number of nonzero corrections. |
| `Move`, `MoveAll` | Lemma 5.2 (moving the corrections at one vertex into a neighbour-rich set) and Lemma 5.3 (moving all corrections into a set, Claims 5.4 and 5.5). |
| `Clique` | Lemma 5.6: Lemma 5.3 in `G` and then in the induced subgraph `G[U]` (on the subtype of `U`), which moves the corrections onto the edges of a fixed clique, where they cancel. |
| `Main` | Theorem 1.1: the uniform weight `n²/k` when `n < 10⁶r³` (the graph is complete `r`-partite), otherwise the average over all cliques of the weightings of Lemma 5.6. |
| `BlowUp` | The non-partite consequence, through the `r`-fold blow-up `G × Fin r`. |

Two points differ from the article.

- **Lemma 4.2.** The family `ℋ` of the first gadget is required to avoid the vertices `u_i`. The
  article's count tacitly assumes it: if some `a_i` equals `u_i`, a clique of the construction can
  contain two of the `u_i` and the stated bounds fail. The extra condition removes at most one
  vertex per part and the bound `|ℋ| ≥ k/(2n)` still holds.
- **Final averaging.** The overlap counts are bounded through the pairs of `K'` (`∑_K C(|K ∩ K'|,
  2)`) instead of the article's three separate cases; the total change of a clique is at most
  `31000 n²r²/k`, below the available `4n²/5 · 10⁵r²/k`.

## Building

```bash
lake exe cache get
lake build
```

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3` (`c55e6e786f49471c72fbddbec5415808896aec1e`).
