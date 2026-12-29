# Erdős Problem #1182 — BEFRS (1980) Linear Lower Bound on Triangle-Good Graphs (Lean 4)

A complete, self-contained Lean 4 formalization of the Burr–Erdős–Faudree–Rousseau–Schelp (1980) linear lower bound for Erdős Problem #1182:

```lean
theorem Erdos1182.erdos_1182.variants.befrs_lower {n : ℕ} (hn : 4 ≤ n) :
    n + (2 * n + 1) / 15 ≤ Erdos1182.F n
```

## Exact Theorem Scope

- **Quantifiers & domain**: Universally quantified over all natural numbers `n ≥ 4`.
- **Target quantity**: `Erdos1182.F n` is the supremum of edge counts `e` such that every connected simple graph `G` on `Fin n` with at most `e` edges is *triangle-good* (`R(K_3, G) = 2n - 1`).
- **What is proved**: The unconditional lower bound `n + ⌊(2n + 1) / 15⌋ ≤ F(n)` for every `n ≥ 4` (natural-number division `(2 * n + 1) / 15`).
- **What is NOT claimed**: This formalization proves only the linear lower bound of Burr–Erdős–Faudree–Rousseau–Schelp (1980, Theorem 1(a)). It does not prove the upper bound or the open asymptotic conjecture on `F(n)` from Erdős Problem #1182.
- **Upstream statement**: Matches `Erdos1182.erdos_1182.variants.befrs_lower` in [`FormalConjectures/ErdosProblems/1182.lean`](https://github.com/google-deepmind/formal-conjectures/blob/01fdb69ae97b3672491f085c4d5196f2cfd5047f/FormalConjectures/ErdosProblems/1182.lean) (pinned at commit `01fdb69ae97b3672491f085c4d5196f2cfd5047f`) with `pp.all` 0-diff.

## Mathematical Proof Overview

The proof in `Solution.lean` formalizes Theorem 1(a) and Lemmas 1.1–1.4 of Burr, Erdős, Faudree, Rousseau, and Schelp (1980):

1. **Lower bound `2n - 1 ≤ R(K_3, G)`** (`two_mul_sub_one_le_graphRamsey`): For any connected graph `G` on `n ≥ 1` vertices and any `m < 2n - 1`, coloring the complete bipartite graph $K_{n-1,\, m-(n-1)}$ red yields a triangle-free red graph whose blue complement consists of two disjoint cliques of size `< n`, neither of which can contain a connected `n`-vertex graph.
2. **Vertex-addition reduction (BEFRS80 Lemma 1.1)** (`hasRamsey_of_delete_vertex`): If $R(K_3, H - x_0) \le N$ and $(\deg_H(x_0) + 1)(|V(H)| - 1) + 1 \le N$, then $R(K_3, H) \le N$.
3. **Linear-in-edges Ramsey bound (BEFRS80 Lemma 1.2)** (`hasRamsey_of_add_two_mul_edges`): $R(K_3, H) \le |V(H)| + 2|E(H)|$ by induction on $|V(H)|$, deleting a minimum-degree vertex and applying Lemma 1.1.
4. **Adjacent degree-2 reduction (BEFRS80 Lemma 1.3(b))** (`hasRamsey_of_adj_deg_two`): A unified argument handling both a suspended path of length 3 ($u - v_1 - v_2 - w$ with $u \ne w$) and an attached triangle ($u = w$) when $|V(H)| \ge 4$ and $2|V(H)| - 1 \le N$.
5. **Sparse degree-counting bound (BEFRS80 Lemma 1.4)** (`card_le_five_mul_excess`): If $\delta(H) \ge 2$ and no two degree-2 vertices are adjacent, then $|V(H)| \le 5(|E(H)| - |V(H)|)$.
6. **Main induction (BEFRS80 Theorem 1(a))** (`hasRamsey_of_connected_sparse`): By strong induction on $p = |V(H)| \le n$ with $N = 2n - 1$ and $k_0 = \lfloor(2n + 1)/15\rfloor$, handling $p \le 3$ via $R(K_3, K_3) = 6$, stripping degree-1 vertices (Lemma 1.1), contracting adjacent degree-2 pairs (Lemma 1.3(b)), and splitting the remaining $\delta \ge 2$ case at $p < 4k$ (Lemma 1.2 directly) vs. $p \ge 4k$ (applying Lemma 1.2 after deleting the independent set $T$ of degree-2 vertices, then restoring $T$ via Lemma 1.1).

## Repository Structure & Verification

- `Solution.lean` — Complete, self-contained proof with **0 `sorry`**, **0 warnings**, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` — Palomar Comparator statement stub preserving the exact upstream declaration (`sorry` placeholder retained intentionally for comparator `pp.all` signature verification).
- `formalization.yaml` — Palomar registry metadata with verified bibliographic references and pinned upstream commit SHA.

To verify locally (Lean toolchain `leanprover/lean4:v4.36.0`, Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```bash
lake build Challenge
lake build Solution
```

## References

- **Primary mathematical proof**: S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau, and R. H. Schelp, *An extremal problem in generalized Ramsey theory*, Ars Combinatoria **10** (1980), 193–203. [PDF](https://www.renyi.hu/~p_erdos/1980-04.pdf)
- **Original problem formulation**: P. Erdős, *Problems and results in combinatorial analysis and combinatorial number theory*, Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and Computing (1978), p. 33. [PDF](https://www.renyi.hu/~p_erdos/1978-36.pdf)
- **Problem catalog**: [Erdős Problems #1182](https://www.erdosproblems.com/1182)
- **Upstream formal statement**: [google-deepmind/formal-conjectures `1182.lean`](https://github.com/google-deepmind/formal-conjectures/blob/01fdb69ae97b3672491f085c4d5196f2cfd5047f/FormalConjectures/ErdosProblems/1182.lean)

## Attribution

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## License

Apache-2.0
