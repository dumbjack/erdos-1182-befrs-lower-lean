module

public import Mathlib

/-!
Upstream:
- https://github.com/google-deepmind/formal-conjectures/blob/01fdb69ae97b3672491f085c4d5196f2cfd5047f/FormalConjectures/ErdosProblems/1182.lean
- https://github.com/google-deepmind/formal-conjectures/blob/01fdb69ae97b3672491f085c4d5196f2cfd5047f/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos1182

/-- A graph `G` on `n` vertices is *$3$-good* (in the sense of [BEFRS80], where a connected graph
is called $m$-good if $R(K_m,G)=(m-1)(n-1)+1$, here with $m=3$) if $R(K_3,G)=2n-1$, where $K_3$ is
`(⊤ : SimpleGraph (Fin 3))`. -/
def IsTriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 2 * n - 1

/-- $F(n)$: the largest $q \le \binom{n}{2}$ such that every connected graph on $n$ vertices with at
most $q$ edges is $3$-good (this is $f(n)$ in [BEFRS80]). -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}

/--
Burr, Erdős, Faudree, Rousseau and Schelp [BEFRS80, Theorem 1(a)] proved
$$\frac{17n+1}{15}\leq F(n),$$
the lower bound for all $n\geq 4$.

We state the integer-part version $n+\lfloor (2n+1)/15\rfloor\le F(n)$, which is what the proof
gives (the number $k$ of extra edges there is an integer with $0\le k\le (2n+1)/15$) and which
follows from the printed bound because $n+\lfloor (2n+1)/15\rfloor\leq(17n+1)/15$.
-/
theorem erdos_1182.variants.befrs_lower {n : ℕ} (hn : 4 ≤ n) :
    n + (2 * n + 1) / 15 ≤ F n := by
  sorry

end Erdos1182
