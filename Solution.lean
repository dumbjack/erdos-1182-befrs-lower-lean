module

public import Mathlib

/-!
# Erdős Problem 1182: Burr–Erdős–Faudree–Rousseau–Schelp Lower Bound

Formalization of Burr, Erdős, Faudree, Rousseau, and Schelp (1980, Theorem 1(a)):
for every `n ≥ 4`, every connected graph on `n` vertices with at most
`n + ⌊(2n + 1) / 15⌋` edges is 3-good (`R(K_3, G) = 2n - 1`), so
`n + (2 * n + 1) / 15 ≤ F n`.

Upstream statement:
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

section Proof

open scoped Classical

private lemma adj_symm {V : Type*} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) : G.Adj b a :=
  G.symm.symm a b h

private lemma adj_irrefl {V : Type*} {G : SimpleGraph V} (a : V) : ¬ G.Adj a a :=
  G.loopless.irrefl a

private lemma nonempty_embedding_of_card_le {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) : Nonempty (α ↪ β) :=
  ⟨((Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb h)).trans
    (Fintype.equivFin β).symm.toEmbedding⟩

private lemma card_sdiff_subset {α : Type*} {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private lemma card_subtype_ne {α : Type*} [Fintype α] (x₀ : α) :
    Fintype.card {v : α // v ≠ x₀} = Fintype.card α - 1 := by
  have heq : Fintype.card {v : α // v ≠ x₀} = (Finset.univ.erase x₀).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
        invFun := fun v => ⟨v.1, Finset.ne_of_mem_erase v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]

private lemma sum_card_neighborFinset {α : Type*} [Fintype α] (H : SimpleGraph α) :
    ∑ v : α, (H.neighborFinset v).card = 2 * H.edgeFinset.card := by
  have h := H.sum_degrees_eq_twice_card_edges
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using h

/-- Every red/blue 2-coloring of `K_N` has either a red `K_3` or a blue copy of `H`. -/
private def HasRamsey {α : Type*} (N : ℕ) (H : SimpleGraph α) : Prop :=
  ∀ (R : SimpleGraph (Fin N)),
    (⊤ : SimpleGraph (Fin 3)).IsContained R ∨ H.IsContained Rᶜ

/-- `R` contains no copy of `K_3` iff it has no triangle `(a, b, c)`. -/
private lemma no_triangle_of_not_K3 {N : ℕ} {R : SimpleGraph (Fin N)}
    (hR : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained R) :
    ∀ a b c : Fin N, R.Adj a b → R.Adj b c → ¬ R.Adj a c := by
  intro a b c hab hbc hac
  apply hR
  refine ⟨⟨⟨![a, b, c], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.adj_comm]
  · intro i j hij
    have hab' : a ≠ b := R.ne_of_adj hab
    have hbc' : b ≠ c := R.ne_of_adj hbc
    have hac' : a ≠ c := R.ne_of_adj hac
    fin_cases i <;> fin_cases j <;> simp_all

/-- Any blue clique (independent set in `R`) of size `≥ |α|` contains a copy of `H`. -/
private lemma copy_of_blue_clique {α : Type*} [Fintype α] {N : ℕ}
    {R : SimpleGraph (Fin N)} (H : SimpleGraph α) (S : Finset (Fin N))
    (hcard : Fintype.card α ≤ S.card)
    (hblue : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R.Adj u v) :
    H.IsContained Rᶜ := by
  obtain ⟨e⟩ := nonempty_embedding_of_card_le (α := α) (β := {x : Fin N // x ∈ S})
    (by rw [Fintype.card_coe]; exact hcard)
  refine ⟨⟨⟨fun v => (e v).1, ?_⟩, ?_⟩⟩
  · intro u v huv
    rw [SimpleGraph.compl_adj]
    have hne : (e u).1 ≠ (e v).1 := fun h => H.ne_of_adj huv (e.injective (Subtype.ext h))
    exact ⟨hne, hblue _ (e u).2 _ (e v).2 hne⟩
  · intro u v huv
    exact e.injective (Subtype.ext huv)

/-- A blue clique `S` of size `≥ |α| - 1` plus an external vertex `y₀ ∉ S` blue-adjacent to
at least `deg_H(x₀)` vertices of `S` contains a blue copy of `H`. -/
private lemma copy_of_blue_clique_plus_one {α : Type*} [Fintype α] {N : ℕ}
    {R : SimpleGraph (Fin N)} (H : SimpleGraph α) (x₀ : α)
    (S : Finset (Fin N)) (y₀ : Fin N) (hy₀ : y₀ ∉ S)
    (hcard : Fintype.card α - 1 ≤ S.card)
    (hblue : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R.Adj u v)
    (hdeg : (H.neighborFinset x₀).card ≤ (S.filter (fun z => ¬ R.Adj y₀ z)).card) :
    H.IsContained Rᶜ := by
  set N₀ : Finset α := H.neighborFinset x₀
  set T : Finset (Fin N) := S.filter (fun z => ¬ R.Adj y₀ z)
  have hTsub : T ⊆ S := Finset.filter_subset _ _
  obtain ⟨e₁⟩ := nonempty_embedding_of_card_le
    (α := {v : α // v ∈ N₀}) (β := {z : Fin N // z ∈ T})
    (by rw [Fintype.card_coe, Fintype.card_coe]; exact hdeg)
  set img₁ : Finset (Fin N) := Finset.univ.image (fun v : {v : α // v ∈ N₀} => (e₁ v).1)
  have himg₁_sub : img₁ ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, -, rfl⟩
    exact hTsub (e₁ v).2
  have himg₁_card : img₁.card = N₀.card := by
    dsimp only [img₁]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact e₁.injective (Subtype.ext hab)
  set RestV : Finset α := (Finset.univ.erase x₀) \ N₀
  have hN₀_sub : N₀ ⊆ Finset.univ.erase x₀ := by
    intro v hv
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ v⟩
    intro h
    subst h
    exact adj_irrefl v ((SimpleGraph.mem_neighborFinset H v v).mp hv)
  have hRestV_card : RestV.card = Fintype.card α - 1 - N₀.card := by
    dsimp only [RestV]
    rw [card_sdiff_subset hN₀_sub, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
  set RestS : Finset (Fin N) := S \ img₁
  have hRestS_card : RestS.card = S.card - N₀.card := by
    dsimp only [RestS]
    rw [← himg₁_card]
    convert card_sdiff_subset himg₁_sub
  obtain ⟨e₂⟩ := nonempty_embedding_of_card_le
    (α := {v : α // v ∈ RestV}) (β := {z : Fin N // z ∈ RestS})
    (by rw [Fintype.card_coe, Fintype.card_coe, hRestV_card, hRestS_card]; omega)
  let f : α → Fin N := fun v =>
    if hv0 : v = x₀ then y₀
    else if hv1 : v ∈ N₀ then (e₁ ⟨v, hv1⟩).1
    else (e₂ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ v⟩, hv1⟩⟩).1
  have hf_mem_S : ∀ v, v ≠ x₀ → f v ∈ S := by
    intro v hv0
    dsimp [f]
    rw [dite_eq_right hv0]
    split_ifs with hv1
    · exact hTsub (e₁ ⟨v, hv1⟩).2
    · exact (Finset.mem_sdiff.mp (e₂ _).2).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha0 : a = x₀ <;> by_cases hb0 : b = x₀
    · exact ha0.trans hb0.symm
    · exfalso
      have hfa : f a = y₀ := by simp [f, ha0]
      rw [hfa] at hab
      exact hy₀ (hab ▸ hf_mem_S b hb0)
    · exfalso
      have hfb : f b = y₀ := by simp [f, hb0]
      rw [hfb] at hab
      exact hy₀ (hab.symm ▸ hf_mem_S a ha0)
    · dsimp [f] at hab
      rw [dite_eq_right ha0, dite_eq_right hb0] at hab
      by_cases ha1 : a ∈ N₀ <;> by_cases hb1 : b ∈ N₀
      · rw [dite_eq_left ha1, dite_eq_left hb1] at hab
        have h := e₁.injective (Subtype.ext hab)
        exact congrArg Subtype.val h
      · exfalso
        rw [dite_eq_left ha1, dite_eq_right hb1] at hab
        have hmem : (e₂ ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩, hb1⟩⟩).1 ∈ RestS :=
          (e₂ _).2
        rw [← hab] at hmem
        have himg : (e₁ ⟨a, ha1⟩).1 ∈ img₁ :=
          Finset.mem_image.mpr ⟨⟨a, ha1⟩, Finset.mem_univ _, rfl⟩
        exact (Finset.mem_sdiff.mp hmem).2 himg
      · exfalso
        rw [dite_eq_right ha1, dite_eq_left hb1] at hab
        have hmem : (e₂ ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩, ha1⟩⟩).1 ∈ RestS :=
          (e₂ _).2
        rw [hab] at hmem
        have himg : (e₁ ⟨b, hb1⟩).1 ∈ img₁ :=
          Finset.mem_image.mpr ⟨⟨b, hb1⟩, Finset.mem_univ _, rfl⟩
        exact (Finset.mem_sdiff.mp hmem).2 himg
      · rw [dite_eq_right ha1, dite_eq_right hb1] at hab
        have h := e₂.injective (Subtype.ext hab)
        exact congrArg Subtype.val h
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rw [SimpleGraph.compl_adj]
  have hne : f a ≠ f b := fun h => H.ne_of_adj hab (hf_inj h)
  refine ⟨hne, ?_⟩
  by_cases ha0 : a = x₀
  · subst ha0
    have hb1 : b ∈ N₀ := (SimpleGraph.mem_neighborFinset H a b).mpr hab
    have hfa : f a = y₀ := by simp [f]
    have hfb : f b = (e₁ ⟨b, hb1⟩).1 := by
      dsimp [f]
      rw [dite_eq_right (H.ne_of_adj hab).symm, dite_eq_left hb1]
    rw [hfa, hfb]
    exact (Finset.mem_filter.mp (e₁ ⟨b, hb1⟩).2).2
  · by_cases hb0 : b = x₀
    · subst hb0
      have ha1 : a ∈ N₀ := (SimpleGraph.mem_neighborFinset H b a).mpr (adj_symm hab)
      have hfb : f b = y₀ := by simp [f]
      have hfa : f a = (e₁ ⟨a, ha1⟩).1 := by
        dsimp [f]
        rw [dite_eq_right ha0, dite_eq_left ha1]
      rw [hfa, hfb]
      intro hradj
      exact (Finset.mem_filter.mp (e₁ ⟨a, ha1⟩).2).2 (adj_symm hradj)
    · exact hblue _ (hf_mem_S a ha0) _ (hf_mem_S b hb0) hne

/-- In a `K_3`-free graph `R`, the red neighborhood of any vertex is a blue clique. -/
private lemma copy_of_large_red_deg {α : Type*} [Fintype α] {N : ℕ}
    {R : SimpleGraph (Fin N)} (hR : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained R)
    (H : SimpleGraph α) (v : Fin N) (S : Finset (Fin N))
    (hS : ∀ u ∈ S, R.Adj v u) (hcard : Fintype.card α ≤ S.card) :
    H.IsContained Rᶜ := by
  apply copy_of_blue_clique H S hcard
  intro u hu w hw _
  exact no_triangle_of_not_K3 hR u v w (adj_symm (hS u hu)) (hS w hw)

/-- Monotonicity of `HasRamsey` under graph containment. -/
private lemma hasRamsey_of_isContained {α β : Type*} {N : ℕ}
    {H₁ : SimpleGraph α} {H₂ : SimpleGraph β}
    (hsub : H₁.IsContained H₂) (h2 : HasRamsey N H₂) :
    HasRamsey N H₁ := by
  intro R
  rcases h2 R with hK3 | hH2
  · exact Or.inl hK3
  · obtain ⟨c₁⟩ := hsub
    obtain ⟨c₂⟩ := hH2
    exact Or.inr ⟨c₂.comp c₁⟩

/-- **BEFRS80 Lemma 1.1**: If `x₀` has degree `d` in `H` (order `p`), `H - x₀` satisfies
`K_N → (K_3, H - x₀)`, and `(d + 1) * (p - 1) + 1 ≤ N`, then `K_N → (K_3, H)`. -/
private lemma hasRamsey_of_delete_vertex {α : Type*} [Fintype α] {N : ℕ}
    (H : SimpleGraph α) (x₀ : α)
    (hN : ((H.neighborFinset x₀).card + 1) * (Fintype.card α - 1) + 1 ≤ N)
    (hsub : HasRamsey N (H.induce {v : α | v ≠ x₀})) :
    HasRamsey N H := by
  intro R
  by_cases hK3 : (⊤ : SimpleGraph (Fin 3)).IsContained R
  · exact Or.inl hK3
  · right
    rcases hsub R with hK3' | hcont
    · exact absurd hK3' hK3
    obtain ⟨σ⟩ := hcont
    set img : Finset (Fin N) := Finset.univ.image (fun v : {v : α // v ≠ x₀} => σ v)
    have himg_card : img.card = Fintype.card α - 1 := by
      dsimp only [img]
      have h1 : (Finset.univ.image (fun v : {v : α // v ≠ x₀} => σ v)).card =
          (Finset.univ : Finset {v : α // v ≠ x₀}).card := by
        convert Finset.card_image_of_injective Finset.univ (fun a b h => σ.injective h)
      rw [h1, Finset.card_univ, card_subtype_ne]
    set Y : Finset (Fin N) := Finset.univ \ img
    have hY_card : Y.card = N - (Fintype.card α - 1) := by
      dsimp only [Y]
      have h1 : (Finset.univ \ img).card = (Finset.univ : Finset (Fin N)).card - img.card := by
        convert card_sdiff_subset (Finset.subset_univ img)
      rw [h1, Finset.card_univ, Fintype.card_fin, himg_card]
    set N₀ : Finset α := H.neighborFinset x₀
    by_cases hex : ∃ y ∈ Y, ∀ u ∈ N₀, ∀ (hu : u ≠ x₀), ¬ R.Adj (σ ⟨u, hu⟩) y
    · obtain ⟨y, hyY, hyBlue⟩ := hex
      have hy_not_img : y ∉ img := (Finset.mem_sdiff.mp hyY).2
      let f : α → Fin N := fun v => if hv : v = x₀ then y else σ ⟨v, hv⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        by_cases ha : a = x₀ <;> by_cases hb : b = x₀
        · exact ha.trans hb.symm
        · exfalso
          have : y = σ ⟨b, hb⟩ := by simpa [f, ha, hb] using hab
          exact hy_not_img (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, this.symm⟩)
        · exfalso
          have : σ ⟨a, ha⟩ = y := by simpa [f, ha, hb] using hab
          exact hy_not_img (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, this⟩)
        · have : σ ⟨a, ha⟩ = σ ⟨b, hb⟩ := by simpa [f, ha, hb] using hab
          exact congrArg Subtype.val (σ.injective this)
      refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
      intro a b hab
      by_cases ha : a = x₀
      · subst ha
        have hb : b ≠ a := (H.ne_of_adj hab).symm
        have hfa : f a = y := by simp [f]
        have hfb : f b = σ ⟨b, hb⟩ := by simp [f, hb]
        rw [SimpleGraph.compl_adj, hfa, hfb]
        refine ⟨fun h => hy_not_img (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, h.symm⟩), ?_⟩
        intro hradj
        exact hyBlue b ((SimpleGraph.mem_neighborFinset H a b).mpr hab) hb (adj_symm hradj)
      · by_cases hb : b = x₀
        · subst hb
          have hfa : f a = σ ⟨a, ha⟩ := by simp [f, ha]
          have hfb : f b = y := by simp [f]
          rw [SimpleGraph.compl_adj, hfa, hfb]
          refine ⟨fun h => hy_not_img (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, h⟩), ?_⟩
          exact hyBlue a ((SimpleGraph.mem_neighborFinset H b a).mpr (adj_symm hab)) ha
        · have hfa : f a = σ ⟨a, ha⟩ := by simp [f, ha]
          have hfb : f b = σ ⟨b, hb⟩ := by simp [f, hb]
          rw [hfa, hfb]
          exact σ.toHom.map_rel (show (H.induce {v : α | v ≠ x₀}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
    · push Not at hex
      have hcov : Y ⊆ N₀.biUnion (fun u =>
          if hu : u ≠ x₀ then Y.filter (fun y => R.Adj (σ ⟨u, hu⟩) y) else ∅) := by
        intro y hy
        obtain ⟨u, huN₀, huNe, hradj⟩ := hex y hy
        rw [Finset.mem_biUnion]
        refine ⟨u, huN₀, ?_⟩
        rw [dite_eq_left huNe]
        exact Finset.mem_filter.mpr ⟨hy, hradj⟩
      by_contra hnot
      have hsmall : ∀ u ∈ N₀,
          (if hu : u ≠ x₀ then Y.filter (fun y => R.Adj (σ ⟨u, hu⟩) y) else ∅).card
            ≤ Fintype.card α - 1 := by
        intro u _
        split_ifs with hu
        · by_contra hbig
          push Not at hbig
          have hge : Fintype.card α ≤ (Y.filter (fun y => R.Adj (σ ⟨u, hu⟩) y)).card := by
            have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₀⟩
            omega
          exact hnot (copy_of_large_red_deg hK3 H (σ ⟨u, hu⟩) _
            (fun y hy => (Finset.mem_filter.mp hy).2) hge)
        · simp
      have hle : Y.card ≤ N₀.card * (Fintype.card α - 1) := by
        calc Y.card
            ≤ (N₀.biUnion (fun u =>
                if hu : u ≠ x₀ then Y.filter (fun y => R.Adj (σ ⟨u, hu⟩) y) else ∅)).card :=
              Finset.card_le_card hcov
          _ ≤ ∑ u ∈ N₀,
                (if hu : u ≠ x₀ then Y.filter (fun y => R.Adj (σ ⟨u, hu⟩) y) else ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ N₀, (Fintype.card α - 1) := Finset.sum_le_sum hsmall
          _ = N₀.card * (Fintype.card α - 1) := by simp
      have hN' : N₀.card * (Fintype.card α - 1) + (Fintype.card α - 1) + 1 ≤ N := by
        simpa [N₀, add_mul, one_mul, add_assoc] using hN
      omega

/-- Deleting a vertex `x₀` removes `deg_H(x₀)` edges from `H`. -/
private lemma card_edgeFinset_induce_ne {α : Type*} [Fintype α]
    (H : SimpleGraph α) (x₀ : α) :
    (H.induce {v : α | v ≠ x₀}).edgeFinset.card + (H.neighborFinset x₀).card =
      H.edgeFinset.card := by
  let S : Finset (Sym2 α) := H.edgeFinset.filter (fun e => x₀ ∉ e)
  let I : Finset (Sym2 α) := H.edgeFinset.filter (fun e => x₀ ∈ e)
  have hpart : S.card + I.card = H.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [S, I, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro e heS heI
      exact (Finset.mem_filter.mp heS).2 (Finset.mem_filter.mp heI).2
  have hS : S.card = (H.induce {v : α | v ≠ x₀}).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨?_, ?_⟩
      · induction e using Sym2.ind with
        | _ a b => exact he
      · induction e using Sym2.ind with
        | _ a b =>
          intro hmem
          rw [Sym2.mem_map] at hmem
          rcases hmem with ⟨c, -, hc⟩
          exact c.2 hc
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hnot⟩
      rw [SimpleGraph.mem_edgeFinset] at heH
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hnot
        refine ⟨s(⟨a, Ne.symm hnot.1⟩, ⟨b, Ne.symm hnot.2⟩), ?_, by simp⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact heH
  have hI : I.card = (H.neighborFinset x₀).card := by
    symm
    refine Finset.card_bij (fun u _ => s(x₀, u)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨(SimpleGraph.mem_neighborFinset H x₀ u).mp hu, Sym2.mem_mk_left x₀ u⟩
    · intro u₁ _ u₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hmem⟩
      rw [SimpleGraph.mem_edgeFinset] at heH
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨b, (SimpleGraph.mem_neighborFinset H x₀ b).mpr heH, rfl⟩
        · exact ⟨a, (SimpleGraph.mem_neighborFinset H x₀ a).mpr (adj_symm heH), Sym2.eq_swap⟩
  rw [← hS, ← hI, hpart]

/-- **BEFRS80 Lemma 1.2**: Every graph `H` with `p` vertices and `q` edges satisfies
`R(K_3, H) ≤ p + 2q`, i.e., `HasRamsey N H` whenever `p + 2q ≤ N`. -/
private lemma hasRamsey_of_add_two_mul_edges (N : ℕ) :
    ∀ p : ℕ, ∀ {α : Type*} [Fintype α] (H : SimpleGraph α),
      Fintype.card α = p → p + 2 * H.edgeFinset.card ≤ N → HasRamsey N H := by
  intro p
  induction p with
  | zero =>
    intro α _ H hp _ R
    right
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hp
    exact ⟨⟨⟨isEmptyElim, fun {a} => isEmptyElim a⟩, fun a => isEmptyElim a⟩⟩
  | succ p ih =>
    intro α _ H hp hN
    have hne : (Finset.univ : Finset α).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have := Finset.card_univ (α := α)
      rw [h, Finset.card_empty] at this
      omega
    obtain ⟨x₀, -, hmin⟩ :=
      Finset.exists_min_image Finset.univ (fun v : α => (H.neighborFinset v).card) hne
    set d := (H.neighborFinset x₀).card
    have hsum : ∑ v : α, (H.neighborFinset v).card = 2 * H.edgeFinset.card :=
      sum_card_neighborFinset H
    have hdp : (p + 1) * d ≤ 2 * H.edgeFinset.card := by
      calc (p + 1) * d
          = ∑ _v : α, d := by simp [hp]
        _ ≤ ∑ v : α, (H.neighborFinset v).card := Finset.sum_le_sum (fun v _ => hmin v (Finset.mem_univ v))
        _ = 2 * H.edgeFinset.card := hsum
    have hsub_card : Fintype.card {v : α // v ≠ x₀} = p := by
      rw [card_subtype_ne, hp]; omega
    have hsub_edges : (H.induce {v : α | v ≠ x₀}).edgeFinset.card + d = H.edgeFinset.card :=
      card_edgeFinset_induce_ne H x₀
    have hsub_ramsey : HasRamsey N (H.induce {v : α | v ≠ x₀}) := by
      apply ih (H.induce {v : α | v ≠ x₀}) hsub_card
      have hle : p + 2 * (H.induce {v : α | v ≠ x₀}).edgeFinset.card ≤ N := by omega
      convert hle
    apply hasRamsey_of_delete_vertex H x₀ _ hsub_ramsey
    rw [hp]
    have hdp' : d * p ≤ 2 * H.edgeFinset.card := by nlinarith
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- **BEFRS80 Lemma 1.3(b)** (unified for both suspended path of length 3 and attached triangle):
If `H` has order `p ≥ 4`, `2p - 1 ≤ N`, and two adjacent degree-2 vertices `v₁, v₂` with other
neighbors `u` (of `v₁`) and `w` (of `v₂`, possibly `u = w`), and `H'` on `{v // v ≠ v₂}`
preserves edges outside `{v₁, v₂}` and joins `v₁` to `u` and `w`, then
`HasRamsey N H' → HasRamsey N H`. -/
private lemma hasRamsey_of_adj_deg_two {α : Type*} [Fintype α] {N : ℕ}
    (H : SimpleGraph α) (v₁ v₂ u w : α)
    (hp4 : 4 ≤ Fintype.card α)
    (hN : 2 * Fintype.card α - 1 ≤ N)
    (hv12 : H.Adj v₁ v₂)
    (hdeg1 : (H.neighborFinset v₁).card = 2)
    (hdeg2 : (H.neighborFinset v₂).card = 2)
    (hN1 : H.neighborFinset v₁ = {u, v₂})
    (hN2 : H.neighborFinset v₂ = {v₁, w})
    (hu_ne2 : u ≠ v₂) (hw_ne2 : w ≠ v₂)
    (H' : SimpleGraph {v : α // v ≠ v₂})
    (hH'_old : ∀ a b (ha : a ≠ v₂) (hb : b ≠ v₂), a ≠ v₁ → b ≠ v₁ →
      H.Adj a b → H'.Adj ⟨a, ha⟩ ⟨b, hb⟩)
    (hH'_u : H'.Adj ⟨v₁, H.ne_of_adj hv12⟩ ⟨u, hu_ne2⟩)
    (hH'_w : H'.Adj ⟨v₁, H.ne_of_adj hv12⟩ ⟨w, hw_ne2⟩)
    (hsub : HasRamsey N H') :
    HasRamsey N H := by
  intro R
  by_cases hK3 : (⊤ : SimpleGraph (Fin 3)).IsContained R
  · exact Or.inl hK3
  · right
    rcases hsub R with hK3' | hcont
    · exact absurd hK3' hK3
    obtain ⟨σ⟩ := hcont
    have hv1_ne2 : v₁ ≠ v₂ := H.ne_of_adj hv12
    have hu_ne1 : u ≠ v₁ := by
      intro h; subst h
      have : u ∈ H.neighborFinset u := by rw [hN1]; simp
      exact adj_irrefl u ((SimpleGraph.mem_neighborFinset H u u).mp this)
    have hw_ne1 : w ≠ v₁ := by
      intro h; subst h
      have : H.neighborFinset v₂ = {w} := by simpa using hN2
      rw [this, Finset.card_singleton] at hdeg2
      omega
    have mk_embed : ∀ (y₁ y₂ : Fin N),
        y₁ ≠ y₂ →
        (∀ z : {v : α // v ≠ v₂}, z.1 ≠ v₁ → σ z ≠ y₁ ∧ σ z ≠ y₂) →
        ¬ R.Adj (σ ⟨u, hu_ne2⟩) y₁ →
        ¬ R.Adj y₁ y₂ →
        ¬ R.Adj y₂ (σ ⟨w, hw_ne2⟩) →
        H.IsContained Rᶜ := by
      intro y₁ y₂ hy12 hdisj hbu h12 hbw
      let f : α → Fin N := fun a =>
        if ha1 : a = v₁ then y₁
        else if ha2 : a = v₂ then y₂
        else σ ⟨a, ha2⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        by_cases ha1 : a = v₁ <;> by_cases hb1 : b = v₁
        · exact ha1.trans hb1.symm
        · by_cases hb2 : b = v₂
          · exfalso
            have hfa : f a = y₁ := by simp [f, ha1]
            have hfb : f b = y₂ := by simp [f, hb2, hv1_ne2.symm]
            rw [hfa, hfb] at hab
            exact hy12 hab
          · exfalso
            have hfa : f a = y₁ := by simp [f, ha1]
            have hfb : f b = σ ⟨b, hb2⟩ := by simp [f, hb1, hb2]
            rw [hfa, hfb] at hab
            exact (hdisj ⟨b, hb2⟩ hb1).1 hab.symm
        · by_cases ha2 : a = v₂
          · exfalso
            have hfa : f a = y₂ := by simp [f, ha2, hv1_ne2.symm]
            have hfb : f b = y₁ := by simp [f, hb1]
            rw [hfa, hfb] at hab
            exact hy12 hab.symm
          · exfalso
            have hfa : f a = σ ⟨a, ha2⟩ := by simp [f, ha1, ha2]
            have hfb : f b = y₁ := by simp [f, hb1]
            rw [hfa, hfb] at hab
            exact (hdisj ⟨a, ha2⟩ ha1).1 hab
        · by_cases ha2 : a = v₂ <;> by_cases hb2 : b = v₂
          · exact ha2.trans hb2.symm
          · exfalso
            have hfa : f a = y₂ := by simp [f, ha2, hv1_ne2.symm]
            have hfb : f b = σ ⟨b, hb2⟩ := by simp [f, hb1, hb2]
            rw [hfa, hfb] at hab
            exact (hdisj ⟨b, hb2⟩ hb1).2 hab.symm
          · exfalso
            have hfa : f a = σ ⟨a, ha2⟩ := by simp [f, ha1, ha2]
            have hfb : f b = y₂ := by simp [f, hb2, hv1_ne2.symm]
            rw [hfa, hfb] at hab
            exact (hdisj ⟨a, ha2⟩ ha1).2 hab
          · have hfa : f a = σ ⟨a, ha2⟩ := by simp [f, ha1, ha2]
            have hfb : f b = σ ⟨b, hb2⟩ := by simp [f, hb1, hb2]
            rw [hfa, hfb] at hab
            exact congrArg Subtype.val (σ.injective hab)
      refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
      intro a b hab
      rw [SimpleGraph.compl_adj]
      refine ⟨fun h => H.ne_of_adj hab (hf_inj h), ?_⟩
      by_cases ha1 : a = v₁
      · subst ha1
        have hbmem : b ∈ H.neighborFinset a := (SimpleGraph.mem_neighborFinset H a b).mpr hab
        rw [hN1, Finset.mem_insert, Finset.mem_singleton] at hbmem
        rcases hbmem with rfl | rfl
        · have hfa : f a = y₁ := by simp [f]
          have hfb : f b = σ ⟨b, hu_ne2⟩ := by simp [f, hu_ne1, hu_ne2]
          rw [hfa, hfb]
          exact fun hr => hbu (adj_symm hr)
        · have hfa : f a = y₁ := by simp [f]
          have hfb : f b = y₂ := by simp [f, hv1_ne2.symm]
          rw [hfa, hfb]
          exact h12
      · by_cases hb1 : b = v₁
        · subst hb1
          have hamem : a ∈ H.neighborFinset b := (SimpleGraph.mem_neighborFinset H b a).mpr (adj_symm hab)
          rw [hN1, Finset.mem_insert, Finset.mem_singleton] at hamem
          rcases hamem with rfl | rfl
          · have hfa : f a = σ ⟨a, hu_ne2⟩ := by simp [f, hu_ne1, hu_ne2]
            have hfb : f b = y₁ := by simp [f]
            rw [hfa, hfb]
            exact hbu
          · have hfa : f a = y₂ := by simp [f, hv1_ne2.symm]
            have hfb : f b = y₁ := by simp [f]
            rw [hfa, hfb]
            exact fun hr => h12 (adj_symm hr)
        · by_cases ha2 : a = v₂
          · subst ha2
            have hbmem : b ∈ H.neighborFinset a := (SimpleGraph.mem_neighborFinset H a b).mpr hab
            rw [hN2, Finset.mem_insert, Finset.mem_singleton] at hbmem
            rcases hbmem with rfl | rfl
            · exact absurd rfl hb1
            · have hfa : f a = y₂ := by simp [f, hv1_ne2.symm]
              have hfb : f b = σ ⟨b, hw_ne2⟩ := by simp [f, hw_ne1, hw_ne2]
              rw [hfa, hfb]
              exact hbw
          · by_cases hb2 : b = v₂
            · subst hb2
              have hamem : a ∈ H.neighborFinset b := (SimpleGraph.mem_neighborFinset H b a).mpr (adj_symm hab)
              rw [hN2, Finset.mem_insert, Finset.mem_singleton] at hamem
              rcases hamem with rfl | rfl
              · exact absurd rfl ha1
              · have hfa : f a = σ ⟨a, hw_ne2⟩ := by simp [f, hw_ne1, hw_ne2]
                have hfb : f b = y₂ := by simp [f, hv1_ne2.symm]
                rw [hfa, hfb]
                exact fun hr => hbw (adj_symm hr)
            · have hfa : f a = σ ⟨a, ha2⟩ := by simp [f, ha1, ha2]
              have hfb : f b = σ ⟨b, hb2⟩ := by simp [f, hb1, hb2]
              rw [hfa, hfb]
              have hrel := σ.toHom.map_rel (hH'_old a b ha2 hb2 ha1 hb1 hab)
              rw [SimpleGraph.compl_adj] at hrel
              exact hrel.2
    set img : Finset (Fin N) := Finset.univ.image (fun z : {v : α // v ≠ v₂} => σ z)
    have himg_card : img.card = Fintype.card α - 1 := by
      dsimp only [img]
      have h1 : (Finset.univ.image (fun z : {v : α // v ≠ v₂} => σ z)).card =
          (Finset.univ : Finset {v : α // v ≠ v₂}).card := by
        convert Finset.card_image_of_injective Finset.univ (fun a b h => σ.injective h)
      rw [h1, Finset.card_univ, card_subtype_ne]
    set X : Finset (Fin N) := Finset.univ \ img
    have hX_card : Fintype.card α ≤ X.card := by
      dsimp only [X]
      have h1 : (Finset.univ \ img).card = (Finset.univ : Finset (Fin N)).card - img.card := by
        convert card_sdiff_subset (Finset.subset_univ img)
      rw [h1, Finset.card_univ, Fintype.card_fin, himg_card]
      omega
    have hX_not_img : ∀ x ∈ X, ∀ z : {v : α // v ≠ v₂}, σ z ≠ x := by
      intro x hx z hzx
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hzx⟩)
    set sv1 : Fin N := σ ⟨v₁, hv1_ne2⟩
    set su : Fin N := σ ⟨u, hu_ne2⟩
    set sw : Fin N := σ ⟨w, hw_ne2⟩
    have hbu_v1 : ¬ R.Adj su sv1 := by
      have h := σ.toHom.map_rel hH'_u
      rw [SimpleGraph.compl_adj] at h
      exact fun hr => h.2 (adj_symm hr)
    have hbw_v1 : ¬ R.Adj sv1 sw := by
      have h := σ.toHom.map_rel hH'_w
      rw [SimpleGraph.compl_adj] at h
      exact h.2
    set XR : Finset (Fin N) := X.filter (fun x => R.Adj sv1 x)
    set XB : Finset (Fin N) := X.filter (fun x => ¬ R.Adj sv1 x)
    have hX_union : XR ∪ XB = X := by
      ext x; simp only [XR, XB, Finset.mem_union, Finset.mem_filter]; tauto
    have hX_disj : Disjoint XR XB := by
      rw [Finset.disjoint_left]
      intro x hxR hxB
      exact (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxR).2
    have hX_sum : XR.card + XB.card = X.card := by
      rw [← Finset.card_union_of_disjoint hX_disj, hX_union]
    by_cases hcase1 : ∃ x ∈ XB, ¬ R.Adj x sw
    · obtain ⟨x, hxB, hxbw⟩ := hcase1
      have hxX : x ∈ X := (Finset.mem_filter.mp hxB).1
      refine mk_embed sv1 x (hX_not_img x hxX ⟨v₁, hv1_ne2⟩) ?_ hbu_v1
        (Finset.mem_filter.mp hxB).2 hxbw
      intro z hz
      exact ⟨fun h => hz (congrArg Subtype.val (σ.injective h)), hX_not_img x hxX z⟩
    by_cases hcase2 : ∃ x ∈ XB, ¬ R.Adj su x
    · obtain ⟨x, hxB, hxbu⟩ := hcase2
      have hxX : x ∈ X := (Finset.mem_filter.mp hxB).1
      refine mk_embed x sv1 (Ne.symm (hX_not_img x hxX ⟨v₁, hv1_ne2⟩)) ?_ hxbu
        (fun hr => (Finset.mem_filter.mp hxB).2 (adj_symm hr)) hbw_v1
      intro z hz
      exact ⟨hX_not_img x hxX z, fun h => hz (congrArg Subtype.val (σ.injective h))⟩
    push Not at hcase1 hcase2
    have hXR_blue : ∀ a ∈ XR, ∀ b ∈ XR, a ≠ b → ¬ R.Adj a b := by
      intro a ha b hb _
      exact no_triangle_of_not_K3 hK3 a sv1 b
        (adj_symm (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2
    have hXB_blue : ∀ a ∈ XB, ∀ b ∈ XB, a ≠ b → ¬ R.Adj a b := by
      intro a ha b hb _
      exact no_triangle_of_not_K3 hK3 a su b
        (adj_symm (hcase2 a ha)) (hcase2 b hb)
    set XR' : Finset (Fin N) := XR.filter (fun x => ∃ y ∈ XB, R.Adj x y)
    have hXR'_sub : XR' ⊆ XR := Finset.filter_subset _ _
    by_cases hcase3 : 2 ≤ XR'.card
    · obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < XR'.card)
      obtain ⟨hx₁R, y₁, hy₁B, hxy₁⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨hx₂R, y₂, hy₂B, hxy₂⟩ := Finset.mem_filter.mp hx₂
      have hbu1 : ¬ R.Adj su x₁ :=
        no_triangle_of_not_K3 hK3 su y₁ x₁ (hcase2 y₁ hy₁B) (adj_symm hxy₁)
      have hbw2 : ¬ R.Adj x₂ sw :=
        no_triangle_of_not_K3 hK3 x₂ y₂ sw hxy₂ (hcase1 y₂ hy₂B)
      have h12 : ¬ R.Adj x₁ x₂ := hXR_blue x₁ hx₁R x₂ hx₂R hx12
      refine mk_embed x₁ x₂ hx12 ?_ hbu1 h12 hbw2
      intro z _
      exact ⟨hX_not_img x₁ (Finset.mem_filter.mp hx₁R).1 z,
             hX_not_img x₂ (Finset.mem_filter.mp hx₂R).1 z⟩
    by_cases hcase4 : XR'.card = 0
    · apply copy_of_blue_clique H X hX_card
      intro a ha b hb hab
      rw [← hX_union, Finset.mem_union] at ha hb
      rcases ha with haR | haB <;> rcases hb with hbR | hbB
      · exact hXR_blue a haR b hbR hab
      · intro hradj
        have : a ∈ XR' := Finset.mem_filter.mpr ⟨haR, b, hbB, hradj⟩
        rw [Finset.card_eq_zero] at hcase4
        rw [hcase4] at this
        exact Finset.notMem_empty a this
      · intro hradj
        have : b ∈ XR' := Finset.mem_filter.mpr ⟨hbR, a, haB, adj_symm hradj⟩
        rw [Finset.card_eq_zero] at hcase4
        rw [hcase4] at this
        exact Finset.notMem_empty b this
      · exact hXB_blue a haB b hbB hab
    have hXR'_one : XR'.card = 1 := by omega
    obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hXR'_one
    have hx₀_mem_XR : x₀ ∈ XR := hXR'_sub (by rw [hx₀_eq]; simp)
    have hx₀_mem_X : x₀ ∈ X := (Finset.mem_filter.mp hx₀_mem_XR).1
    have hno_red_erase : ∀ a ∈ XR.erase x₀, ∀ b ∈ XB, ¬ R.Adj a b := by
      intro a ha b hb hradj
      have haR : a ∈ XR := Finset.mem_of_mem_erase ha
      have ha_ne : a ≠ x₀ := Finset.ne_of_mem_erase ha
      have ha' : a ∈ XR' := Finset.mem_filter.mpr ⟨haR, b, hb, hradj⟩
      rw [hx₀_eq, Finset.mem_singleton] at ha'
      exact ha_ne ha'
    by_cases hXB2 : 2 ≤ XB.card
    · set Z : Finset (Fin N) := X.erase x₀
      have hZ_card : Fintype.card α - 1 ≤ Z.card := by
        rw [Finset.card_erase_of_mem hx₀_mem_X]; omega
      have hsv1_not_Z : sv1 ∉ Z := fun h =>
        hX_not_img sv1 (Finset.mem_of_mem_erase h) ⟨v₁, hv1_ne2⟩ rfl
      have hZ_blue : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ¬ R.Adj a b := by
        intro a ha b hb hab
        have ha_ne : a ≠ x₀ := Finset.ne_of_mem_erase ha
        have hb_ne : b ≠ x₀ := Finset.ne_of_mem_erase hb
        have haX : a ∈ X := Finset.mem_of_mem_erase ha
        have hbX : b ∈ X := Finset.mem_of_mem_erase hb
        rw [← hX_union, Finset.mem_union] at haX hbX
        rcases haX with haR | haB <;> rcases hbX with hbR | hbB
        · exact hXR_blue a haR b hbR hab
        · exact hno_red_erase a (Finset.mem_erase.mpr ⟨ha_ne, haR⟩) b hbB
        · exact fun hr => hno_red_erase b (Finset.mem_erase.mpr ⟨hb_ne, hbR⟩) a haB (adj_symm hr)
        · exact hXB_blue a haB b hbB hab
      have hXB_sub_filt : XB ⊆ Z.filter (fun z => ¬ R.Adj sv1 z) := by
        intro z hz
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hz).1⟩, (Finset.mem_filter.mp hz).2⟩
        intro hzx
        subst hzx
        exact (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hx₀_mem_XR).2
      apply copy_of_blue_clique_plus_one H v₁ Z sv1 hsv1_not_Z hZ_card hZ_blue
      rw [hdeg1]
      exact hXB2.trans (Finset.card_le_card hXB_sub_filt)
    · have hXB_ne : XB.Nonempty := by
        have hx₀' : x₀ ∈ XR' := by rw [hx₀_eq]; simp
        obtain ⟨-, y, hyB, -⟩ := Finset.mem_filter.mp hx₀'
        exact ⟨y, hyB⟩
      have hXB_one : XB.card = 1 := by
        have := Finset.Nonempty.card_pos hXB_ne
        omega
      obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hXB_one
      have hy₀_mem_XB : y₀ ∈ XB := by rw [hy₀_eq]; simp
      have hy₀_not_XR : y₀ ∉ XR := fun h =>
        Finset.disjoint_left.mp hX_disj h hy₀_mem_XB
      have hXR_card : Fintype.card α - 1 ≤ XR.card := by omega
      have herase_sub : XR.erase x₀ ⊆ XR.filter (fun z => ¬ R.Adj y₀ z) := by
        intro z hz
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_of_mem_erase hz,
               fun hr => hno_red_erase z hz y₀ hy₀_mem_XB (adj_symm hr)⟩
      apply copy_of_blue_clique_plus_one H v₁ XR y₀ hy₀_not_XR hXR_card hXR_blue
      rw [hdeg1]
      have hcard_er : 2 ≤ (XR.erase x₀).card := by
        rw [Finset.card_erase_of_mem hx₀_mem_XR]
        omega
      exact hcard_er.trans (Finset.card_le_card herase_sub)

/-- **BEFRS80 Lemma 1.4** (direct degree-counting proof without multigraphs):
If every vertex of `H` has degree `≥ 2` and no two degree-2 vertices are adjacent, then
`|V(H)| ≤ 5 * (|E(H)| - |V(H)|)`. -/
private lemma card_le_five_mul_excess {α : Type*} [Fintype α] (H : SimpleGraph α)
    (hmin : ∀ v : α, 2 ≤ (H.neighborFinset v).card)
    (hno22 : ∀ v₁ v₂ : α, H.Adj v₁ v₂ →
      ¬ ((H.neighborFinset v₁).card = 2 ∧ (H.neighborFinset v₂).card = 2)) :
    Fintype.card α ≤ 5 * (H.edgeFinset.card - Fintype.card α) := by
  set T : Finset α := Finset.univ.filter (fun v => (H.neighborFinset v).card = 2)
  set S : Finset α := Finset.univ.filter (fun v => 3 ≤ (H.neighborFinset v).card)
  have hpart : S.card + T.card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint]
    · have : S ∪ T = Finset.univ := by
        ext v
        simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := hmin v; omega
      rw [this, Finset.card_univ]
    · rw [Finset.disjoint_left]
      intro v hvS hvT
      have h1 := (Finset.mem_filter.mp hvS).2
      have h2 := (Finset.mem_filter.mp hvT).2
      omega
  have hhand : ∑ v : α, (H.neighborFinset v).card = 2 * H.edgeFinset.card :=
    sum_card_neighborFinset H
  have hsum_split : (∑ v ∈ S, (H.neighborFinset v).card) + (∑ v ∈ T, (H.neighborFinset v).card) =
      2 * H.edgeFinset.card := by
    rw [← Finset.sum_union]
    · have : S ∪ T = Finset.univ := by
        ext v
        simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := hmin v; omega
      rw [this, hhand]
    · rw [Finset.disjoint_left]
      intro v hvS hvT
      have h1 := (Finset.mem_filter.mp hvS).2
      have h2 := (Finset.mem_filter.mp hvT).2
      omega
  have hT_sum : ∑ v ∈ T, (H.neighborFinset v).card = 2 * T.card := by
    calc ∑ v ∈ T, (H.neighborFinset v).card
        = ∑ _v ∈ T, 2 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = 2 * T.card := by simp [mul_comm]
  have hS_ge : 3 * S.card ≤ ∑ v ∈ S, (H.neighborFinset v).card := by
    calc 3 * S.card
        = ∑ _v ∈ S, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S, (H.neighborFinset v).card :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
  have hT_nbr_S : ∀ v ∈ T, ∀ u ∈ H.neighborFinset v, u ∈ S := by
    intro v hv u hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ u, ?_⟩
    have hv2 : (H.neighborFinset v).card = 2 := (Finset.mem_filter.mp hv).2
    have hu_ge := hmin u
    have huv : H.Adj v u := (SimpleGraph.mem_neighborFinset H v u).mp hu
    have hne : (H.neighborFinset u).card ≠ 2 := fun h => hno22 v u huv ⟨hv2, h⟩
    omega
  have h2T_le_S : 2 * T.card ≤ ∑ u ∈ S, (H.neighborFinset u).card := by
    calc 2 * T.card
        = ∑ v ∈ T, (H.neighborFinset v).card := hT_sum.symm
      _ = ∑ v ∈ T, ∑ u ∈ S, (if H.Adj v u then 1 else 0) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext u
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => ⟨hT_nbr_S v hv u ((SimpleGraph.mem_neighborFinset H v u).mpr h), h⟩,
                 fun h => h.2⟩
      _ = ∑ u ∈ S, ∑ v ∈ T, (if H.Adj v u then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ u ∈ S, (H.neighborFinset u).card := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          refine Finset.card_le_card fun v hv => ?_
          exact (SimpleGraph.mem_neighborFinset H u v).mpr (adj_symm (Finset.mem_filter.mp hv).2)
  omega

/-- Adding back an independent set `D` of degree-`≤ 2` vertices preserves `HasRamsey N`
whenever `3 * (|α| - 1) + 1 ≤ N`. -/
private lemma hasRamsey_of_indep_deg_two {α : Type*} [Fintype α] {N : ℕ}
    (H : SimpleGraph α) (hN : 3 * (Fintype.card α - 1) + 1 ≤ N) :
    ∀ k : ℕ, ∀ D : Finset α, D.card = k →
      (∀ v ∈ D, (H.neighborFinset v).card ≤ 2) →
      HasRamsey N (H.induce {v : α | v ∉ D}) →
      HasRamsey N H := by
  intro k
  induction k with
  | zero =>
    intro D hD _ hsub
    have hDe : D = ∅ := Finset.card_eq_zero.mp hD
    subst hDe
    apply hasRamsey_of_isContained _ hsub
    refine ⟨⟨⟨fun v => ⟨v, Finset.notMem_empty v⟩, fun hab => hab⟩, ?_⟩⟩
    intro a b h
    exact congrArg Subtype.val h
  | succ k ih =>
    intro D hD hdeg hsub
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxD⟩ := hDne
    set D' : Finset α := D.erase x
    have hD'_card : D'.card = k := by rw [Finset.card_erase_of_mem hxD]; omega
    have hD'_deg : ∀ v ∈ D', (H.neighborFinset v).card ≤ 2 :=
      fun v hv => hdeg v (Finset.mem_of_mem_erase hv)
    apply ih D' hD'_card hD'_deg
    set H' := H.induce {v : α | v ∉ D'}
    let x' : {v : α // v ∉ D'} := ⟨x, Finset.notMem_erase x D⟩
    have hx'_deg : (H'.neighborFinset x').card ≤ 2 := by
      have hinj : (H'.neighborFinset x').card ≤ (H.neighborFinset x).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro u hu
        exact (SimpleGraph.mem_neighborFinset H x u.1).mpr
          ((SimpleGraph.mem_neighborFinset H' x' u).mp hu)
      exact hinj.trans (hdeg x hxD)
    have hcard_le : Fintype.card {v : α // v ∉ D'} ≤ Fintype.card α :=
      Fintype.card_subtype_le _
    have hN_step : ((H'.neighborFinset x').card + 1) * (Fintype.card {v : α // v ∉ D'} - 1) + 1 ≤ N := by
      have h1 : (H'.neighborFinset x').card + 1 ≤ 3 := by omega
      have h2 : Fintype.card {v : α // v ∉ D'} - 1 ≤ Fintype.card α - 1 := by omega
      have h3 : ((H'.neighborFinset x').card + 1) * (Fintype.card {v : α // v ∉ D'} - 1) ≤
          3 * (Fintype.card α - 1) := Nat.mul_le_mul h1 h2
      omega
    apply hasRamsey_of_delete_vertex H' x' hN_step
    refine hasRamsey_of_isContained ?_ hsub
    refine ⟨⟨⟨fun u => ⟨u.1.1, ?_⟩, fun hab => hab⟩, ?_⟩⟩
    · intro huD
      have hu_ne : u.1.1 ≠ x := fun h => u.2 (Subtype.ext h)
      exact u.1.2 (Finset.mem_erase.mpr ⟨hu_ne, huD⟩)
    · intro a b hab
      have hval : a.1.1 = b.1.1 :=
        congrArg (Subtype.val : {v : α // v ∉ D} → α)
          (show (⟨a.1.1, _⟩ : {v : α // v ∉ D}) = ⟨b.1.1, _⟩ from hab)
      exact Subtype.ext (Subtype.ext hval)

/-- Small graphs on `p ≤ 3` vertices satisfy `HasRamsey N H` for `N ≥ 6` (since `R(K_3, K_3) = 6`). -/
private lemma hasRamsey_of_card_le_three {α : Type*} [Fintype α] {N : ℕ}
    (H : SimpleGraph α) (hp : Fintype.card α ≤ 3) (hN : 6 ≤ N) :
    HasRamsey N H := by
  intro R
  by_cases hK3 : (⊤ : SimpleGraph (Fin 3)).IsContained R
  · exact Or.inl hK3
  · right
    let v₀ : Fin N := ⟨0, by omega⟩
    set S : Finset (Fin N) := Finset.univ.erase v₀
    have hS_card : S.card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    set SR : Finset (Fin N) := S.filter (fun u => R.Adj v₀ u)
    set SB : Finset (Fin N) := S.filter (fun u => ¬ R.Adj v₀ u)
    have hsum : SR.card + SB.card = S.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [SR, SB, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    by_cases hSR : 3 ≤ SR.card
    · exact copy_of_large_red_deg hK3 H v₀ SR (fun u hu => (Finset.mem_filter.mp hu).2) (by omega)
    · have hSB : 3 ≤ SB.card := by omega
      by_cases hex : ∃ a ∈ SB, ∃ b ∈ SB, a ≠ b ∧ ¬ R.Adj a b
      · obtain ⟨a, ha, b, hb, hab, hblue⟩ := hex
        have hva : v₀ ≠ a := (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha).1).symm
        have hvb : v₀ ≠ b := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1).symm
        set K : Finset (Fin N) := {v₀, a, b}
        have hK_card : K.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
          simp [hva, hvb]
        apply copy_of_blue_clique H K (by omega)
        intro x hx y hy hxy
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp ha).2
        · exact (Finset.mem_filter.mp hb).2
        · exact fun hr => (Finset.mem_filter.mp ha).2 (adj_symm hr)
        · exact absurd rfl hxy
        · exact hblue
        · exact fun hr => (Finset.mem_filter.mp hb).2 (adj_symm hr)
        · exact fun hr => hblue (adj_symm hr)
        · exact absurd rfl hxy
      · push Not at hex
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
            ∃ a ∈ SB, ∃ b ∈ SB, ∃ c ∈ SB, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < SB.card)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (SB.erase a).card)
          obtain ⟨c, hc⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
              0 < ((SB.erase a).erase b).card)
          exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, c,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
            (Finset.ne_of_mem_erase hb).symm,
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)).symm,
            (Finset.ne_of_mem_erase hc).symm⟩
        exact absurd (hex a ha c hc hac) (no_triangle_of_not_K3 hK3 a b c
          (hex a ha b hb hab) (hex b hb c hc hbc))

/-- A path between two vertices distinct from a degree-1 vertex `x` cannot visit `x`. -/
private lemma deg_one_not_mem_path {α : Type*} [Fintype α]
    (H : SimpleGraph α) (x : α) (hdeg : (H.neighborFinset x).card = 1) :
    ∀ {u v : α} (q : H.Walk u v), q.IsPath → u ≠ x → v ≠ x → x ∉ q.support := by
  intro u v q hpath hu hv
  induction q with
  | nil =>
    simp [Ne.symm hu]
  | @cons a b c hab r ih =>
    have hnodup : (a :: r.support).Nodup := hpath.support_nodup
    rw [List.nodup_cons] at hnodup
    have hrpath : r.IsPath := SimpleGraph.Walk.IsPath.of_cons hpath
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨Ne.symm hu, ?_⟩
    by_cases hbx : b = x
    · subst hbx
      cases r with
      | nil => exact absurd rfl hv
      | @cons _ d _ hbd r' =>
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdeg
        have h1 : a ∈ ({y} : Finset α) := hy ▸ (SimpleGraph.mem_neighborFinset H b a).mpr (adj_symm hab)
        have h2 : d ∈ ({y} : Finset α) := hy ▸ (SimpleGraph.mem_neighborFinset H b d).mpr hbd
        simp only [Finset.mem_singleton] at h1 h2
        have had : a = d := h1.trans h2.symm
        subst had
        exfalso
        apply hnodup.1
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr (SimpleGraph.Walk.start_mem_support r')
    · exact ih hrpath hbx hv

/-- Deleting a degree-1 vertex preserves connectedness. -/
private lemma connected_induce_erase_deg_one {α : Type*} [Fintype α]
    (H : SimpleGraph α) (hconn : H.Connected) (x : α)
    (hdeg : (H.neighborFinset x).card = 1) (hcard : 2 ≤ Fintype.card α) :
    (H.induce {v : α | v ≠ x}).Connected := by
  have : Nonempty {v : α // v ≠ x} := by
    have : 0 < Fintype.card {v : α // v ≠ x} := by
      rw [card_subtype_ne]; omega
    exact Fintype.card_pos_iff.mp this
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := hconn a.1 b.1
  let q := p.bypass
  have hx_not_mem : x ∉ q.support :=
    deg_one_not_mem_path H x hdeg q p.bypass_isPath a.2 b.2
  exact ⟨q.induce {v : α | v ≠ x} (fun v hv hvx => hx_not_mem (hvx ▸ hv))⟩

/-- Contracting/shortening two adjacent degree-2 vertices preserves connectedness. -/
private lemma connected_contract_deg_two {α : Type*} [Fintype α]
    (H : SimpleGraph α) (hconn : H.Connected) (v₁ v₂ _u w : α)
    (hv12 : H.Adj v₁ v₂)
    (hN2 : H.neighborFinset v₂ = {v₁, w})
    (hw_ne2 : w ≠ v₂)
    (H' : SimpleGraph {v : α // v ≠ v₂})
    (hH'_sub : ∀ a b (ha : a ≠ v₂) (hb : b ≠ v₂), H.Adj a b → H'.Adj ⟨a, ha⟩ ⟨b, hb⟩)
    (hH'_w : H'.Adj ⟨v₁, H.ne_of_adj hv12⟩ ⟨w, hw_ne2⟩) :
    H'.Connected := by
  have hv1_ne2 : v₁ ≠ v₂ := H.ne_of_adj hv12
  have : Nonempty {v : α // v ≠ v₂} := ⟨⟨v₁, hv1_ne2⟩⟩
  let proj : α → {v : α // v ≠ v₂} := fun a =>
    if ha : a = v₂ then ⟨v₁, hv1_ne2⟩ else ⟨a, ha⟩
  have hstep : ∀ a b : α, H.Adj a b → H'.Reachable (proj a) (proj b) := by
    intro a b hab
    by_cases ha : a = v₂
    · subst ha
      have hbmem : b ∈ H.neighborFinset a := (SimpleGraph.mem_neighborFinset H a b).mpr hab
      rw [hN2, Finset.mem_insert, Finset.mem_singleton] at hbmem
      rcases hbmem with rfl | rfl
      · simp [proj, hv1_ne2]
      · simp only [proj, ↓reduceDIte, dite_eq_right hw_ne2]
        exact hH'_w.reachable
    · by_cases hb : b = v₂
      · subst hb
        have hamem : a ∈ H.neighborFinset b := (SimpleGraph.mem_neighborFinset H b a).mpr (adj_symm hab)
        rw [hN2, Finset.mem_insert, Finset.mem_singleton] at hamem
        rcases hamem with rfl | rfl
        · simp [proj, hv1_ne2]
        · simp only [proj, ↓reduceDIte, dite_eq_right hw_ne2]
          exact (adj_symm hH'_w).reachable
      · simp only [proj, dite_eq_right ha, dite_eq_right hb]
        exact (hH'_sub a b ha hb hab).reachable
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := hconn a.1 b.1
  have hreach : ∀ {x y : α}, H.Walk x y → H'.Reachable (proj x) (proj y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  have := hreach p
  simpa [proj, dite_eq_right a.2, dite_eq_right b.2] using this

/-- **BEFRS80 Core Theorem**: For `n ≥ 4`, every connected graph `H` of order `p ≤ n` with
`|E(H)| ≤ p + (2n + 1) / 15` satisfies `HasRamsey (2 * n - 1) H`. -/
private lemma hasRamsey_of_connected_sparse (n : ℕ) (hn : 4 ≤ n) :
    ∀ p : ℕ, p ≤ n → ∀ {α : Type*} [Fintype α] (H : SimpleGraph α),
      Fintype.card α = p → H.Connected →
      H.edgeFinset.card ≤ p + (2 * n + 1) / 15 →
      HasRamsey (2 * n - 1) H := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hpn α _ H hp hconn hedges
    set N := 2 * n - 1
    set k₀ := (2 * n + 1) / 15
    by_cases hp3 : p ≤ 3
    · exact hasRamsey_of_card_le_three H (by omega) (by omega)
    have hp4 : 4 ≤ p := by omega
    have hdeg_pos : ∀ v : α, 1 ≤ (H.neighborFinset v).card := by
      intro v
      obtain ⟨w, hvw⟩ : ∃ w : α, w ≠ v :=
        Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) v
      obtain ⟨walk⟩ := hconn v w
      cases walk with
      | nil => exact absurd rfl hvw
      | cons hadj _ =>
        exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset H v _).mpr hadj⟩
    by_cases hdeg1 : ∃ x : α, (H.neighborFinset x).card = 1
    · obtain ⟨x, hx1⟩ := hdeg1
      have hsub_card : Fintype.card {v : α // v ≠ x} = p - 1 := by
        rw [card_subtype_ne, hp]
      have hsub_conn : (H.induce {v : α | v ≠ x}).Connected :=
        connected_induce_erase_deg_one H hconn x hx1 (by omega)
      have hsub_edges : (H.induce {v : α | v ≠ x}).edgeFinset.card ≤ (p - 1) + k₀ := by
        have := card_edgeFinset_induce_ne H x
        omega
      have hsub_ramsey : HasRamsey N (H.induce {v : α | v ≠ x}) :=
        ih (p - 1) (by omega) (by omega) (H.induce {v : α | v ≠ x}) hsub_card hsub_conn hsub_edges
      apply hasRamsey_of_delete_vertex H x _ hsub_ramsey
      rw [hx1, hp]; omega
    push Not at hdeg1
    have hmin2 : ∀ v : α, 2 ≤ (H.neighborFinset v).card := by
      intro v
      have := hdeg_pos v
      have := hdeg1 v
      omega
    by_cases h22 : ∃ v₁ v₂ : α, H.Adj v₁ v₂ ∧
        (H.neighborFinset v₁).card = 2 ∧ (H.neighborFinset v₂).card = 2
    · obtain ⟨v₁, v₂, hv12, hd1, hd2⟩ := h22
      have hv1_ne2 : v₁ ≠ v₂ := H.ne_of_adj hv12
      have h2_mem1 : v₂ ∈ H.neighborFinset v₁ := (SimpleGraph.mem_neighborFinset H v₁ v₂).mpr hv12
      have h1_mem2 : v₁ ∈ H.neighborFinset v₂ := (SimpleGraph.mem_neighborFinset H v₂ v₁).mpr (adj_symm hv12)
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h2_mem1, hd1] :
        ((H.neighborFinset v₁).erase v₂).card = 1)
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h1_mem2, hd2] :
        ((H.neighborFinset v₂).erase v₁).card = 1)
      have hu_mem : u ∈ (H.neighborFinset v₁).erase v₂ := by rw [hu_eq]; simp
      have hw_mem : w ∈ (H.neighborFinset v₂).erase v₁ := by rw [hw_eq]; simp
      have hu_ne2 : u ≠ v₂ := Finset.ne_of_mem_erase hu_mem
      have hw_ne1 : w ≠ v₁ := Finset.ne_of_mem_erase hw_mem
      have hw_ne2 : w ≠ v₂ := (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H v₂ w).mp
        (Finset.mem_of_mem_erase hw_mem))).symm
      have hN1 : H.neighborFinset v₁ = {u, v₂} := by
        rw [← Finset.insert_erase h2_mem1, hu_eq, Finset.pair_comm]
      have hN2 : H.neighborFinset v₂ = {v₁, w} := by
        rw [← Finset.insert_erase h1_mem2, hw_eq]
      have hsub_card : Fintype.card {v : α // v ≠ v₂} = p - 1 := by
        rw [card_subtype_ne, hp]
      have hbase_edges : (H.induce {v : α | v ≠ v₂}).edgeFinset.card + 2 = H.edgeFinset.card := by
        rw [← hd2]; exact card_edgeFinset_induce_ne H v₂
      by_cases huw : u = w
      · subst huw
        set H' := H.induce {v : α | v ≠ v₂}
        have hH'_u : H'.Adj ⟨v₁, hv1_ne2⟩ ⟨u, hu_ne2⟩ :=
          (SimpleGraph.mem_neighborFinset H v₁ u).mp (Finset.mem_of_mem_erase hu_mem)
        have hH'_conn : H'.Connected :=
          connected_contract_deg_two H hconn v₁ v₂ u u hv12 hN2 hu_ne2 H'
            (fun _ _ _ _ hab => hab) hH'_u
        have hH'_ramsey : HasRamsey N H' := by
          apply ih (p - 1) (by omega) (by omega) H' hsub_card hH'_conn
          have hle : (H.induce {v : α | v ≠ v₂}).edgeFinset.card ≤ p - 1 + k₀ := by omega
          convert hle
        exact hasRamsey_of_adj_deg_two H v₁ v₂ u u (by omega) (by omega) hv12 hd1 hd2
          hN1 hN2 hu_ne2 hu_ne2 H' (fun _ _ _ _ _ _ hab => hab) hH'_u hH'_u hH'_ramsey
      · let H' : SimpleGraph {v : α // v ≠ v₂} :=
          (H.induce {v : α | v ≠ v₂}) ⊔ SimpleGraph.fromEdgeSet {s(⟨v₁, hv1_ne2⟩, ⟨w, hw_ne2⟩)}
        have hH'_u : H'.Adj ⟨v₁, hv1_ne2⟩ ⟨u, hu_ne2⟩ :=
          Or.inl ((SimpleGraph.mem_neighborFinset H v₁ u).mp (Finset.mem_of_mem_erase hu_mem))
        have hH'_w : H'.Adj ⟨v₁, hv1_ne2⟩ ⟨w, hw_ne2⟩ := by
          right
          simp [SimpleGraph.fromEdgeSet_adj, hw_ne1.symm]
        have hH'_conn : H'.Connected :=
          connected_contract_deg_two H hconn v₁ v₂ u w hv12 hN2 hw_ne2 H'
            (fun _ _ _ _ hab => Or.inl hab) hH'_w
        have hH'_edges : H'.edgeFinset.card ≤ (H.induce {v : α | v ≠ v₂}).edgeFinset.card + 1 := by
          have hsub_fin : H'.edgeFinset ⊆
              insert s(⟨v₁, hv1_ne2⟩, ⟨w, hw_ne2⟩) (H.induce {v : α | v ≠ v₂}).edgeFinset := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            rw [Finset.mem_insert, SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with
            | _ a b =>
              rcases he with h | h
              · exact Or.inr h
              · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
                exact Or.inl h.1
          exact (Finset.card_le_card hsub_fin).trans (Finset.card_insert_le _ _)
        have hH'_ramsey : HasRamsey N H' := by
          apply ih (p - 1) (by omega) (by omega) H' hsub_card hH'_conn
          have hle : H'.edgeFinset.card ≤ p - 1 + k₀ := by omega
          convert hle
        exact hasRamsey_of_adj_deg_two H v₁ v₂ u w (by omega) (by omega) hv12 hd1 hd2
          hN1 hN2 hu_ne2 hw_ne2 H' (fun _ _ _ _ _ _ hab => Or.inl hab) hH'_u hH'_w hH'_ramsey
    push Not at h22
    have hno22 : ∀ v₁ v₂ : α, H.Adj v₁ v₂ →
        ¬ ((H.neighborFinset v₁).card = 2 ∧ (H.neighborFinset v₂).card = 2) :=
      fun v₁ v₂ hab ⟨h1, h2⟩ => h22 v₁ v₂ hab h1 h2
    set k := H.edgeFinset.card - p
    have hp_le_5k : p ≤ 5 * k := by
      have := card_le_five_mul_excess H hmin2 hno22
      omega
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ k₀ := by omega
    have h15k : 15 * k - 2 ≤ N := by omega
    have hedges_eq : H.edgeFinset.card = p + k := by
      have hhand : ∑ v : α, (H.neighborFinset v).card = 2 * H.edgeFinset.card :=
        sum_card_neighborFinset H
      have h2p : 2 * p ≤ ∑ v : α, (H.neighborFinset v).card := by
        calc 2 * p = ∑ _v : α, 2 := by simp [hp, mul_comm]
          _ ≤ ∑ v : α, (H.neighborFinset v).card := Finset.sum_le_sum (fun v _ => hmin2 v)
      omega
    by_cases hp4k : p < 4 * k
    · apply hasRamsey_of_add_two_mul_edges N p H hp
      omega
    set T : Finset α := Finset.univ.filter (fun v => (H.neighborFinset v).card = 2)
    set S : Finset α := Finset.univ.filter (fun v => 3 ≤ (H.neighborFinset v).card)
    have hST_part : S.card + T.card = p := by
      rw [← hp, ← Finset.card_union_of_disjoint]
      · have : S ∪ T = Finset.univ := by
          ext v
          simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := hmin2 v; omega
        rw [this, Finset.card_univ]
      · rw [Finset.disjoint_left]
        intro v hvS hvT
        have h1 := (Finset.mem_filter.mp hvS).2
        have h2 := (Finset.mem_filter.mp hvT).2
        omega
    have hS_le_2k : S.card ≤ 2 * k := by
      have hhand : ∑ v : α, (H.neighborFinset v).card = 2 * H.edgeFinset.card :=
        sum_card_neighborFinset H
      have hge : 3 * S.card + 2 * T.card ≤ ∑ v : α, (H.neighborFinset v).card := by
        have hdisj : Disjoint S T := by
          rw [Finset.disjoint_left]; intro v h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : S ∪ T = Finset.univ := by
          ext v; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := hmin2 v; omega
        rw [← hunion, Finset.sum_union hdisj]
        refine Nat.add_le_add ?_ ?_
        · calc 3 * S.card = ∑ _v ∈ S, 3 := by simp [mul_comm]
            _ ≤ ∑ v ∈ S, (H.neighborFinset v).card := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
        · calc 2 * T.card = ∑ _v ∈ T, 2 := by simp [mul_comm]
            _ ≤ ∑ v ∈ T, (H.neighborFinset v).card := Finset.sum_le_sum (fun v hv => by
                have := (Finset.mem_filter.mp hv).2; omega)
      omega
    have hT_ge_2k : 2 * k ≤ T.card := by omega
    set H₀ := H.induce {v : α | v ∉ T}
    have hH₀_card : Fintype.card {v : α // v ∉ T} = S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hp]
      omega
    have hH₀_edges : H₀.edgeFinset.card + 2 * T.card ≤ H.edgeFinset.card := by
      let E₀ : Finset (Sym2 α) := H.edgeFinset.filter (fun e => ∀ v ∈ T, v ∉ e)
      let ET : Finset (Sym2 α) := T.biUnion (fun v => (H.neighborFinset v).image (fun u => s(v, u)))
      have hE₀_card : E₀.card = H₀.edgeFinset.card := by
        symm
        refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ a b =>
            refine ⟨he, fun v hv hmem => ?_⟩
            rw [Sym2.mem_map] at hmem
            rcases hmem with ⟨c, -, rfl⟩
            exact c.2 hv
        · intro e₁ _ e₂ _ h
          exact Sym2.map.injective Subtype.val_injective h
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heH, hnotT⟩
          rw [SimpleGraph.mem_edgeFinset] at heH
          induction e using Sym2.ind with
          | _ a b =>
            have ha : a ∉ T := fun h => hnotT a h (Sym2.mem_mk_left a b)
            have hb : b ∉ T := fun h => hnotT b h (Sym2.mem_mk_right a b)
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
            rw [SimpleGraph.mem_edgeFinset]
            exact heH
      have hET_sub : ET ⊆ H.edgeFinset := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨v, _, he'⟩
        rcases Finset.mem_image.mp he' with ⟨u, hu, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset H v u).mp hu)
      have hET_disj_E₀ : Disjoint E₀ ET := by
        rw [Finset.disjoint_left]
        intro e he₀ heT
        rcases Finset.mem_biUnion.mp heT with ⟨v, hvT, he'⟩
        rcases Finset.mem_image.mp he' with ⟨u, _, rfl⟩
        exact (Finset.mem_filter.mp he₀).2 v hvT (Sym2.mem_mk_left v u)
      have hET_pw_disj : (T : Set α).PairwiseDisjoint
          (fun v => (H.neighborFinset v).image (fun u => s(v, u))) := by
        intro v₁ hv₁ v₂ hv₂ hv12
        rw [Function.onFun, Finset.disjoint_left]
        intro e he₁ he₂
        rcases Finset.mem_image.mp he₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨u₂, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv12 h1.symm
        · have hadj : H.Adj v₁ v₂ := by
            rw [← h1] at hu₁
            exact (SimpleGraph.mem_neighborFinset H v₁ v₂).mp hu₁
          exact hno22 v₁ v₂ hadj ⟨(Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2⟩
      have hET_card : ET.card = 2 * T.card := by
        rw [Finset.card_biUnion hET_pw_disj]
        calc ∑ v ∈ T, ((H.neighborFinset v).image (fun u => s(v, u))).card
            = ∑ v ∈ T, (H.neighborFinset v).card := by
              refine Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ ?_
              intro u₁ u₂ h
              rw [Sym2.eq_iff] at h
              rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          _ = ∑ _v ∈ T, 2 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
          _ = 2 * T.card := by simp [mul_comm]
      have hle : (E₀ ∪ ET).card ≤ H.edgeFinset.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hET_sub)
      rw [Finset.card_union_of_disjoint hET_disj_E₀, hE₀_card, hET_card] at hle
      exact hle
    have hH₀_ramsey : HasRamsey N H₀ := by
      apply hasRamsey_of_add_two_mul_edges N S.card H₀ hH₀_card
      have hle : S.card + 2 * H₀.edgeFinset.card ≤ N := by omega
      convert hle
    exact hasRamsey_of_indep_deg_two H (by omega) T.card T rfl
      (fun v hv => by have := (Finset.mem_filter.mp hv).2; omega) hH₀_ramsey

/-- Lower bound `2n - 1 ≤ R(K_3, G)` for every connected graph `G` on `n ≥ 1` vertices. -/
private lemma two_mul_sub_one_le_graphRamsey {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  unfold SimpleGraph.graphRamsey
  apply le_csInf
  · exact ⟨n + 2 * G.edgeFinset.card,
      hasRamsey_of_add_two_mul_edges _ n G (Fintype.card_fin n) le_rfl⟩
  · intro m hm
    by_contra hlt
    push Not at hlt
    let R : SimpleGraph (Fin m) :=
      { Adj := fun i j => (i.1 < n - 1) ≠ (j.1 < n - 1)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => h rfl⟩ }
    rcases hm R with hK3 | hG
    · obtain ⟨cK3⟩ := hK3
      have h01 : R.Adj (cK3 0) (cK3 1) :=
        cK3.toHom.map_rel (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      have h12 : R.Adj (cK3 1) (cK3 2) :=
        cK3.toHom.map_rel (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      have h02 : R.Adj (cK3 0) (cK3 2) :=
        cK3.toHom.map_rel (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
      dsimp [R] at h01 h12 h02
      by_cases h0 : (cK3 0).1 < n - 1 <;>
        by_cases h1 : (cK3 1).1 < n - 1 <;>
        by_cases h2 : (cK3 2).1 < n - 1 <;> simp_all
    · obtain ⟨cG⟩ := hG
      have hsame : ∀ u v : Fin n, ((cG u).1 < n - 1) ↔ ((cG v).1 < n - 1) := by
        intro u v
        obtain ⟨p⟩ := hconn u v
        induction p with
        | nil => rfl
        | cons hadj _ ih =>
          have hrel := cG.toHom.map_rel hadj
          rw [SimpleGraph.compl_adj] at hrel
          have hrc := hrel.2
          dsimp [R] at hrc
          push Not at hrc
          exact (eq_iff_iff.mp hrc).trans ih
      let v₀ : Fin n := ⟨0, by omega⟩
      by_cases hside : (cG v₀).1 < n - 1
      · have hinj : (Finset.univ : Finset (Fin n)).card ≤
            (Finset.univ.filter (fun i : Fin m => i.1 < n - 1)).card := by
          refine Finset.card_le_card_of_injOn cG ?_ (fun _ _ _ _ h => cG.injective h)
          intro u _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsame u v₀).mpr hside⟩
        have hbound : (Finset.univ.filter (fun i : Fin m => i.1 < n - 1)).card ≤ n - 1 := by
          calc (Finset.univ.filter (fun i : Fin m => i.1 < n - 1)).card
              ≤ (Finset.range (n - 1)).card := by
                refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
                intro i hi
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            _ = n - 1 := Finset.card_range _
        rw [Finset.card_univ, Fintype.card_fin] at hinj
        omega
      · have hinj : (Finset.univ : Finset (Fin n)).card ≤
            (Finset.univ.filter (fun i : Fin m => n - 1 ≤ i.1)).card := by
          refine Finset.card_le_card_of_injOn cG ?_ (fun _ _ _ _ h => cG.injective h)
          intro u _
          have hnot : ¬ ((cG u).1 < n - 1) := fun h => hside ((hsame u v₀).mp h)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hbound : (Finset.univ.filter (fun i : Fin m => n - 1 ≤ i.1)).card ≤ n - 1 := by
          calc (Finset.univ.filter (fun i : Fin m => n - 1 ≤ i.1)).card
              ≤ (Finset.Ico (n - 1) m).card := by
                refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
                intro i hi
                exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩
            _ = m - (n - 1) := Nat.card_Ico _ _
            _ ≤ n - 1 := by omega
        rw [Finset.card_univ, Fintype.card_fin] at hinj
        omega

end Proof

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
  classical
  unfold F
  refine le_csSup ⟨n.choose 2, fun p hp => hp.1⟩ ⟨?_, ?_⟩
  · rw [Nat.choose_two_right]
    have h1 : (2 * n + 1) / 15 ≤ n / 2 := by omega
    have h2 : 2 * (n + (2 * n + 1) / 15) ≤ 3 * n := by omega
    have h3 : 3 * n ≤ n * (n - 1) := by
      have : 3 ≤ n - 1 := by omega
      nlinarith
    have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    omega
  · intro G hconn hedges
    unfold IsTriangleGood
    have hedges' : G.edgeFinset.card ≤ n + (2 * n + 1) / 15 := by
      have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hupper : SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G ≤ 2 * n - 1 :=
      Nat.sInf_le (hasRamsey_of_connected_sparse n hn n le_rfl G (Fintype.card_fin n) hconn hedges')
    have hlower : 2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G :=
      two_mul_sub_one_le_graphRamsey (by omega) G hconn
    omega

end Erdos1182
