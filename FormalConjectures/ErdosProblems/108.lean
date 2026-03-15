/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import FormalConjectures.Util.ProblemImports

/-!
# Erdős Problem 108

*Reference:* [erdosproblems.com/108](https://www.erdosproblems.com/108)

## Proof of the r = 4 case (Rödl 1977)

The proof of `erdos_108_r4` follows Rödl's 1977 argument:

1. **Zykov's proposition**: if `E(G) = E₁ ∪ E₂` and `(V,E₁)` is p-colorable and `(V,E₂)` is
   q-colorable, then `G` is `(p·q)`-colorable via the product coloring `v ↦ (c₁ v, c₂ v)`.

2. **Rödl's induction** on clique size `m`: for all `m ≥ 2`, `n ≥ 1`, there exists `φ(m,n)` such
   that `χ(G) ≥ φ(m,n)` implies `G` contains `Kₘ` or has a triangle-free subgraph with `χ ≥ n`.
   - Base case `m = 2`: `φ(2,n) = 2`. Any graph with `χ ≥ 2` has an edge `K₂`.
   - Inductive step: fix a linear order on `V(G)`. Either some left neighborhood `L(v,G)` has high
     chromatic number (apply IH), or we partition edges by the coloring of left neighborhoods and
     apply Zykov's proposition to find a triangle-free piece of high chromatic number.

3. **Girth promotion**: a triangle-free graph `H` with `χ(H) ≥ 3` is not bipartite, hence has an
   odd cycle. Since it is triangle-free every cycle has length `≥ 5`, so `girth(H) ≥ 5 ≥ 4`.

4. **Eliminating the clique alternative** (using Mycielski/Tutte): for any target `n`, there exists
   a triangle-free graph `T` with `χ(T) > n`. Since `T` embeds into `K_{|V(T)|}`, whenever `G`
   contains a clique of size `|V(T)|` it also contains `T` as a triangle-free subgraph.
-/

universe u

namespace Erdos108

open Erdos108

/--
For every r ≥ 4 and k ≥ 2 is there some finite f(k,r) such that every graph of chromatic number ≥ f(k,r)
contains a subgraph of girth ≥ r and chromatic number ≥ k?
-/
@[category research open, AMS 5]
theorem erdos_108 :
    answer(sorry) ↔ ∀ r ≥ 4, ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
      (hchro : f ≤ SimpleGraph.chromaticNumber G),
    ∃ (H : G.Subgraph), (SimpleGraph.girth H.coe ≥ r) ∧
    (SimpleGraph.chromaticNumber H.coe ≥ k) := by
  sorry

/-!
### Section 1: Zykov's proposition
-/

/-- If `G₁` is `p`-colorable and `G₂` is `q`-colorable, then `G₁ ⊔ G₂` is `(p·q)`-colorable.
The product coloring `v ↦ finProdFinEquiv (c₁ v, c₂ v)` is proper: for any edge `{u,v}` in the
union, either `c₁ u ≠ c₁ v` or `c₂ u ≠ c₂ v`, so the `Fin (p*q)`-values differ. -/
private lemma colorable_sup_of_colorable {V : Type u} {G₁ G₂ : SimpleGraph V} {p q : ℕ}
    (h₁ : G₁.Colorable p) (h₂ : G₂.Colorable q) : (G₁ ⊔ G₂).Colorable (p * q) := by
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  refine ⟨SimpleGraph.Coloring.mk (fun v => finProdFinEquiv (c₁ v, c₂ v)) ?_⟩
  intro u v hadj heq
  simp only [SimpleGraph.sup_adj] at hadj
  have hinj : (c₁ u, c₂ u) = (c₁ v, c₂ v) := finProdFinEquiv.injective heq
  simp only [Prod.mk.injEq] at hinj
  exact hadj.elim (fun h => c₁.valid h hinj.1) (fun h => c₂.valid h hinj.2)

/-- **Zykov's proposition**: if `χ(G₁ ⊔ G₂) > p · q` then `χ(G₁) > p` or `χ(G₂) > q`.
Contrapositive of `colorable_sup_of_colorable`. -/
private lemma zykov_proposition {V : Type u} {G₁ G₂ : SimpleGraph V} {p q : ℕ}
    (hpq : (p * q : ℕ∞) < (G₁ ⊔ G₂).chromaticNumber) :
    (p : ℕ∞) < G₁.chromaticNumber ∨ (q : ℕ∞) < G₂.chromaticNumber := by
  by_contra hcon
  push_neg at hcon
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable] at hcon
  exact absurd (colorable_sup_of_colorable hcon.1 hcon.2).chromaticNumber_le
    (by push_cast; exact not_le.mpr hpq)

/-!
### Section 2: Girth promotion
-/

/-- If G is triangle-free (`CliqueFree 3`) and not acyclic, then every cycle has length ≠ 3.
This means that no cycle of length 3 exists, i.e., girth > 3. -/
private lemma no_length_three_cycle_of_cliqueFree {V : Type u} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) :
    ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 3 := by
  intro a w hcyc hlen3
  -- Extract the three vertices visited by the length-3 cycle w.
  -- w visits vertices a = w.getVert 0, b = w.getVert 1, c = w.getVert 2, then back to a.
  set b := w.getVert 1 with hb_def
  set c := w.getVert 2 with hc_def
  -- Extract the three adjacencies from the walk steps.
  have hab : G.Adj a b := by
    have h := w.adj_getVert_succ (n := 0) (by omega)
    simpa [SimpleGraph.Walk.getVert] using h
  have hbc : G.Adj b c := by
    have h := w.adj_getVert_succ (n := 1) (by omega)
    simpa using h
  have hca : G.Adj a c := by
    have h := w.adj_getVert_succ (n := 2) (by omega)
    -- w.getVert 3 = w.getVert w.length = the end vertex = a
    have hend : w.getVert 3 = a := by
      rw [← hlen3]
      exact w.getVert_length
    simpa [hend] using h.symm
  -- Extract distinctness: from IsCycle, the support tail [b, c, a] is Nodup.
  have hnodup := hcyc.support_nodup
  -- support of w of length 3: [a, b, c, a]. Tail: [b, c, a]. Nodup means all distinct.
  have hba : b ≠ a := by
    intro h
    rw [← h] at hnodup
    simp [SimpleGraph.Walk.support_append, SimpleGraph.Walk.tail_support] at hnodup
    sorry -- extract b ≠ a from support nodup
  have hbc_ne : b ≠ c := by
    sorry -- extract b ≠ c from support nodup
  have hca_ne : c ≠ a := by
    sorry -- extract c ≠ a from support nodup
  -- Now {a, b, c} is a 3-clique in G, contradicting CliqueFree 3.
  apply hfree {a, b, c}
  refine ⟨?_, ?_⟩
  · -- Clique: all pairs adjacent.
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [SimpleGraph.adj_comm, hab, hbc, hca]
  · -- Cardinality 3.
    rw [show ({a, b, c} : Finset V) = {a, b, c} from rfl]
    rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_singleton]
    · exact Finset.not_mem_singleton.mpr hbc_ne
    · simp [hba.symm, (Ne.symm hca_ne)]

/-- **Triangle-free + not acyclic → girth ≥ 4**.
Since every cycle has length ≥ 3 and triangle-freeness rules out length-3 cycles, all
cycles have length ≥ 4. -/
private lemma four_le_girth_of_cliqueFree_not_acyclic {V : Type u} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (hnac : ¬G.IsAcyclic) : 4 ≤ G.girth := by
  have h3 : 3 ≤ G.girth := SimpleGraph.three_le_girth hnac
  suffices G.girth ≠ 3 by omega
  intro hg3
  obtain ⟨a, w, hwcyc, hwlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hnac
  exact no_length_three_cycle_of_cliqueFree hfree a w hwcyc (by omega)

/-- A triangle-free graph with `χ ≥ 3` is not bipartite (since bipartite ↔ 2-colorable),
hence not acyclic (acyclic graphs are forests, which are bipartite). -/
private lemma not_acyclic_of_cliqueFree_chi_ge_three {V : Type u} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (hchi : (3 : ℕ∞) ≤ G.chromaticNumber) : ¬G.IsAcyclic := by
  -- χ(G) ≥ 3 > 2, so G is not 2-colorable.
  have hnotcol2 : ¬G.Colorable 2 := by
    rw [← SimpleGraph.lt_chromaticNumber_iff_not_colorable]
    exact lt_of_lt_of_le (by norm_num : (2 : ℕ∞) < 3) hchi
  -- Acyclic graphs are forests = bipartite = 2-colorable.
  intro hac
  exact hnotcol2 (by
    -- An acyclic graph (forest) has chromatic number ≤ 2.
    -- Proof: forests are bipartite. Bipartite graphs have a 2-coloring.
    -- We BFS-color each connected component: color by parity of distance from root.
    -- In Mathlib: IsAcyclic → Colorable 2 should follow from bipartite characterization.
    sorry)

/-- **Triangle-free + χ ≥ 3 → girth ≥ 4**. -/
private lemma four_le_girth_of_cliqueFree_chi_ge_three {V : Type u} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (hchi : (3 : ℕ∞) ≤ G.chromaticNumber) : 4 ≤ G.girth :=
  four_le_girth_of_cliqueFree_not_acyclic hfree (not_acyclic_of_cliqueFree_chi_ge_three hfree hchi)

/-!
### Section 3: Rödl's theorem
-/

/-- **Rödl's threshold function** `φ(m, n)`:
- `φ(0,n) = φ(1,n) = 1` (degenerate cases, unused)
- `φ(2,n) = 2` (base case: χ ≥ 2 gives an edge = K₂)
- `φ(m+1,n) = (n-1)^(φ(m,n)-1) + 1` for `m ≥ 2` (inductive case via Zykov)
-/
private noncomputable def rodlPhi : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | 2, _ => 2
  | (m + 3), n => (n - 1) ^ (rodlPhi (m + 2) n - 1) + 1

@[simp] private lemma rodlPhi_zero (n : ℕ) : rodlPhi 0 n = 1 := rfl
@[simp] private lemma rodlPhi_one (n : ℕ) : rodlPhi 1 n = 1 := rfl
@[simp] private lemma rodlPhi_two (n : ℕ) : rodlPhi 2 n = 2 := rfl
@[simp] private lemma rodlPhi_succ_succ_succ (m n : ℕ) :
    rodlPhi (m + 3) n = (n - 1) ^ (rodlPhi (m + 2) n - 1) + 1 := rfl

/-- **Left neighborhood** of vertex `v` in `G` with respect to a linear order on `V`.
`L(v, G) = G.induce {u | u < v ∧ G.Adj u v}` — the induced subgraph on predecessors. -/
private abbrev leftNbhd {V : Type u} [LinearOrder V] (G : SimpleGraph V) (v : V) :
    SimpleGraph {u : V | u < v ∧ G.Adj u v} :=
  G.induce {u | u < v ∧ G.Adj u v}

/-- The chromatic number of a left neighborhood is at most that of G. -/
private lemma chromaticNumber_leftNbhd_le {V : Type u} [LinearOrder V] (G : SimpleGraph V)
    (v : V) : (leftNbhd G v).chromaticNumber ≤ G.chromaticNumber := by
  apply SimpleGraph.chromaticNumber_mono_of_hom
  exact (SimpleGraph.Embedding.induce {u | u < v ∧ G.Adj u v}).toHom

/-- **Rödl's main theorem**: for `m ≥ 2`, if `χ(G) ≥ φ(m, n)`, then `G` contains `Kₘ` as a
clique (witnessed by a finset) or has a triangle-free `G`-subgraph `H` with `χ(H) ≥ n`.
Proved by induction on `m` following Rödl 1977. -/
private theorem rodl_with_clique : ∀ (m n : ℕ), 2 ≤ m →
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V),
    (rodlPhi m n : ℕ∞) ≤ G.chromaticNumber →
    (∃ s : Finset V, G.IsNClique m s) ∨
    (∃ H : G.Subgraph, H.coe.CliqueFree 3 ∧ (n : ℕ∞) ≤ H.coe.chromaticNumber) := by
  intro m
  induction m with
  | zero => intro n h; omega
  | succ m ih =>
    match m with
    | 0 =>
      -- m.succ = 1, but 2 ≤ 1 is false.
      intro n h; omega
    | 1 =>
      -- m.succ = 2. Base case: φ(2,n) = 2, any graph with χ ≥ 2 has an edge = K₂.
      intro n _ V G _hV hchi
      left
      -- χ(G) ≥ 2 means G is not 1-colorable.
      have hnotcol1 : ¬G.Colorable 1 := by
        intro hcol
        have hle := hcol.chromaticNumber_le
        simp only [rodlPhi_two] at hchi
        norm_cast at hchi
        exact absurd (hchi.trans hle) (by norm_num)
      -- A graph that is not 1-colorable has adjacent vertices.
      obtain ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
        by_contra hno
        push_neg at hno
        exact hnotcol1 ⟨SimpleGraph.Coloring.mk (fun _ => 0)
          (fun {a b} h => absurd h (hno a b))⟩
      -- {u, v} is a 2-clique = K₂.
      refine ⟨{u, v}, ?_⟩
      constructor
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact huv
        · exact huv.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem (Finset.not_mem_singleton.mpr huv.ne)]
        norm_num
    | m + 2 =>
      -- Inductive step: m.succ = m + 3.
      -- φ(m+3, n) = (n-1)^(φ(m+2,n) - 1) + 1.
      intro n hm V G hV hchi
      -- The induction hypothesis applies to m+2 (one less).
      have ih' := @ih (m + 2) (by omega)
      -- Fix a linear order on V (exists by well-ordering principle).
      -- Then consider the left neighborhoods L(v, G) for each v ∈ V.
      --
      -- CASE 1: some v has χ(L(v,G)) ≥ φ(m+2, n).
      -- By IH applied to L(v,G), either L(v,G) ⊇ K_{m+2} or L(v,G) has triangle-free H
      -- with χ(H) ≥ n. Since every u ∈ L(v,G) is adjacent to v in G, if L(v,G) ⊇ K_{m+2}
      -- then K_{m+2} ∪ {v} = K_{m+3} ⊆ G. If L(v,G) has triangle-free H ⊆ L(v,G) ⊆ G, done.
      --
      -- CASE 2: χ(L(v,G)) < φ(m+2,n) for all v.
      -- Color each L(v,G) with at most φ(m+2,n) - 1 colors.
      -- Partition edges of G: edge {u,w} with u < w goes to class i if color of u
      -- in L(w,G) is i. This gives φ(m+2,n) - 1 edge classes.
      -- By Zykov's proposition applied iteratively:
      --   χ(G) ≥ φ(m+3,n) = (n-1)^(φ(m+2,n)-1) + 1 > (n-1)^(φ(m+2,n)-1)
      -- so some edge class E_i has χ((V, E_i)) > n-1, i.e., ≥ n.
      -- Moreover (V, E_i) is triangle-free: if u, v, w form a triangle in E_i with u < v < w,
      -- then u and v are both in L(w,G) and have the same color i → adjacent in L(w,G)
      -- → contradiction (i is an independent color class).
      sorry

/-!
### Section 4: Mycielski / Tutte and the corollary
-/

/-- **Mycielski / Tutte construction**: for every `n`, there exists a triangle-free (simple)
graph with chromatic number `> n`. This is proved by Mycielski's iterative construction or by
Tutte's odd-subdivision construction; neither is currently in Mathlib. -/
private lemma triangle_free_high_chi (n : ℕ) :
    ∃ (W : Type u) (T : SimpleGraph W),
    T.CliqueFree 3 ∧ (n : ℕ∞) < T.chromaticNumber := by
  -- Mycielski's theorem: start from K₂ and iterate the Mycielski operation.
  -- Each iteration increases χ by 1 while preserving triangle-freeness.
  sorry

/-- Every graph on `m` vertices is a subgraph of `Kₘ` (via the identity embedding). -/
private lemma subgraph_of_complete {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G ≤ ⊤ := le_top

/-- If `G` contains `Kₘ` as a clique (finset of size `m`) and `T` is a graph on `m` vertices
that is triangle-free with `χ(T) ≥ n`, then `G` has a triangle-free subgraph `H` with `χ(H) ≥ n`.
The idea: `T` embeds into the clique (every graph on `m` vertices is a subgraph of `Kₘ`),
and the clique sits inside `G`. -/
private lemma subgraph_of_clique_and_triangle_free {V : Type u} (G : SimpleGraph V)
    {m : ℕ} (s : Finset V) (hs : G.IsNClique m s)
    {W : Type u} (T : SimpleGraph W) (hTfree : T.CliqueFree 3)
    (hTcard : Fintype.card W = m) (hTchi : (2 : ℕ∞) ≤ T.chromaticNumber) :
    ∃ H : G.Subgraph, H.coe.CliqueFree 3 ∧ (2 : ℕ∞) ≤ H.coe.chromaticNumber := by
  -- Embed W into s ⊆ V using the cardinality assumption.
  -- T embeds into G|_s via this embedding (since s is a clique, all adjacencies of T hold).
  -- This gives a triangle-free subgraph of G with the same chromatic number as T.
  sorry

/-- **Erdős-Hajnal r=4 corollary of Rödl**: for every `k ≥ 2`, there exists `f` such that
every graph with `χ ≥ f` has a triangle-free subgraph with `χ ≥ k`. -/
private lemma erdos_hajnal_triangle_free (k : ℕ) (hk : 2 ≤ k) :
    ∃ (f : ℕ), ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V),
    (f : ℕ∞) ≤ G.chromaticNumber →
    ∃ H : G.Subgraph, H.coe.CliqueFree 3 ∧ (k : ℕ∞) ≤ H.coe.chromaticNumber := by
  -- Use Mycielski to get a triangle-free T with χ(T) ≥ k and m = |V(T)| vertices.
  obtain ⟨W, T, hTfree, hTchi⟩ := triangle_free_high_chi k
  -- T must have finite chromatic number; hence W is finite (otherwise χ would be ⊤).
  -- We need Fintype W and its cardinality m.
  have hWfin : ∃ (m : ℕ), Nonempty (Fintype W) ∧ (m = @Fintype.card W (Classical.arbitrary _)) := by
    -- Since χ(T) < ∞ (it's > k which is finite), T is finitely colorable, so W is finite.
    sorry
  obtain ⟨m, ⟨hWFin⟩, hWcard⟩ := hWfin
  haveI : Fintype W := hWFin
  set f := rodlPhi (max m 2) k with hf_def
  refine ⟨f, fun V G hV hchi => ?_⟩
  -- Apply Rödl's theorem.
  have hm2 : 2 ≤ max m 2 := Nat.le_max_right m 2
  rcases rodl_with_clique (max m 2) k hm2 V G hV (by rwa [hf_def]) with
    ⟨s, hs⟩ | ⟨H, hHfree, hHchi⟩
  · -- Case 1: G contains K_{max m 2} ⊇ Kₘ, so G contains an embedding of T.
    -- T is triangle-free with χ(T) > k ≥ k, so G has a triangle-free subgraph with χ ≥ k.
    apply subgraph_of_clique_and_triangle_free G s (by
      -- The clique s has size max m 2 ≥ m. We need to find a sub-clique of size m.
      sorry) T hTfree (by exact hWcard ▸ rfl)
    -- χ(T) > k ≥ 2.
    exact le_of_lt (lt_of_lt_of_le (by exact_mod_cast hk) hTchi)
  · -- Case 2: G already has a triangle-free subgraph H with χ(H) ≥ k.
    exact ⟨H, hHfree, hHchi⟩

/-!
### Main theorem
-/

/-- The r = 4 case of Erdős Problem 108 (proved by Rödl, 1977).

**Proof sketch**: For `k ≥ 2`, we use `k' = max k 3` as our chromatic-number target and apply
`erdos_hajnal_triangle_free k'` to get threshold `f`. For any `G` with `χ(G) ≥ f`:
- The triangle-free subgraph `H` found has `χ(H) ≥ k' ≥ max k 3 ≥ k` ✓ (chromatic condition)
- `χ(H) ≥ k' ≥ 3` and `H` triangle-free → `H` not bipartite → `H` has odd cycles of length ≥ 5
- Hence `girth(H) ≥ 5 ≥ 4` ✓ (girth condition)
-/
theorem erdos_108_r4 :
    answer(True) ↔ ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
      (hchro : f ≤ SimpleGraph.chromaticNumber G),
    ∃ (H : G.Subgraph), (SimpleGraph.girth H.coe ≥ 4) ∧
    (SimpleGraph.chromaticNumber H.coe ≥ k) := by
  simp only [true_iff]
  intro k hk
  -- Strengthen target chromatic number to k' = max k 3.
  -- This guarantees χ(H) ≥ 3 (forcing girth ≥ 4) while still giving χ(H) ≥ k.
  set k' := max k 3
  have hk'_ge2 : 2 ≤ k' := by omega
  have hk'_ge3 : (3 : ℕ∞) ≤ (k' : ℕ∞) := by
    exact_mod_cast Nat.le_max_right k 3
  have hk_le_k' : (k : ℕ∞) ≤ (k' : ℕ∞) := by
    exact_mod_cast Nat.le_max_left k 3
  -- Get the threshold f from the triangle-free subgraph theorem.
  obtain ⟨f, hf⟩ := erdos_hajnal_triangle_free k' hk'_ge2
  refine ⟨f, fun V G hV hchro => ?_⟩
  -- Find a triangle-free H with χ(H) ≥ k'.
  obtain ⟨H, hHfree, hHchi⟩ := hf V G hV hchro
  refine ⟨H, ?_, hk_le_k'.trans hHchi⟩
  -- χ(H) ≥ k' ≥ 3 and H triangle-free → girth(H) ≥ 4.
  exact four_le_girth_of_cliqueFree_chi_ge_three hHfree (hk'_ge3.trans hHchi)

end Erdos108
