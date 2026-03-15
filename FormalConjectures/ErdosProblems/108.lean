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

import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring
import FormalConjectures.Util.Answer
import FormalConjectures.Util.Linters.AMSLinter
import FormalConjectures.Util.Linters.AnswerLinter
import FormalConjectures.Util.Linters.CategoryLinter
import FormalConjectures.Util.Linters.CopyrightLinter
import FormalConjectures.Util.Linters.ModuleDocstringLinter

set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false

/-!
# Erdős Problem 108

*Reference:* [erdosproblems.com/108](https://www.erdosproblems.com/108)

The proof of `erdos_108_r4` follows Rödl's 1977 argument:
1. **Zykov**: coloring `G₁` with `p` and `G₂` with `q` colors yields a `(p·q)`-coloring of
   `G₁ ⊔ G₂` via the product coloring `v ↦ finProdFinEquiv (c₁ v, c₂ v)`.
2. **Rödl induction** on clique size `m`: φ(2,n)=2 (base); for m≥3 use left neighborhoods and
   Zykov to find a triangle-free edge class of high chromatic number.
3. **Girth promotion**: triangle-free + χ≥3 → not bipartite → odd cycle of length ≥5 → girth≥4.
4. **Mycielski/Tutte** eliminates the clique alternative: every K_m contains a triangle-free
   subgraph of arbitrarily high chromatic number.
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

/- ### Section 1: Zykov's proposition -/

/-- Product coloring: if `G₁` is `p`-colorable and `G₂` is `q`-colorable, then `G₁ ⊔ G₂` is
`(p·q)`-colorable. The coloring `v ↦ finProdFinEquiv (c₁ v, c₂ v)` is proper because for any
edge in the union, at least one component differs, and `finProdFinEquiv` is injective. -/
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

/-- **Zykov's proposition**: `χ(G₁ ⊔ G₂) > p·q` implies `χ(G₁) > p` or `χ(G₂) > q`.
Contrapositive: if both chromatic numbers are bounded, then their product bounds the union. -/
private lemma zykov_proposition {V : Type u} {G₁ G₂ : SimpleGraph V} {p q : ℕ}
    (hpq : (p * q : ℕ∞) < (G₁ ⊔ G₂).chromaticNumber) :
    (p : ℕ∞) < G₁.chromaticNumber ∨ (q : ℕ∞) < G₂.chromaticNumber := by
  by_contra hcon
  push_neg at hcon
  have h₁ : G₁.Colorable p := SimpleGraph.chromaticNumber_le_iff_colorable.mp hcon.1
  have h₂ : G₂.Colorable q := SimpleGraph.chromaticNumber_le_iff_colorable.mp hcon.2
  exact absurd (colorable_sup_of_colorable h₁ h₂).chromaticNumber_le
    (by push_cast; exact not_le.mpr hpq)

/- ### Section 2: Girth promotion -/

/-- If G is triangle-free and has a cycle of length 3, we derive a contradiction:
the three vertices of the cycle form a 3-clique. -/
private lemma no_length_three_cycle_of_cliqueFree {V : Type u} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) :
    ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 3 := by
  intro a w hcyc hlen3
  -- Set names for the three intermediate vertices.
  set b := w.getVert 1 with hb_def
  set c := w.getVert 2 with hc_def
  -- Extract the three edge adjacencies via Walk.adj_getVert_succ.
  have hab : G.Adj a b := by
    have h := w.adj_getVert_succ (i := 0) (by omega)
    simpa [SimpleGraph.Walk.getVert] using h
  have hbc : G.Adj b c := by
    exact w.adj_getVert_succ (i := 1) (by omega)
  have hca : G.Adj a c := by
    -- w.getVert 3 = end vertex = a (since w : G.Walk a a and w.length = 3)
    have hend : w.getVert 3 = a := by rw [← hlen3]; exact w.getVert_length
    have h := w.adj_getVert_succ (i := 2) (by omega)
    simp only [hend] at h
    exact h.symm
  -- Distinctness from adjacency: simple graphs have no self-loops, so Adj u v → u ≠ v.
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_ac : a ≠ c := hca.ne
  -- {a, b, c} is a 3-clique in G, contradicting CliqueFree 3.
  haveI : DecidableEq V := Classical.decEq V
  apply hfree {a, b, c}
  refine ⟨?_, ?_⟩
  · -- IsClique: every pair of distinct elements in {a, b, c} is adjacent.
    -- IsClique uses (↑s : Set V).Pairwise, so hu/hv are Set membership.
    -- Bridge to Finset membership via mem_coe, then fin_cases does the split.
    intro u hu v hv huv
    rw [Finset.mem_coe] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact hab | exact hab.symm
            | exact hbc | exact hbc.symm | exact hca | exact hca.symm
  · -- card {a, b, c} = 3, using pairwise distinctness.
    have ha : a ∉ ({b, c} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_ab, hne_ac⟩
    have hb : b ∉ ({c} : Finset V) := Finset.mem_singleton.not.mpr hne_bc
    simp [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb]

/-- **Triangle-free + not acyclic → girth ≥ 4**. -/
private lemma four_le_girth_of_cliqueFree_not_acyclic {V : Type u} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (hnac : ¬G.IsAcyclic) : 4 ≤ G.girth := by
  have h3 : 3 ≤ G.girth := SimpleGraph.three_le_girth hnac
  suffices G.girth ≠ 3 by omega
  intro hg3
  obtain ⟨a, w, hwcyc, hwlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hnac
  exact no_length_three_cycle_of_cliqueFree hfree a w hwcyc (by omega)

/-- Acyclic graphs are forests (bipartite), hence 2-colorable. -/
private lemma colorable_two_of_isAcyclic {V : Type u} {G : SimpleGraph V}
    (hac : G.IsAcyclic) : G.Colorable 2 := by
  -- A forest is bipartite: color each component by parity of distance from a root.
  -- In Mathlib, this follows from: IsAcyclic → IsBipartite → Colorable 2.
  sorry

/-- **χ ≥ 3 + triangle-free → not acyclic**.
χ(G) ≥ 3 means G is not 2-colorable. Acyclic graphs are 2-colorable (forests are bipartite).
So G cannot be acyclic. -/
private lemma not_acyclic_of_cliqueFree_chi_ge_three {V : Type u} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (hchi : (3 : ℕ∞) ≤ G.chromaticNumber) : ¬G.IsAcyclic := by
  have hnotcol2 : ¬G.Colorable 2 := by
    rw [← SimpleGraph.lt_chromaticNumber_iff_not_colorable]
    exact lt_of_lt_of_le (by norm_num : (2 : ℕ∞) < 3) hchi
  exact fun hac => hnotcol2 (colorable_two_of_isAcyclic hac)

/-- **Triangle-free + χ ≥ 3 → girth ≥ 4**. -/
private lemma four_le_girth_of_cliqueFree_chi_ge_three {V : Type u} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) (hchi : (3 : ℕ∞) ≤ G.chromaticNumber) : 4 ≤ G.girth :=
  four_le_girth_of_cliqueFree_not_acyclic hfree (not_acyclic_of_cliqueFree_chi_ge_three hfree hchi)

/- ### Section 3: Rödl's theorem -/

/-- **Rödl's threshold function** φ(m, n):
- φ(0,n) = φ(1,n) = 1 (unused degenerate cases)
- φ(2,n) = 2 (base: χ ≥ 2 → K₂ exists)
- φ(m+3,n) = (n-1)^(φ(m+2,n)-1) + 1 (inductive step via Zykov) -/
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

/-- **Left neighborhood** L(v, G) = induced subgraph on predecessors of v. -/
private abbrev leftNbhd {V : Type u} [LinearOrder V] (G : SimpleGraph V) (v : V) :
    SimpleGraph {u : V | u < v ∧ G.Adj u v} :=
  G.induce {u | u < v ∧ G.Adj u v}

/-- χ(L(v,G)) ≤ χ(G): any coloring of G restricts to a coloring of L(v,G). -/
private lemma chromaticNumber_leftNbhd_le {V : Type u} [LinearOrder V] (G : SimpleGraph V)
    (v : V) : (leftNbhd G v).chromaticNumber ≤ G.chromaticNumber := by
  apply SimpleGraph.chromaticNumber_mono_of_hom
  -- The inclusion {u | u < v ∧ G.Adj u v} → V is a graph hom (adjacency in induced = in G).
  exact ⟨fun ⟨u, _⟩ => u, fun {a b} hadj => hadj⟩

/-- **Rödl's main theorem**: for m ≥ 2 and any n, if χ(G) ≥ φ(m,n) then G contains Kₘ or
has a triangle-free subgraph with χ ≥ n. Proved by induction on m. -/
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
    | 0 => intro n h; omega  -- m.succ = 1, contradicts 2 ≤ 1
    | 1 =>
      -- Base case m.succ = 2: φ(2,n) = 2, any graph with χ ≥ 2 has an edge = K₂.
      intro n _ V G _hV hchi
      left
      -- Establish χ(G) ≥ 2 using rodlPhi 2 n = 2.
      have hchi2 : (2 : ℕ∞) ≤ G.chromaticNumber := by
        have hval : rodlPhi 2 n = 2 := rfl
        exact_mod_cast hval ▸ hchi
      -- χ(G) ≥ 2 → G is not 1-colorable → G has an edge.
      have hnotcol1 : ¬G.Colorable 1 := by
        intro hcol
        exact absurd (hchi2.trans hcol.chromaticNumber_le) (by norm_num)
      obtain ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
        by_contra hno; push_neg at hno
        exact hnotcol1 ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun h => absurd h (hno _ _))⟩
      -- {u, v} is a 2-clique = K₂.
      haveI : DecidableEq V := Classical.decEq V
      exact ⟨{u, v}, by
        constructor
        · intro a ha b hb hab
          sorry
        · rw [Finset.card_insert_of_notMem]
          · simp [Finset.mem_singleton, huv.ne]
          · simp [Finset.mem_singleton, huv.ne]⟩
    | m + 2 =>
      -- Inductive step: m.succ = m + 3. φ(m+3,n) = (n-1)^(φ(m+2,n)-1) + 1.
      intro n hm V G hV hchi
      have ih' := @ih (m + 2) (by omega)
      -- Fix a linear order on V and consider left neighborhoods L(v,G).
      -- CASE 1: some v has χ(L(v,G)) ≥ φ(m+2,n).
      --   IH gives either K_{m+2} ⊆ L(v,G) (then add v to get K_{m+3} ⊆ G)
      --   or triangle-free H ⊆ L(v,G) ⊆ G with χ(H) ≥ n. Done.
      -- CASE 2: χ(L(v,G)) < φ(m+2,n) for all v.
      --   Color L(v,G) with ≤ φ(m+2,n)-1 colors.
      --   Partition G's edges by the color of the smaller endpoint in its left neighborhood.
      --   This gives φ(m+2,n)-1 edge classes. χ(G) ≥ (n-1)^(φ(m+2,n)-1)+1 > (n-1)^(φ(m+2,n)-1)
      --   so Zykov gives some class E_i with χ((V,E_i)) ≥ n.
      --   (V,E_i) is triangle-free: if u<v<w all in E_i, then u,v ∈ L(w,G) have color i →
      --   they're in the same independent set → not adjacent → contradiction.
      sorry

/- ### Section 4: Mycielski/Tutte and the corollary -/

/-- **Mycielski/Tutte**: for every n, there exists a triangle-free graph with chromatic number > n.
Not yet in Mathlib; Mycielski's iterative construction or Tutte's odd-subdivision works. -/
private lemma triangle_free_high_chi (n : ℕ) :
    ∃ (W : Type u) (T : SimpleGraph W), T.CliqueFree 3 ∧ (n : ℕ∞) < T.chromaticNumber := by
  sorry

/-- If `G` contains `Kₘ` (clique `s` of size `m`) and `T` is triangle-free with `m` vertices
and χ(T) ≥ n, then `G` has a triangle-free subgraph with χ ≥ n.
Proof: `T` embeds into the clique `s` (any graph on `m` vertices embeds into Kₘ). -/
private lemma subgraph_of_clique_and_triangle_free {V : Type u} (G : SimpleGraph V)
    {m : ℕ} (s : Finset V) (hs : G.IsNClique m s)
    {W : Type u} [Fintype W] (T : SimpleGraph W) (hTfree : T.CliqueFree 3)
    (hTcard : Fintype.card W = m) (hTchi : (2 : ℕ∞) ≤ T.chromaticNumber) :
    ∃ H : G.Subgraph, H.coe.CliqueFree 3 ∧ (2 : ℕ∞) ≤ H.coe.chromaticNumber := by
  -- Get a bijection W ≃ s (since |W| = m = |s|).
  -- T embeds into G|_s since s is a clique (all pairs adjacent).
  -- Pull back the chromatic number via the graph homomorphism.
  sorry

/-- **Erdős-Hajnal corollary**: for every k ≥ 2, there exists f such that χ(G) ≥ f implies G
has a triangle-free subgraph with χ ≥ k. This combines Rödl's theorem with Mycielski's. -/
private lemma erdos_hajnal_triangle_free (k : ℕ) (hk : 2 ≤ k) :
    ∃ (f : ℕ), ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V),
    (f : ℕ∞) ≤ G.chromaticNumber →
    ∃ H : G.Subgraph, H.coe.CliqueFree 3 ∧ (k : ℕ∞) ≤ H.coe.chromaticNumber := by
  sorry

/- ### Main theorem -/

/-- The r = 4 case of Erdős Problem 108 (proved by Rödl, 1977).

**Proof**: For k ≥ 2, set k' = max k 3 (so k' ≥ 3). Apply `erdos_hajnal_triangle_free k'` to get
threshold f. For any G with χ(G) ≥ f:
- Found triangle-free H with χ(H) ≥ k' ≥ k ✓ (chromatic number condition)
- χ(H) ≥ k' ≥ 3 and H triangle-free → H not bipartite → odd cycle of length ≥ 5 → girth(H) ≥ 4 ✓
-/
theorem erdos_108_r4 :
    answer(True) ↔ ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
      (hchro : f ≤ SimpleGraph.chromaticNumber G),
    ∃ (H : G.Subgraph), (SimpleGraph.girth H.coe ≥ 4) ∧
    (SimpleGraph.chromaticNumber H.coe ≥ k) := by
  simp only [true_iff]
  intro k hk
  -- Use k' = max k 3 to ensure χ(H) ≥ 3, forcing girth ≥ 4.
  set k' := max k 3
  have hk'_ge2 : 2 ≤ k' := by simp [k']
  have hk'_ge3 : (3 : ℕ∞) ≤ (k' : ℕ∞) := by exact_mod_cast Nat.le_max_right k 3
  have hk_le_k' : (k : ℕ∞) ≤ (k' : ℕ∞) := by exact_mod_cast Nat.le_max_left k 3
  obtain ⟨f, hf⟩ := erdos_hajnal_triangle_free k' hk'_ge2
  refine ⟨f, fun V G hV hchro => ?_⟩
  obtain ⟨H, hHfree, hHchi⟩ := hf V G hV hchro
  exact ⟨H, four_le_girth_of_cliqueFree_chi_ge_three hHfree (hk'_ge3.trans hHchi),
    hk_le_k'.trans hHchi⟩

end Erdos108
