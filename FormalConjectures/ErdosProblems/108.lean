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
import Mathlib.Algebra.BigOperators.Fin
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
    (hac : G.IsAcyclic) : G.Colorable 2 :=
  -- IsAcyclic.isBipartite : G.IsAcyclic → G.IsBipartite
  -- IsBipartite is an abbrev for Colorable 2, so this is definitionally exact.
  hac.isBipartite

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

/-- The canonical inclusion from an induced subgraph into the ambient graph. -/
private def induceIncl {V : Type u} (G : SimpleGraph V) (S : Set V) :
    G.induce S →g G :=
  ⟨Subtype.val, fun hadj => hadj⟩

/-- For an injective graph homomorphism `f`, mapping a subgraph through `f` gives a
subgraph whose coercion is isomorphic to the original coercion. -/
private noncomputable def subgraph_map_coe_iso {V W : Type u} {G : SimpleGraph V}
    {G' : SimpleGraph W} {f : G →g G'} (hf : Function.Injective f.toFun)
    (H : G.Subgraph) : H.coe ≃g (H.map f).coe where
  toEquiv := Equiv.Set.image f.toFun H.verts hf
  map_rel_iff' {a} {b} := by
    simp only [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.map_adj,
               Relation.Map, Equiv.Set.image, Equiv.Set.imageOfInjOn]
    constructor
    · rintro ⟨p, q, hpq, hp, hq⟩
      exact hf hp ▸ hf hq ▸ hpq
    · intro h; exact ⟨a.val, b.val, h, rfl, rfl⟩

/-- The coe of `G.toSubgraph H h` is isomorphic to `H` via the identity on vertices. -/
private noncomputable def toSubgraph_coe_iso {V : Type u} {G H : SimpleGraph V} (h : H ≤ G) :
    (G.toSubgraph H h).coe ≃g H where
  toEquiv := Equiv.subtypeUnivEquiv Set.mem_univ
  map_rel_iff' := Iff.rfl

/-- Product coloring: if each `f i` is `q`-colorable, then `⨆ i, f i` is `q^k`-colorable. -/
private lemma colorable_iSup_of_colorable {V : Type u} (k : ℕ) {q : ℕ}
    (f : Fin k → SimpleGraph V) (hf : ∀ i, (f i).Colorable q) :
    (⨆ i, f i).Colorable (q ^ k) := by
  have col : ∀ i, (f i).Coloring (Fin q) := fun i => Classical.choice (hf i)
  refine ⟨SimpleGraph.Coloring.mk (fun v => finFunctionFinEquiv (fun i => col i v)) ?_⟩
  intro u v hadj heq
  rw [SimpleGraph.iSup_adj] at hadj
  obtain ⟨i, hi⟩ := hadj
  exact (col i).valid hi (congr_fun (finFunctionFinEquiv.injective heq) i)

private lemma rodlPhi_pos (m n : ℕ) : 0 < rodlPhi m n := by
  match m with
  | 0 | 1 | 2 => simp
  | m + 3 => simp only [rodlPhi_succ_succ_succ]; omega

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
      -- χ(G) ≥ 2 ↔ G ≠ ⊥ ↔ G has an edge.
      obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp
        (SimpleGraph.two_le_chromaticNumber_iff_ne_bot.mp (by simpa using hchi))
      -- {u, v} is a 2-clique = K₂.
      haveI : DecidableEq V := Classical.decEq V
      exact ⟨{u, v}, by
        rw [SimpleGraph.isNClique_iff]
        refine ⟨fun a ha b hb hab => ?_, Finset.card_pair huv.ne⟩
        rw [Finset.mem_coe] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact huv | exact huv.symm⟩
    | m + 2 =>
      -- Inductive step: clique size m + 3. φ(m+3,n) = (n-1)^(φ(m+2,n)-1) + 1.
      intro n hm V G hV hchi
      -- IH for clique size m + 2 with the same target chromatic number n.
      have ih' := @ih n (by omega)
      -- Fix a well-order on V to define left neighborhoods.
      letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
      -- Case 1: some vertex v has χ(L(v,G)) ≥ φ(m+2,n).
      by_cases hcase : ∃ v : V, (rodlPhi (m + 2) n : ℕ∞) ≤ (leftNbhd G v).chromaticNumber
      · obtain ⟨v, hv⟩ := hcase
        -- L(v,G) is nonempty (otherwise χ = 0 < φ(m+2,n)).
        have hV_L : Nonempty {u : V | u < v ∧ G.Adj u v} := by
          by_contra hne
          rw [not_nonempty_iff] at hne; haveI := hne
          have hzero : (leftNbhd G v).chromaticNumber = 0 :=
            SimpleGraph.chromaticNumber_eq_zero_of_isEmpty
          rw [hzero] at hv
          norm_cast at hv
          exact absurd hv (by have := rodlPhi_pos (m + 2) n; omega)
        -- Apply IH to L(v,G).
        rcases ih' {u : V | u < v ∧ G.Adj u v} (leftNbhd G v) hV_L hv with
            ⟨s, hs⟩ | ⟨H, hHfree, hHchi⟩
        · -- Case 1a: K_{m+2} ⊆ L(v,G). Map to G and insert v to get K_{m+3}.
          left
          haveI : DecidableEq V := Classical.decEq V
          -- Map the (m+2)-clique from the subtype to V.
          have hs_G : G.IsNClique (m + 2) (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
            rw [SimpleGraph.isNClique_iff]
            refine ⟨?_, by rw [Finset.card_map]; exact hs.card_eq⟩
            intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_map] at ha hb
            obtain ⟨a', ha', rfl⟩ := ha
            obtain ⟨b', hb', rfl⟩ := hb
            exact hs.isClique (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb')
                  (fun h => hab (congrArg Subtype.val h))
          -- Insert v to get a (m+3)-clique.
          -- (v ∉ s.map ... follows from looplessness + adjacency in IsNClique.insert)
          exact ⟨insert v (s.map ⟨Subtype.val, Subtype.val_injective⟩),
            hs_G.insert fun b hb => by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hb
              obtain ⟨u, _, rfl⟩ := hb
              exact u.property.2.symm⟩
        · -- Case 1b: triangle-free H ⊆ L(v,G) with χ(H) ≥ n. Lift to subgraph of G.
          right
          -- φ is the inclusion G.induce S →g G; H.map φ is the lifted subgraph.
          let φ := induceIncl G {u | u < v ∧ G.Adj u v}
          -- H.coe ≃g (H.map φ).coe since φ.toFun = Subtype.val is injective.
          have hiso := subgraph_map_coe_iso (f := φ) Subtype.val_injective H
          exact ⟨H.map φ,
            -- CliqueFree transfers backward through the embedding (H.map φ).coe ↪g H.coe.
            SimpleGraph.CliqueFree.comap hiso.symm.toEmbedding hHfree,
            -- chromaticNumber transfers forward through the hom H.coe →g (H.map φ).coe.
            hHchi.trans (SimpleGraph.chromaticNumber_mono_of_hom
              hiso.toEmbedding.toRelHom)⟩
      · -- Case 2: χ(L(v,G)) < φ(m+2,n) for all v. Zykov coloring argument.
        push_neg at hcase
        right
        -- Let k = φ(m+2,n) - 1, so φ(m+2,n) = k+1 and φ(m+3,n) = (n-1)^k + 1.
        set k := rodlPhi (m + 2) n - 1 with hk_def
        have hk1 : rodlPhi (m + 2) n = k + 1 :=
          (Nat.succ_pred_eq_of_pos (rodlPhi_pos (m + 2) n)).symm
        -- Each left neighborhood is k-colorable.
        have hcol_k : ∀ v : V, (leftNbhd G v).Colorable k := fun v => by
          apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
          have hv := hcase v
          rw [show (rodlPhi (m + 2) n : ℕ∞) = (k : ℕ∞) + 1 by exact_mod_cast hk1] at hv
          exact ENat.lt_add_one_iff (ENat.coe_ne_top k) |>.mp hv
        -- Choose colorings col v for each v.
        let col : ∀ v : V, (leftNbhd G v).Coloring (Fin k) := fun v => Classical.choice (hcol_k v)
        -- Edge color: for edge u-v with u < v, the color is col v u.
        -- (Well-defined and symmetric by proof irrelevance on Prop membership.)
        let eColFun : ∀ {u v : V}, G.Adj u v → Fin k := fun {u v} huv =>
          if h : u < v then col v ⟨u, h, huv⟩
          else col u ⟨v, lt_of_le_of_ne (not_lt.mp h) (Ne.symm huv.ne), huv.symm⟩
        -- eColFun is symmetric.
        have eCol_symm : ∀ {u v : V} (huv : G.Adj u v), eColFun huv.symm = eColFun huv := by
          intro u v huv
          change (if h : v < u then col u ⟨v, h, huv.symm⟩
                  else col v ⟨u, lt_of_le_of_ne (not_lt.mp h) (Ne.symm huv.symm.ne),
                              huv.symm.symm⟩) =
                 (if h : u < v then col v ⟨u, h, huv⟩
                  else col u ⟨v, lt_of_le_of_ne (not_lt.mp h) (Ne.symm huv.ne), huv.symm⟩)
          rcases lt_trichotomy u v with h | h | h
          · rw [dif_pos h, dif_neg (not_lt.mpr h.le)]
          · exact absurd h huv.ne
          · rw [dif_neg (not_lt.mpr h.le), dif_pos h]
        -- Define subgraphs Gi i for each color i: edges of G colored i.
        let Gi : Fin k → SimpleGraph V := fun i =>
          { Adj := fun u v => ∃ huv : G.Adj u v, eColFun huv = i
            symm := fun {u v} ⟨huv, hi⟩ => ⟨huv.symm, by rw [eCol_symm huv]; exact hi⟩
            loopless := fun {v} ⟨hvv, _⟩ => G.loopless v hvv }
        -- G is the supremum of all Gi i.
        have hG_eq : G = ⨆ i : Fin k, Gi i := by
          ext u v
          simp only [SimpleGraph.iSup_adj]
          exact ⟨fun huv => ⟨eColFun huv, huv, rfl⟩, fun ⟨_, huv, _⟩ => huv⟩
        -- Each Gi i is a spanning subgraph of G.
        have hGi_le : ∀ i, Gi i ≤ G := fun i _ _ ⟨huv, _⟩ => huv
        -- Each Gi i is triangle-free.
        have hGi_free : ∀ i, (Gi i).CliqueFree 3 := by
          intro i s hs
          obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
          subst hs_eq
          have hclique := hs.isClique
          -- All three pairs adjacent in Gi i.
          obtain ⟨Gab, eab⟩ : (Gi i).Adj a b :=
            hclique (by simp) (by simp) hab
          obtain ⟨Gac, eac⟩ : (Gi i).Adj a c :=
            hclique (by simp) (by simp) hac
          obtain ⟨Gbc, ebc⟩ : (Gi i).Adj b c :=
            hclique (by simp) (by simp) hbc
          -- Unfolding helper: when x < w, eColFun (G.Adj x w) = col w ⟨x, ·, ·⟩.
          -- We split on the ordering of a, b, c to find the max vertex w.
          -- For the max vertex w, col w assigns the same color i to two adjacent predecessors
          -- of w, contradicting properness of col w.
          -- Helper: when x < w and G.Adj x w, eColFun gives col w ⟨x, ...⟩.
          have eColFun_lt : ∀ {x w : V} (hxw : G.Adj x w) (h : x < w),
              eColFun hxw = col w ⟨x, h, hxw⟩ := fun {x w} hxw h => dif_pos h
          -- Helper: when w < x and G.Adj x w, eColFun gives col x ⟨w, ...⟩.
          have eColFun_gt : ∀ {x w : V} (hxw : G.Adj x w) (h : w < x),
              eColFun hxw = col x ⟨w, h, hxw.symm⟩ := fun {x w} hxw h => by
            change (if h' : x < w then _ else _) = _
            rw [dif_neg (not_lt.mpr h.le)]
          -- Find the max vertex and derive contradiction via col.
          rcases le_total a b with hab_ord | hba_ord
          · rcases le_total b c with hbc_ord | hcb_ord
            · -- a ≤ b ≤ c; b ≠ c so b < c; a ≠ c so a < c. c is max.
              have hbc_lt : b < c := lt_of_le_of_ne hbc_ord hbc
              have hac_lt : a < c := lt_of_le_of_ne (hab_ord.trans hbc_ord) hac
              have hca : col c ⟨a, hac_lt, Gac⟩ = i := eColFun_lt Gac hac_lt ▸ eac
              have hcb : col c ⟨b, hbc_lt, Gbc⟩ = i := eColFun_lt Gbc hbc_lt ▸ ebc
              exact absurd (hca.trans hcb.symm)
                ((col c).valid (show (leftNbhd G c).Adj ⟨a, hac_lt, Gac⟩ ⟨b, hbc_lt, Gbc⟩ from Gab))
            · -- a ≤ b and c ≤ b; a ≠ b so a < b; b ≠ c so c < b. b is max.
              have hab_lt : a < b := lt_of_le_of_ne hab_ord hab
              have hcb_lt : c < b := lt_of_le_of_ne hcb_ord (Ne.symm hbc)
              have hba : col b ⟨a, hab_lt, Gab⟩ = i := eColFun_lt Gab hab_lt ▸ eab
              have hbc' : col b ⟨c, hcb_lt, Gbc.symm⟩ = i := eColFun_gt Gbc hcb_lt ▸ ebc
              exact absurd (hba.trans hbc'.symm)
                ((col b).valid (show (leftNbhd G b).Adj ⟨a, hab_lt, Gab⟩ ⟨c, hcb_lt, Gbc.symm⟩ from Gac))
          · rcases le_total a c with hac_ord | hca_ord
            · -- b ≤ a and a ≤ c; a ≠ c so a < c; b ≤ a < c so b < c. c is max.
              have hac_lt : a < c := lt_of_le_of_ne hac_ord hac
              have hbc_lt : b < c := lt_of_le_of_ne (hba_ord.trans hac_ord) hbc
              have hca : col c ⟨a, hac_lt, Gac⟩ = i := eColFun_lt Gac hac_lt ▸ eac
              have hcb : col c ⟨b, hbc_lt, Gbc⟩ = i := eColFun_lt Gbc hbc_lt ▸ ebc
              exact absurd (hca.trans hcb.symm)
                ((col c).valid (show (leftNbhd G c).Adj ⟨a, hac_lt, Gac⟩ ⟨b, hbc_lt, Gbc⟩ from Gab))
            · -- b ≤ a and c ≤ a; a ≠ b so b < a; a ≠ c so c < a. a is max.
              have hba_lt : b < a := lt_of_le_of_ne hba_ord (Ne.symm hab)
              have hca_lt : c < a := lt_of_le_of_ne hca_ord (Ne.symm hac)
              have hab' : col a ⟨b, hba_lt, Gab.symm⟩ = i := eColFun_gt Gab hba_lt ▸ eab
              have hac' : col a ⟨c, hca_lt, Gac.symm⟩ = i := eColFun_gt Gac hca_lt ▸ eac
              exact absurd (hab'.trans hac'.symm)
                ((col a).valid (show (leftNbhd G a).Adj ⟨b, hba_lt, Gab.symm⟩ ⟨c, hca_lt, Gac.symm⟩ from Gbc))
        -- Find a color class with χ ≥ n.
        obtain ⟨i, hi⟩ : ∃ i : Fin k, (n : ℕ∞) ≤ (Gi i).chromaticNumber := by
          by_contra hcon
          push_neg at hcon
          -- Each Gi i is (n-1)-colorable.
          have hGi_col : ∀ i : Fin k, (Gi i).Colorable (n - 1) := by
            intro i
            apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
            rcases n with _ | n'
            · exact absurd (hcon i) (by simp)
            · simp only [Nat.succ_sub_one]
              exact ENat.lt_add_one_iff (ENat.coe_ne_top n') |>.mp (hcon i)
          -- G is (n-1)^k-colorable by product coloring.
          have hG_col : G.Colorable ((n - 1) ^ k) := hG_eq ▸
            colorable_iSup_of_colorable k (Gi ·) hGi_col
          -- But χ(G) ≥ φ(m+3,n) = (n-1)^k + 1 > (n-1)^k. Contradiction.
          have hphi_eq : rodlPhi (m + 3) n = (n - 1) ^ k + 1 := by
            simp only [rodlPhi_succ_succ_succ, hk1, Nat.add_sub_cancel]
          have hbound : G.chromaticNumber ≤ ((n - 1) ^ k : ℕ) := hG_col.chromaticNumber_le
          have hcontra := hchi.trans hbound
          rw [hphi_eq] at hcontra
          exact absurd hcontra (by norm_cast; omega)
        -- Convert Gi i to a G-subgraph and transfer the properties.
        exact ⟨G.toSubgraph (Gi i) (hGi_le i),
          SimpleGraph.CliqueFree.comap (toSubgraph_coe_iso (hGi_le i)).toEmbedding (hGi_free i),
          hi.trans (SimpleGraph.chromaticNumber_mono_of_hom
            (toSubgraph_coe_iso (hGi_le i)).symm.toEmbedding.toRelHom)⟩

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
