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

/-- **Mycielski graph**: given a simple graph G on V, the Mycielski graph on V ⊕ V ⊕ Unit
extends G by adding shadow vertices and a special vertex w.
- Original vertices keep their adjacency.
- Shadow(v) is adjacent to all original neighbors of v.
- All shadows are adjacent to the special vertex w. -/
private def mycielskiAdj {V : Type*} (G : SimpleGraph V) :
    (V ⊕ V ⊕ Unit) → (V ⊕ V ⊕ Unit) → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr (Sum.inl v) => G.Adj v u
  | Sum.inr (Sum.inl v), Sum.inl u => G.Adj v u
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => True
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => True
  | _, _ => False

private lemma mycielskiAdj_symm {V : Type*} {G : SimpleGraph V} (x y : V ⊕ V ⊕ Unit) :
    mycielskiAdj G x y → mycielskiAdj G y x := by
  intro h
  match x, y, h with
  | Sum.inl u, Sum.inl v, h => exact G.symm h
  | Sum.inl u, Sum.inr (Sum.inl v), h => exact h
  | Sum.inr (Sum.inl v), Sum.inl u, h => exact h
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()), _ => trivial
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _), _ => trivial

private lemma mycielskiAdj_loopless {V : Type*} {G : SimpleGraph V} (x : V ⊕ V ⊕ Unit) :
    ¬mycielskiAdj G x x := by
  match x with
  | Sum.inl v => exact G.loopless v
  | Sum.inr (Sum.inl _) => exact False.elim
  | Sum.inr (Sum.inr ()) => exact False.elim

private def mycielski {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj := mycielskiAdj G
  symm _ _ := mycielskiAdj_symm _ _
  loopless _ := mycielskiAdj_loopless _

-- Helper lemmas for mycielski adjacency
private lemma mycielski_adj_inl_inl {V : Type*} {G : SimpleGraph V} {u v : V} :
    (mycielski G).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

private lemma mycielski_adj_inl_shadow {V : Type*} {G : SimpleGraph V} {u v : V} :
    (mycielski G).Adj (Sum.inl u) (Sum.inr (Sum.inl v)) ↔ G.Adj v u := Iff.rfl

private lemma mycielski_adj_shadow_inl {V : Type*} {G : SimpleGraph V} {v u : V} :
    (mycielski G).Adj (Sum.inr (Sum.inl v)) (Sum.inl u) ↔ G.Adj v u := Iff.rfl

private lemma mycielski_adj_shadow_w {V : Type*} {G : SimpleGraph V} {v : V} :
    (mycielski G).Adj (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr ())) ↔ True := Iff.rfl

private lemma mycielski_adj_w_shadow {V : Type*} {G : SimpleGraph V} {v : V} :
    (mycielski G).Adj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl v)) ↔ True := Iff.rfl

private lemma mycielski_not_adj_shadow_shadow {V : Type*} {G : SimpleGraph V} {u v : V} :
    ¬(mycielski G).Adj (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inl v)) := False.elim

private lemma mycielski_not_adj_w_inl {V : Type*} {G : SimpleGraph V} {v : V} :
    ¬(mycielski G).Adj (Sum.inr (Sum.inr ())) (Sum.inl v) := False.elim

private lemma mycielski_not_adj_inl_w {V : Type*} {G : SimpleGraph V} {v : V} :
    ¬(mycielski G).Adj (Sum.inl v) (Sum.inr (Sum.inr ())) := False.elim

/-- The Mycielski construction preserves triangle-freeness. -/
private lemma mycielski_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) : (mycielski G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
  subst hs_eq
  have hcliq := hs.isClique
  have h1 : (mycielski G).Adj a b := hcliq (by simp) (by simp) hab
  have h2 : (mycielski G).Adj a c := hcliq (by simp) (by simp) hac
  have h3 : (mycielski G).Adj b c := hcliq (by simp) (by simp) hbc
  -- Helper to build 3-cliques in G from three pairwise-adjacent G-vertices
  have mk_clique : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
      G.Adj x y → G.Adj x z → G.Adj y z → False := by
    intro x y z hxy hxz hyz hgxy hgxz hgyz
    apply hG {x, y, z}
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro p hp q hq hpq
      rw [Finset.mem_coe] at hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | exact hgxy | exact hgxy.symm
              | exact hgxz | exact hgxz.symm | exact hgyz | exact hgyz.symm
    · simp [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
            hxy, hxz, hyz]
  -- Exhaustive case analysis.
  -- After matching, mycielskiAdj reduces: inl-inl to G.Adj, inl-shadow to G.Adj,
  -- shadow-shadow to False, w-inl to False, shadow-w to True.
  match a, b, c, h1, h2, h3 with
  | Sum.inl u₁, Sum.inl u₂, Sum.inl u₃, h1, h2, h3 =>
    exact mk_clique u₁ u₂ u₃
      (fun h => hab (congrArg _ h)) (fun h => hac (congrArg _ h)) (fun h => hbc (congrArg _ h))
      h1 h2 h3
  | Sum.inl u₁, Sum.inl u₂, Sum.inr (Sum.inl v₃), h1, h2, h3 =>
    -- After match reduction: h1 : G.Adj u₁ u₂, h2 : G.Adj v₃ u₁, h3 : G.Adj v₃ u₂
    have g2 : G.Adj v₃ u₁ := h2
    have g3 : G.Adj v₃ u₂ := h3
    exact mk_clique u₁ u₂ v₃
      (fun h => hab (congrArg _ h))
      (fun h => by subst h; exact G.loopless u₁ g2)
      (fun h => by subst h; exact G.loopless u₂ g3)
      h1 g2.symm g3.symm
  | Sum.inl u₁, Sum.inr (Sum.inl v₂), Sum.inl u₃, h1, h2, h3 =>
    have g1 : G.Adj v₂ u₁ := h1
    have g3 : G.Adj v₂ u₃ := h3
    exact mk_clique u₁ v₂ u₃
      (fun h => by subst h; exact G.loopless u₁ g1)
      (fun h => hac (congrArg _ h))
      (fun h => by subst h; exact G.loopless v₂ g3)
      g1.symm h2 g3
  | Sum.inr (Sum.inl v₁), Sum.inl u₂, Sum.inl u₃, h1, h2, h3 =>
    have g1 : G.Adj v₁ u₂ := h1
    have g2 : G.Adj v₁ u₃ := h2
    exact mk_clique v₁ u₂ u₃
      (fun h => by subst h; exact G.loopless v₁ g1)
      (fun h => by subst h; exact G.loopless v₁ g2)
      (fun h => hbc (congrArg _ h))
      g1 g2 h3
  -- Two shadows are never adjacent (mycielskiAdj reduces to False)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), _, h1, _, _ => exact h1.elim
  | Sum.inr (Sum.inl _), _, Sum.inr (Sum.inl _), _, h2, _ =>
    exact (show False from h2).elim
  | Sum.inl _, Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), _, _, h3 => exact h3.elim
  -- w is not adjacent to originals (mycielskiAdj reduces to False)
  | Sum.inr (Sum.inr ()), Sum.inl _, _, h1, _, _ => exact h1.elim
  | Sum.inl _, Sum.inr (Sum.inr ()), _, h1, _, _ => exact h1.elim
  | Sum.inr (Sum.inr ()), _, Sum.inl _, _, h2, _ => exact h2.elim
  | _, Sum.inr (Sum.inr ()), Sum.inl _, _, _, h3 => exact h3.elim
  | Sum.inl _, _, Sum.inr (Sum.inr ()), _, h2, _ => exact h2.elim
  | _, Sum.inl _, Sum.inr (Sum.inr ()), _, _, h3 => exact h3.elim
  -- Two w's: impossible (distinct)
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()), _, _, _, _ => exact hab rfl
  | Sum.inr (Sum.inr ()), _, Sum.inr (Sum.inr ()), _, _, _ => exact hac rfl
  | _, Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()), _, _, _ => exact hbc rfl

/-- If G is k-colorable, then mycielski G is (k+1)-colorable.
Color originals and shadows with castSucc(c v), color w with Fin.last k. -/
private lemma mycielski_colorable_succ {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hc : G.Colorable k) :
    (mycielski G).Colorable (k + 1) := by
  obtain ⟨c⟩ := hc
  let col : V ⊕ V ⊕ Unit → Fin (k + 1) := fun x => match x with
    | Sum.inl v => Fin.castSucc (c v)
    | Sum.inr (Sum.inl v) => Fin.castSucc (c v)
    | Sum.inr (Sum.inr ()) => Fin.last k
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hadj heq
  match x, y, hadj with
  | Sum.inl u, Sum.inl v, hadj =>
    have : c u = c v := Fin.castSucc_injective k (show col (Sum.inl u) = col (Sum.inl v) from heq)
    exact c.valid hadj this
  | Sum.inl u, Sum.inr (Sum.inl v), hadj =>
    have : c v = c u := Fin.castSucc_injective k (show col (Sum.inr (Sum.inl v)) = col (Sum.inl u) from heq.symm)
    exact c.valid (G.symm (hadj : G.Adj v u)) this.symm
  | Sum.inr (Sum.inl v), Sum.inl u, hadj =>
    have : c v = c u := Fin.castSucc_injective k (show col (Sum.inr (Sum.inl v)) = col (Sum.inl u) from heq)
    exact c.valid (G.symm (hadj : G.Adj v u)) this.symm
  | Sum.inr (Sum.inl v), Sum.inr (Sum.inr ()), _ =>
    exact absurd (show Fin.castSucc (c v) = Fin.last k from heq) (Fin.castSucc_ne_last _)
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl v), _ =>
    exact absurd (show Fin.castSucc (c v) = Fin.last k from heq.symm) (Fin.castSucc_ne_last _)

/-- If G is not k-colorable, then mycielski G is not (k+1)-colorable (folding argument). -/
private lemma mycielski_not_colorable_succ {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hG : ¬G.Colorable k) :
    ¬(mycielski G).Colorable (k + 1) := by
  intro ⟨c⟩
  apply hG
  -- c : (V ⊕ V ⊕ Unit) → Fin (k+1) is a proper coloring of mycielski G.
  -- Let j = c(w). All shadows have color ≠ j (since shadow adj w).
  set j := c (Sum.inr (Sum.inr ())) with hj_def
  have shadow_ne_j : ∀ v : V, c (Sum.inr (Sum.inl v)) ≠ j := by
    intro v heq
    exact c.valid (show (mycielski G).Adj (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr ())) from
      trivial) heq
  have inl_ne_of_adj : ∀ {u v : V}, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v) := by
    intro u v hadj heq
    exact c.valid (show (mycielski G).Adj (Sum.inl u) (Sum.inl v) from hadj) heq
  have shadow_ne_inl_of_adj : ∀ {v u : V}, G.Adj v u →
      c (Sum.inr (Sum.inl v)) ≠ c (Sum.inl u) := by
    intro v u hadj heq
    exact c.valid (show (mycielski G).Adj (Sum.inr (Sum.inl v)) (Sum.inl u) from hadj) heq
  -- Folding: define c' : V → Fin k using predAbove j.
  -- For each v: pick c(inl v) if ≠ j, else c(shadow v) (which is ≠ j).
  -- Then apply j.predAbove to map Fin(k+1)\{j} → Fin k injectively.
  -- But actually predAbove is for castSucc, not arbitrary j.
  -- Use a simpler approach: define the folding color and show properness.
  -- We need a retraction Fin(k+1) \ {j} → Fin k that's injective.
  -- Fin.succAbove (Fin.castSucc⁻¹ j) ... no, let's use a concrete approach.
  -- Given j : Fin (k+1), define retract : (i : Fin (k+1)) → i ≠ j → Fin k as follows:
  -- If i < j: retract i = i.castPred (since i < j ≤ k, so i < k, so i : Fin k)
  -- If i > j: retract i = i.pred (since i > 0)
  -- This is injective on its domain.
  -- Actually, just use the `Fin.predAbove` approach properly.
  -- Fin.predAbove p i : Fin n, where p : Fin n, i : Fin (n+1).
  -- It equals castPred i if i ≤ castSucc p, and pred i if castSucc p < i.
  -- The key property: for i ≠ castSucc p, succAbove_predAbove gives back i.
  -- So predAbove is injective on {i | i ≠ castSucc p}.
  -- But j might not be of the form castSucc p for any p.
  -- Actually: j : Fin (k+1). If j = Fin.last k, we can use castPred on everything.
  -- If j < Fin.last k (i.e. j.val < k), then j = Fin.castSucc j' for j' : Fin k with j'.val = j.val.
  -- Hmm, let's just define the retraction directly.
  -- Simplest: use Equiv.subtypeEquivFinType or manual construction.
  -- Actually, for any j : Fin (k+1), the map
  --   retract i (hi : i ≠ j) := if i < j then ⟨i.val, ...⟩ else ⟨i.val - 1, ...⟩
  -- is a valid injection Fin(k+1)\{j} → Fin k.
  let retract : ∀ (i : Fin (k + 1)), i ≠ j → Fin k := fun i hi =>
    if h : i.val < j.val then
      ⟨i.val, by omega⟩
    else
      ⟨i.val - 1, by
        have : i.val ≠ j.val := Fin.val_ne_of_ne hi
        have : i.val < k + 1 := i.isLt
        omega⟩
  have retract_inj : ∀ {i₁ i₂ : Fin (k + 1)} (h₁ : i₁ ≠ j) (h₂ : i₂ ≠ j),
      retract i₁ h₁ = retract i₂ h₂ → i₁ = i₂ := by
    intro i₁ i₂ h₁ h₂ heq
    simp only [retract] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (Fin.mk.inj heq)
    · exfalso
      have : i₁.val = i₂.val - 1 := Fin.mk.inj heq
      have : i₂.val ≠ j.val := Fin.val_ne_of_ne h₂
      omega
    · exfalso
      have : i₁.val - 1 = i₂.val := Fin.mk.inj heq
      have : i₁.val ≠ j.val := Fin.val_ne_of_ne h₁
      omega
    · have : i₁.val - 1 = i₂.val - 1 := Fin.mk.inj heq
      have h1' : i₁.val ≠ j.val := Fin.val_ne_of_ne h₁
      have h2' : i₂.val ≠ j.val := Fin.val_ne_of_ne h₂
      exact Fin.ext (by omega)
  -- Define the folded coloring
  let pick : V → Fin (k + 1) := fun v =>
    if c (Sum.inl v) = j then c (Sum.inr (Sum.inl v)) else c (Sum.inl v)
  have pick_ne_j : ∀ v, pick v ≠ j := by
    intro v
    simp only [pick]
    split_ifs with h
    · exact shadow_ne_j v
    · exact h
  let c' : V → Fin k := fun v => retract (pick v) (pick_ne_j v)
  -- Show c' is a proper coloring of G
  refine ⟨SimpleGraph.Coloring.mk c' ?_⟩
  intro u v hadj heq
  -- c'(u) = c'(v) means retract(pick u) = retract(pick v),
  -- so by injectivity, pick u = pick v.
  have hpick_eq : pick u = pick v := retract_inj (pick_ne_j u) (pick_ne_j v) heq
  -- Case analysis on whether c(inl u) = j and c(inl v) = j
  simp only [pick] at hpick_eq
  split_ifs at hpick_eq with hu hv hv
  · -- Both c(inl u) = j and c(inl v) = j
    -- c(shadow u) = c(shadow v). But shadow u adj inl v (since G.Adj u v and c(inl v) = j...
    -- Actually shadow_u adj inl_v iff G.Adj u v. So c(shadow u) ≠ c(inl v) = j.
    -- shadow_v adj inl_u iff G.Adj v u. So c(shadow v) ≠ c(inl u) = j.
    -- But also: from G.Adj u v, inl u adj inl v in mycielski G, so c(inl u) ≠ c(inl v).
    -- But hu : c(inl u) = j, hv : c(inl v) = j. Contradiction!
    exact inl_ne_of_adj hadj (hu.trans hv.symm)
  · -- c(inl u) = j, c(inl v) ≠ j. pick u = c(shadow u), pick v = c(inl v).
    -- So c(shadow u) = c(inl v). But shadow_u adj inl_v (G.Adj u v),
    -- so c(shadow u) ≠ c(inl v). Contradiction.
    exact shadow_ne_inl_of_adj hadj hpick_eq
  · -- c(inl u) ≠ j, c(inl v) = j. pick u = c(inl u), pick v = c(shadow v).
    -- c(inl u) = c(shadow v). But shadow_v adj inl_u (G.Adj v u),
    -- so c(shadow v) ≠ c(inl u). Contradiction.
    exact shadow_ne_inl_of_adj hadj.symm hpick_eq.symm
  · -- c(inl u) ≠ j, c(inl v) ≠ j. pick u = c(inl u), pick v = c(inl v).
    -- c(inl u) = c(inl v). But inl u adj inl v (G.Adj u v), contradiction.
    exact inl_ne_of_adj hadj hpick_eq

/-- Iterated Mycielski types. -/
private def mycielskiType : ℕ → Type
  | 0 => Fin 2
  | n + 1 => mycielskiType n ⊕ mycielskiType n ⊕ Unit

private noncomputable instance mycielskiType_fintype : ∀ n, Fintype (mycielskiType n)
  | 0 => (inferInstance : Fintype (Fin 2))
  | n + 1 => @instFintypeSum _ _ (mycielskiType_fintype n)
      (@instFintypeSum _ _ (mycielskiType_fintype n) inferInstance)

/-- Iterated Mycielski graph. -/
private def mycielskiIter : ∀ n : ℕ, SimpleGraph (mycielskiType n)
  | 0 => SimpleGraph.completeGraph (Fin 2)
  | n + 1 => mycielski (mycielskiIter n)

private lemma mycielskiIter_cliqueFree : ∀ n, (mycielskiIter n).CliqueFree 3
  | 0 => by
    intro s hs
    have hcard := hs.card_eq
    have hle := @Finset.card_le_univ (mycielskiType 0) (mycielskiType_fintype 0) s
    change Finset.card s ≤ @Fintype.card (Fin 2) inferInstance at hle
    simp at hle
    omega
  | n + 1 => mycielski_cliqueFree_three (mycielskiIter_cliqueFree n)

private lemma mycielskiIter_colorable : ∀ n, (mycielskiIter n).Colorable (n + 2)
  | 0 => by
    show (SimpleGraph.completeGraph (Fin 2)).Colorable 2
    exact ⟨SimpleGraph.Coloring.mk id (fun h heq => h.ne heq)⟩
  | n + 1 => mycielski_colorable_succ (mycielskiIter_colorable n)

private lemma mycielskiIter_not_colorable : ∀ n, ¬(mycielskiIter n).Colorable (n + 1)
  | 0 => by
    show ¬(SimpleGraph.completeGraph (Fin 2)).Colorable 1
    intro ⟨c⟩
    exact c.valid (by decide : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1)
      (Subsingleton.elim (c 0) (c 1))
  | n + 1 => mycielski_not_colorable_succ (mycielskiIter_not_colorable n)

/-- **Mycielski/Tutte**: for every n, there exists a triangle-free graph with chromatic number > n.
Proved via the iterated Mycielski construction. -/
private lemma triangle_free_high_chi (n : ℕ) :
    ∃ (W : Type u) (T : SimpleGraph W), T.CliqueFree 3 ∧ (n : ℕ∞) < T.chromaticNumber := by
  -- Use T = mycielskiIter n lifted to universe u via ULift.
  let W := ULift.{u} (mycielskiType n)
  let emb : W ↪ mycielskiType n := ⟨ULift.down, ULift.down_injective⟩
  let T : SimpleGraph W := (mycielskiIter n).comap emb
  refine ⟨W, T, ?_, ?_⟩
  · -- CliqueFree 3 transfers through comap with embedding
    exact SimpleGraph.CliqueFree.comap ⟨emb, Iff.rfl⟩ (mycielskiIter_cliqueFree n)
  · -- chromaticNumber > n: we have ¬(mycielskiIter n).Colorable (n+1)
    -- so ¬T.Colorable n (since Colorable n → Colorable (n+1) → contradiction).
    rw [SimpleGraph.lt_chromaticNumber_iff_not_colorable]
    intro hcol
    apply mycielskiIter_not_colorable n
    -- T.Colorable n → (mycielskiIter n).Colorable n → Colorable (n+1) by mono
    -- T = (mycielskiIter n).comap emb, where emb = ULift.down
    -- hom: mycielskiIter n →g T via ULift.up (opposite direction: pulls T's coloring back)
    exact (SimpleGraph.Colorable.of_hom
      (⟨ULift.up, fun h => h⟩ : mycielskiIter n →g T) hcol).mono (by omega)

/-- If `G` contains a clique `s` of size `m` and `T` is a triangle-free graph with `m` vertices
and χ(T) ≥ n, then `G` has a triangle-free subgraph with χ ≥ n.
Proof: `T` embeds into the clique `s` (any graph on `m` vertices embeds into Kₘ). -/
private lemma subgraph_of_clique_and_triangle_free {V : Type u} (G : SimpleGraph V)
    {n m : ℕ} (s : Finset V) (hs : G.IsNClique m s)
    {W : Type u} [Fintype W] (T : SimpleGraph W) (hTfree : T.CliqueFree 3)
    (hTcard : Fintype.card W = m) (hTchi : (n : ℕ∞) ≤ T.chromaticNumber) :
    ∃ H : G.Subgraph, H.coe.CliqueFree 3 ∧ (n : ℕ∞) ≤ H.coe.chromaticNumber := by
  classical
  -- Get a bijection W ≃ ↥s (since Fintype.card W = m = s.card).
  have hcard : Fintype.card W = Fintype.card ↥(s : Set V) := by
    rw [hTcard]; simp [hs.card_eq]
  let e : W ≃ ↥(s : Set V) := Fintype.equivOfCardEq hcard
  -- Build the embedding f : W ↪ V
  let f : W ↪ V := ⟨fun w => (e w : V), by
    intro a b hab; exact e.injective (Subtype.val_injective hab)⟩
  -- f maps T-edges to G-edges since s is a clique
  have f_map : ∀ {a b : W}, T.Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    have hne : (e a : V) ≠ (e b : V) := by
      intro h; exact hab.ne (e.injective (Subtype.val_injective h))
    exact hs.isClique (Finset.mem_coe.mpr (e a).property) (Finset.mem_coe.mpr (e b).property) hne
  -- T.map f is a graph on V with edges only from T
  have hmap_le : T.map f ≤ G := by
    intro u v ⟨a, b, hab, hau, hbv⟩
    rw [←hau, ←hbv]
    exact f_map hab
  let H := G.toSubgraph (T.map f) hmap_le
  refine ⟨H, ?_, ?_⟩
  · -- H.coe is CliqueFree 3
    have iso1 := toSubgraph_coe_iso hmap_le
    -- (T.map f).CliqueFree 3: any 3-clique in T.map f pulls back to one in T
    have hmap_free : (T.map f).CliqueFree 3 := by
      intro t ht_clique
      obtain ⟨u1, u2, u3, h12, h13, h23, ht_eq⟩ := Finset.card_eq_three.mp ht_clique.card_eq
      subst ht_eq
      have hadj12 := ht_clique.isClique (by simp) (by simp) h12
      have hadj13 := ht_clique.isClique (by simp) (by simp) h13
      have hadj23 := ht_clique.isClique (by simp) (by simp) h23
      obtain ⟨a, b, hab, rfl, rfl⟩ := hadj12
      obtain ⟨a', c, hac, ha', rfl⟩ := hadj13
      obtain ⟨b', c', hbc, hb', hc'⟩ := hadj23
      rw [f.injective ha'] at hac
      rw [f.injective hb', f.injective hc'] at hbc
      apply hTfree {a, b, c}
      rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | exact hab | exact hab.symm
                | exact hac | exact hac.symm | exact hbc | exact hbc.symm
      · simp [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
              hab.ne, hac.ne, hbc.ne]
    exact SimpleGraph.CliqueFree.comap iso1.toEmbedding hmap_free
  · -- χ(H.coe) ≥ n
    calc (n : ℕ∞) ≤ T.chromaticNumber := hTchi
      _ ≤ (T.map f).chromaticNumber := by
          apply SimpleGraph.chromaticNumber_mono_of_hom
          -- The canonical embedding T ↪g T.map f gives a hom T →g T.map f
          exact (SimpleGraph.Embedding.map f T).toHom
      _ ≤ (G.toSubgraph (T.map f) hmap_le).coe.chromaticNumber := by
          apply SimpleGraph.chromaticNumber_mono_of_hom
          exact (toSubgraph_coe_iso hmap_le).symm.toEmbedding.toRelHom

/-- **Erdős-Hajnal corollary**: for every k ≥ 2, there exists f such that χ(G) ≥ f implies G
has a triangle-free subgraph with χ ≥ k. This combines Rödl's theorem with Mycielski's. -/
private lemma erdos_hajnal_triangle_free (k : ℕ) (hk : 2 ≤ k) :
    ∃ (f : ℕ), ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V),
    (f : ℕ∞) ≤ G.chromaticNumber →
    ∃ H : G.Subgraph, H.coe.CliqueFree 3 ∧ (k : ℕ∞) ≤ H.coe.chromaticNumber := by
  -- Use Rödl's theorem with m = 3 (looking for K₃ = triangle, or triangle-free subgraph with χ ≥ k)
  -- rodl_with_clique 3 k (3 ≤ 3, 2 ≤ k) gives: φ(3,k) threshold, and for χ(G) ≥ φ(3,k):
  --   either K₃ in G, or triangle-free H with χ(H) ≥ k.
  -- But K₃ in G doesn't directly help (3 vertices is too small to embed high-χ triangle-free).
  -- We need a different approach.
  -- Use rodl_with_clique with large enough m.
  -- For m ≥ 4: either K_m in G, or CliqueFree(m-1) subgraph with χ ≥ k.
  -- If CliqueFree(m-1) and m-1 ≥ 3, then CliqueFree 3 (since m-1-clique-free → 3-clique-free for m-1 ≥ 3).
  -- Wait, CliqueFree(m-1) means no (m-1)-clique, not no 3-clique. CliqueFree 3 means no 3-clique.
  -- CliqueFree(m-1) does NOT imply CliqueFree 3 for m-1 > 3.
  -- So we need m = 4: rodl_with_clique 4 k gives CliqueFree 3 or K₄.
  -- For K₄: embed a triangle-free graph with 4 vertices and χ ≥ k... but 4-vertex triangle-free
  -- has χ ≤ 2, which is < k for k ≥ 3.
  -- So we need to iterate: use rodl_with_clique 4 k first, if K₄ found, use rodl_with_clique 5 f₄...
  -- Actually the statement of rodl_with_clique gives CliqueFree(m-1) not CliqueFree 3.
  -- Let me re-read the statement.
  -- rodl_with_clique m n 2≤m: φ(m,n) ≤ χ(G) → (∃ K_m in G) ∨ (∃ H, H.CliqueFree 3 ∧ n ≤ χ(H))
  -- Wait, let me re-read the actual statement in the file...
  -- From line 248: rodl_with_clique m n 2≤m: ... →
  --   (∃ s, G.IsNClique m s) ∨ (∃ H, H.coe.CliqueFree 3 ∧ (n : ℕ∞) ≤ H.coe.chromaticNumber)
  -- So it already gives CliqueFree 3! Not CliqueFree(m-1). Let me verify...
  -- Looking at lines 373-374: hGi_free proves CliqueFree 3 for each color class.
  -- And in Case 1b (line 325): CliqueFree.comap transfers CliqueFree 3 from H to H.map φ.
  -- So yes, rodl_with_clique already gives triangle-free (CliqueFree 3) subgraphs.
  -- So we just need: either K_m in G (and then embed T into K_m), or done.
  -- For the K_m case: we need a triangle-free T with m vertices and χ(T) ≥ k.
  -- Get T from triangle_free_high_chi k: χ(T) > k, |V(T)| = some m₀.
  -- Then use rodl_with_clique m₀ k: either K_{m₀} (embed T to get triangle-free χ ≥ k) or done.
  -- But m₀ must be finite... mycielskiType k is finite (it's built from Fin 2, ⊕, Unit).
  -- And we need Fintype.card (mycielskiType k) = m₀.
  -- Actually, we need to be more careful. triangle_free_high_chi gives W : Type u which is
  -- ULift (mycielskiType k). We need a Fintype instance on W.
  -- ULift of Fintype is Fintype. ✓
  -- Let me try a direct approach: use rodl_with_clique with m large enough.
  -- For the K_m case, use subgraph_of_clique_and_triangle_free.
  -- Get T from Mycielski: triangle-free, Fintype, χ(T) ≥ k, card = m₀.
  -- Set m = m₀. Use rodl_with_clique m k (need 2 ≤ m).
  -- For m₀ ≥ 2: mycielskiIter k has ≥ 2 vertices (Fin 2 at base).
  -- ULift preserves card. So Fintype.card (ULift (mycielskiType k)) ≥ 2. ✓
  -- f = rodlPhi m k.
  -- Actually we need the clique to have exactly m vertices, not just m₀ vertices.
  -- The output of rodl_with_clique m k gives K_m (m-clique). ✓
  -- So: either triangle-free H with χ ≥ k (done!), or K_m.
  -- For K_m: use subgraph_of_clique_and_triangle_free with T, |T| = m, χ(T) ≥ k.
  -- But we need χ(T) ≥ k (as ℕ∞). From mycielskiIter: ¬Colorable (k+1), so χ > k+1 > k? No.
  -- mycielskiIter_not_colorable k : ¬(mycielskiIter k).Colorable (k+1)
  -- This means χ(mycielskiIter k) > k+1? No, it means χ > k+1 is wrong.
  -- ¬Colorable (k+1) means χ > k+1? Let's check:
  -- lt_chromaticNumber_iff_not_colorable: n < χ ↔ ¬Colorable n
  -- So ¬Colorable(k+1) ↔ k+1 < χ. So χ ≥ k+2 > k. ✓
  -- Actually wait: we want χ(T) ≥ k (as (k : ℕ∞) ≤ T.chromaticNumber).
  -- From ¬Colorable(k+1): (k+1) < χ(T), so k < k+1 ≤ χ(T)? No, k+1 < χ(T).
  -- k < k+1 < χ(T) → k < χ(T) → (k : ℕ∞) < χ(T) → (k : ℕ∞) ≤ χ(T). ✓
  -- Great. Now: we use ULift (mycielskiType k) as W.
  -- Fintype.card (ULift (mycielskiType k)) = Fintype.card (mycielskiType k).
  -- Set m₀ = Fintype.card (ULift (mycielskiType k)).
  -- Need 2 ≤ m₀.
  -- mycielskiType 0 = Fin 2, card = 2. For k ≥ 1, card grows. For k = 0, card = 2.
  -- So m₀ ≥ 2 always.
  set m₀ := Fintype.card (ULift.{u} (mycielskiType k))
  have hm₀_ge2 : 2 ≤ m₀ := by
    simp only [m₀, Fintype.card_ulift]
    suffices h : ∀ n, 2 ≤ @Fintype.card (mycielskiType n) (mycielskiType_fintype n) from h k
    intro n
    induction n with
    | zero => show 2 ≤ @Fintype.card (Fin 2) inferInstance; simp
    | succ n ih =>
      show 2 ≤ @Fintype.card (mycielskiType n ⊕ mycielskiType n ⊕ Unit)
        (@instFintypeSum _ _ (mycielskiType_fintype n)
          (@instFintypeSum _ _ (mycielskiType_fintype n) inferInstance))
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
      omega
  -- Define T on ULift (mycielskiType k)
  let hemb : ULift.{u} (mycielskiType k) ↪ mycielskiType k :=
    ⟨ULift.down, ULift.down_injective⟩
  let T : SimpleGraph (ULift.{u} (mycielskiType k)) := (mycielskiIter k).comap hemb
  have hTfree : T.CliqueFree 3 := SimpleGraph.CliqueFree.comap
    ⟨hemb, Iff.rfl⟩ (mycielskiIter_cliqueFree k)
  have hTchi : (k : ℕ∞) ≤ T.chromaticNumber := by
    rw [show (k : ℕ∞) = ((k : ℕ) : ℕ∞) from rfl]
    rw [SimpleGraph.le_chromaticNumber_iff_not_colorable (by omega : (k : ℕ) ≠ 0)]
    intro hcol
    apply mycielskiIter_not_colorable k
    exact (SimpleGraph.Colorable.of_hom
      ⟨ULift.up, fun {a b} h => h⟩ hcol).mono (by omega)
  have hTcard : Fintype.card (ULift.{u} (mycielskiType k)) = m₀ := rfl
  -- Use Rödl's theorem with clique size m₀
  refine ⟨rodlPhi m₀ k, fun V G hV hchi => ?_⟩
  rcases rodl_with_clique m₀ k hm₀_ge2 V G hV hchi with ⟨s, hs⟩ | ⟨H, hHfree, hHchi⟩
  · -- K_{m₀} in G. Embed T into it.
    exact subgraph_of_clique_and_triangle_free G s hs T hTfree hTcard hTchi
  · exact ⟨H, hHfree, hHchi⟩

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

/- ### Section 5: Scaffold for general r via induction on girth -/

/-
## Strategy for General r

**Goal**: Resolve `erdos_108` for all $r ≥ 4$.

The strategy is **induction on r** with base case $r = 4$ (`erdos_108_r4`).
The inductive step reduces to the **Cycle Elimination Conjecture**:

> For $r ≥ 4$, $k ≥ 2$, there exists $N$ such that any graph with girth $≥ r$
> and $χ ≥ N$ contains a subgraph with no $r$-cycles and $χ ≥ k$.

Combined with girth monotonicity (subgraph can't have shorter cycles) and girth
promotion (girth $≥ r$ + no $r$-cycles $→$ girth $≥ r + 1$), this yields a
subgraph with girth $≥ r + 1$ and $χ ≥ k$.

### Dependency Structure

```text
erdos_108 (general)
  ├── erdos_108_r4 [PROVED]
  └── scaffold_inductive_step [provable given cycle elimination]
        ├── IH (from induction)
        ├── scaffold_cycle_elimination [OPEN — core difficulty]
        ├── scaffold_girth_promotion [provable]
        ├── scaffold_girth_mono [provable]
        └── scaffold_subgraph_comp [provable]
```

### Approach B: Edge-Coloring Decomposition of Cycle Elimination

1. **(B1) r-Cycle Degree Bound** [provable]: In a graph with girth $≥ r$ and max degree
   $Δ$, each edge lies in $≤ (Δ-1)^{r-2}$ r-cycles. This follows from the tree-like local
   structure: an $r$-cycle through edge $\{u,v\}$ is a path of length $r-1$ from $u$ to $v$
   avoiding that edge, with $≤ r-2$ free branching steps of $≤ Δ-1$ choices each.

2. **(B2) LLL Edge Coloring** [blocked — needs LLL]: Via the Lovász Local Lemma, color
   edges with $q = O(Δ^{(r-2)/(r-1)})$ colors so no $r$-cycle is monochromatic. Each bad
   event (a monochromatic $r$-cycle) has probability $q^{-(r-1)}$ and depends on $≤ r ⋅ Δ_r$
   others. The LLL threshold $e ⋅ q^{-(r-1)} ⋅ r ⋅ Δ_r ≤ 1$ gives the color bound.
   **The LLL is not in Mathlib.**

3. **(B3) Multi-color Zykov** [provable]: If $G = ⨆ᵢ Gᵢ$ over $q$ classes and
   $χ(G) ≥ t^q$, then $∃ i,\; χ(Gᵢ) ≥ t$. Contrapositive of `colorable_iSup_of_colorable`.

4. **(B4) Girth Promotion** = `scaffold_girth_promotion` [provable].

### Circularity in Approach B

The number of colors $q$ depends on max degree $Δ$, and $Δ ≥ χ - 1 ≥ N - 1$.
So $q = O(N^{(r-2)/(r-1)})$ and the threshold becomes

$$N = k^q = k^{O(N^{(r-2)/(r-1)})}$$

For $r ≥ 5$, $N$ appears super-exponentially on the right, and the equation has no finite
solution. The approach fails because LLL uses a number of colors proportional to the max
degree, which itself scales with the chromatic threshold $N$.

**Why Rödl's trick doesn't generalize**: For $r = 4$, the left-neighborhood edge coloring
makes each color class **automatically** triangle-free. This works because a triangle is
*local*: all three vertices share a common neighbor, so one vertex's neighborhood "sees" the
entire triangle. For $r ≥ 5$, an $r$-cycle is *non-local* — no single vertex's neighborhood
contains all $r$ vertices. There is no known coloring scheme where monochromatic $r$-cycles
are structurally forbidden, which is why the LLL is needed (and why $q$ depends on $Δ$).

**To close the gap** one would need:
- (a) A structural coloring using $O(1)$ colors (independent of $Δ$) that avoids monochromatic
  $r$-cycles in high-girth graphs, or
- (b) Chromatic concentration bounds for random subgraphs of high-girth graphs (enabling
  probabilistic sub-sampling: keep each edge with probability $p$, show $χ$ doesn't drop too
  much, then delete one edge per surviving $r$-cycle), or
- (c) A fundamentally different approach (topological, Ramsey-theoretic, or algebraic).
-/

/-- **Girth Promotion**: girth $≥ r$ + no cycle of length exactly $r$ $→$ girth $≥ r + 1$.

**Status: Provable.** The minimum cycle length is $≥ r$ and $≠ r$, so $≥ r + 1$.
If acyclic, girth $= 0$ and the hypothesis $r ≤ 0$ with $r ≥ 4$ is absurd. -/
private lemma scaffold_girth_promotion {V : Type u} {G : SimpleGraph V}
    {r : ℕ} (hgirth : r ≤ G.girth)
    (hno_r_cycle : ∀ (v : V) (w : G.Walk v v), w.IsCycle → w.length ≠ r) :
    r + 1 ≤ G.girth := by
  sorry

/-- **Girth Monotonicity**: if `H` is a subgraph of `G` and `H.coe` is not acyclic,
then `G.girth ≤ H.coe.girth`.

**Status: Provable.** Every cycle in `H.coe` lifts (via the inclusion homomorphism)
to a cycle in `G` of the same length, so `G`'s shortest cycle is $≤$ `H.coe`'s.
The non-acyclicity hypothesis ensures `H.coe.girth ≠ 0`. -/
private lemma scaffold_girth_mono {V : Type u} {G : SimpleGraph V}
    (H : G.Subgraph) (hH : ¬H.coe.IsAcyclic) : G.girth ≤ H.coe.girth := by
  sorry

/-- **Subgraph Composition**: if `H₁ ⊆ G` and `H₂ ⊆ H₁.coe`, there exists
`H ⊆ G` with `H.coe ≃g H₂.coe`.

**Status: Provable.** Compose the inclusions `H₂.verts ↪ H₁.verts ↪ V` and
verify edges are preserved. Can use `Subgraph.map` with the inclusion hom. -/
private lemma scaffold_subgraph_comp {V : Type u} {G : SimpleGraph V}
    (H₁ : G.Subgraph) (H₂ : H₁.coe.Subgraph) :
    ∃ H : G.Subgraph, Nonempty (H.coe ≃g H₂.coe) := by
  sorry

/-- **Girth invariance under isomorphism**: if $G ≃_g H$, then $\text{girth}(G) = \text{girth}(H)$.

**Status: Provable.** An iso maps cycles to cycles of the same length (and vice versa),
so the minimum cycle length is preserved. -/
private lemma scaffold_girth_eq_of_iso {V : Type*} {W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) : G.girth = H.girth := by
  sorry

/-- **Multi-color Zykov Pigeonhole**: if $G = ⨆ᵢ Gᵢ$ over $q$ classes and
$χ(G) ≥ t^q$, then $∃ i,\; χ(Gᵢ) ≥ t$.

**Status: Provable.** Contrapositive: if all classes are $(t-1)$-colorable, then their
join is $(t-1)^q$-colorable by `colorable_iSup_of_colorable`, contradicting $χ ≥ t^q$.

*Note*: This is used in Approach B (step B3). In the scaffold, it is also available for
the existing Rödl argument's Case 2 generalization. -/
private lemma scaffold_zykov_pigeonhole {V : Type u} {q t : ℕ}
    (G : Fin q → SimpleGraph V)
    (hchi : (t ^ q : ℕ∞) ≤ (⨆ i, G i).chromaticNumber) :
    ∃ i, (t : ℕ∞) ≤ (G i).chromaticNumber := by
  sorry

/-- **Cycle Elimination Conjecture**: for $r ≥ 4$, $k ≥ 2$, there exists $N$ such that
any graph with girth $≥ r$ and $χ ≥ N$ contains a subgraph with no $r$-cycles and $χ ≥ k$.

This is the **core open problem** in extending Erdős 108 beyond $r = 4$.

**Approach B** decomposes this into r-cycle counting (B1), LLL edge coloring (B2), and Zykov
pigeonhole (B3). However, B2 requires $q = O(Δ^{(r-2)/(r-1)})$ colors where $Δ ≥ N - 1$,
creating a circular dependency $N = k^{O(N^{(r-2)/(r-1)})}$. The gap is that the LLL color
count grows with max degree, while the Rödl trick for $r = 4$ achieves bounded colors via the
local structure of triangles — a property that does not extend to longer cycles.

**Status: OPEN.** Resolving this would resolve Erdős 108. -/
private lemma scaffold_cycle_elimination (r : ℕ) (hr : 4 ≤ r) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (N : ℕ), ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V),
    r ≤ G.girth → (N : ℕ∞) ≤ G.chromaticNumber →
    ∃ H : G.Subgraph,
      (∀ (v : H.verts) (w : H.coe.Walk v v), w.IsCycle → w.length ≠ r) ∧
      (k : ℕ∞) ≤ H.coe.chromaticNumber := by
  sorry

/-- **Inductive Step**: Erdős 108 for girth $r$ + Cycle Elimination for $r$
implies Erdős 108 for girth $r + 1$.

Proof composition:
1. Given $k ≥ 2$, use Cycle Elimination with $k' = \max(k, 3)$ to get threshold $N$
   (ensuring $χ ≥ 3$, hence not acyclic, so girth monotonicity applies).
2. Use IH with chromatic target $\max(N, 2)$ to get threshold $f$.
3. For $G$ with $χ(G) ≥ f$:
   - IH gives $H₁ ⊆ G$ with girth$(H₁) ≥ r$, $χ(H₁) ≥ N$.
   - Cycle Elimination on $H₁$: $H₂ ⊆ H₁$ with no $r$-cycles, $χ(H₂) ≥ k'$.
   - $χ(H₂) ≥ 3$ and acyclic $→$ bipartite $→$ $χ ≤ 2$: contradiction. So not acyclic.
   - Girth mono: girth$(H₂) ≥$ girth$(H₁) ≥ r$.
   - Girth promotion: girth$(H₂) ≥ r$ + no $r$-cycles $→$ girth$(H₂) ≥ r + 1$.
   - Subgraph composition: lift $H₂$ to a subgraph of $G$.

**Status: Provable** given `scaffold_cycle_elimination`. -/
private lemma scaffold_inductive_step (r : ℕ) (hr : 4 ≤ r)
    (ih : ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
      ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
        (hchro : f ≤ SimpleGraph.chromaticNumber G),
      ∃ H : G.Subgraph, r ≤ H.coe.girth ∧ (k : ℕ∞) ≤ H.coe.chromaticNumber)
    (ce : ∀ k ≥ (2 : ℕ), ∃ (N : ℕ),
      ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V),
      r ≤ G.girth → (N : ℕ∞) ≤ G.chromaticNumber →
      ∃ H : G.Subgraph,
        (∀ (v : H.verts) (w : H.coe.Walk v v), w.IsCycle → w.length ≠ r) ∧
        (k : ℕ∞) ≤ H.coe.chromaticNumber) :
    ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
      (hchro : f ≤ SimpleGraph.chromaticNumber G),
    ∃ H : G.Subgraph,
      r + 1 ≤ H.coe.girth ∧ (k : ℕ∞) ≤ H.coe.chromaticNumber := by
  intro k hk
  -- Use k' = max(k, 3) so CE gives χ ≥ 3, forcing not acyclic for girth_mono
  set k' := max k 3 with hk'_def
  have hk'_ge2 : 2 ≤ k' := by omega
  -- Get N from Cycle Elimination for k' (not k)
  obtain ⟨N, hN⟩ := ce k' hk'_ge2
  -- Get f from IH applied with chromatic target max(N, 2)
  obtain ⟨f, hf⟩ := ih (max N 2) (le_max_right N 2)
  refine ⟨f, fun V G hV hchro => ?_⟩
  -- IH: get H₁ ⊆ G with girth(H₁.coe) ≥ r and χ(H₁.coe) ≥ max(N, 2) ≥ N
  obtain ⟨H₁, hH₁_girth, hH₁_chi⟩ := hf V G hV hchro
  -- H₁ is nonempty (χ ≥ 2 > 0 implies nonempty vertex set)
  have hH₁_ne : Nonempty H₁.verts := by
    by_contra h
    rw [not_nonempty_iff] at h; haveI := h
    simp [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty] at hH₁_chi
  -- Cycle Elimination on H₁.coe: get H₂ with no r-cycles and χ ≥ k'
  have hN_le : (N : ℕ∞) ≤ H₁.coe.chromaticNumber :=
    le_trans (by exact_mod_cast le_max_left N 2) hH₁_chi
  obtain ⟨H₂, hH₂_no_r, hH₂_chi⟩ := hN _ H₁.coe hH₁_ne hH₁_girth hN_le
  -- H₂.coe is not acyclic: χ(H₂.coe) ≥ k' ≥ 3 and acyclic → bipartite → χ ≤ 2
  have hH₂_not_acyclic : ¬H₂.coe.IsAcyclic := by
    intro hac
    have hcol2 : H₂.coe.Colorable 2 := hac.isBipartite
    have hle2 : H₂.coe.chromaticNumber ≤ (2 : ℕ∞) := by exact_mod_cast hcol2.chromaticNumber_le
    have : (k' : ℕ∞) ≤ 2 := hH₂_chi.trans hle2
    norm_cast at this; omega
  -- Compose: lift H₂ (a subgraph of H₁.coe) to a subgraph of G
  obtain ⟨H, ⟨iso⟩⟩ := scaffold_subgraph_comp H₁ H₂
  refine ⟨H, ?_, ?_⟩
  · -- girth(H.coe) ≥ r + 1
    have h_girth_H₂ : r ≤ H₂.coe.girth :=
      hH₁_girth.trans (scaffold_girth_mono H₂ hH₂_not_acyclic)
    have h_promoted := scaffold_girth_promotion h_girth_H₂ hH₂_no_r
    rw [scaffold_girth_eq_of_iso iso]
    exact h_promoted
  · -- χ(H.coe) ≥ k
    have hk_le_k' : (k : ℕ∞) ≤ (k' : ℕ∞) := by exact_mod_cast le_max_left k 3
    exact (hk_le_k'.trans hH₂_chi).trans
      (SimpleGraph.chromaticNumber_mono_of_hom iso.symm.toEmbedding.toRelHom)

/-- **Full Induction**: Cycle Elimination for all $r ≥ 4$ resolves Erdős 108.

Strong induction on $r$ with base $r = 4$ (`erdos_108_r4`) and
`scaffold_inductive_step` for the step.

**Status: Provable** given `scaffold_cycle_elimination` for all $r ≥ 4$. -/
private theorem scaffold_erdos_108_from_cycle_elimination
    (hCE : ∀ r, 4 ≤ r → ∀ k ≥ (2 : ℕ), ∃ (N : ℕ),
      ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V),
      r ≤ G.girth → (N : ℕ∞) ≤ G.chromaticNumber →
      ∃ H : G.Subgraph,
        (∀ (v : H.verts) (w : H.coe.Walk v v), w.IsCycle → w.length ≠ r) ∧
        (k : ℕ∞) ≤ H.coe.chromaticNumber) :
    ∀ r ≥ 4, ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
      (hchro : f ≤ SimpleGraph.chromaticNumber G),
    ∃ (H : G.Subgraph), (SimpleGraph.girth H.coe ≥ r) ∧
    (SimpleGraph.chromaticNumber H.coe ≥ k) := by
  intro r hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction d with
  | zero => exact erdos_108_r4.mp trivial
  | succ d ih =>
    exact scaffold_inductive_step (4 + d) (by omega) ih (hCE (4 + d) (by omega))

/--
For every r ≥ 4 and k ≥ 2 is there some finite f(k,r) such that every graph of chromatic
number ≥ f(k,r) contains a subgraph of girth ≥ r and chromatic number ≥ k?
-/
@[category research open, AMS 5]
theorem erdos_108 :
    answer(True) ↔ ∀ r ≥ 4, ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
      (hchro : f ≤ SimpleGraph.chromaticNumber G),
    ∃ (H : G.Subgraph), (SimpleGraph.girth H.coe ≥ r) ∧
    (SimpleGraph.chromaticNumber H.coe ≥ k) := by
  simp only [true_iff]
  exact scaffold_erdos_108_from_cycle_elimination scaffold_cycle_elimination

end Erdos108
