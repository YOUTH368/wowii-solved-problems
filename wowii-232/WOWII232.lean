import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic

open SimpleGraph
namespace Wow232Tripod
variable {V : Type*} {G : SimpleGraph V}
variable [DecidableEq V]

omit [DecidableEq V] in
private theorem path_length_dist (h : G.IsTree) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q,hq,hl⟩ := h.1.exists_path_of_dist u v
  have hh := (h.2.subsingleton_path u v).allEq (⟨p,hp⟩ : G.Path u v) ⟨q,hq⟩
  exact (congrArg (fun q : G.Path u v => q.val.length) hh).trans hl

private theorem gate (h : G.IsTree) {a b : V} (p : G.Walk a b) (x : V) :
    ∃ (z : V) (_ : z ∈ p.support) (q : G.Walk x z), q.IsPath ∧
      ∀ w ∈ p.support, w ∈ q.support → w = z := by
  obtain ⟨r,hr,-⟩ := h.1.exists_path_of_dist x a
  have hne : {u ∈ p.support.toFinset | u ∈ r.support}.Nonempty := by
    exact ⟨a, by simp [p.start_mem_support,r.end_mem_support]⟩
  obtain ⟨z,hzp,hzq,hz⟩ := r.exists_mem_support_forall_mem_support_imp_eq p.support.toFinset hne
  exact ⟨z,List.mem_toFinset.mp hzp,r.takeUntil z hzq,hr.takeUntil hzq,
    fun w hw => hz w (List.mem_toFinset.mpr hw)⟩

omit [DecidableEq V] in
private theorem segment {a b : V} (p : G.Walk a b) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) : ∃ q : G.Walk (p.getVert i) (p.getVert j),
      q.length = j-i := by
  let r := (p.drop i).take (j-i)
  have hj' : (p.drop i).getVert (j-i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  refine ⟨r.copy rfl hj', ?_⟩
  simp [r, Walk.take_length, Walk.drop_length, Nat.min_eq_left (Nat.sub_le_sub_right hj i)]

omit [DecidableEq V] in
private theorem edges_disjoint_gate {a b x z : V} {p : G.Walk a b} {q : G.Walk x z}
    (h : ∀ w ∈ p.support, w ∈ q.support → w = z) : p.edges.Disjoint q.edges := by
  intro e hp hq
  induction e using Sym2.ind with
  | h u v =>
    have hu := h u (p.fst_mem_support_of_mem_edges hp) (q.fst_mem_support_of_mem_edges hq)
    have hv := h v (p.snd_mem_support_of_mem_edges hp) (q.snd_mem_support_of_mem_edges hq)
    have hadj : G.Adj u v := p.edges_subset_edgeSet hp
    exact hadj.ne (hu.trans hv.symm)

private theorem edge_card {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    p.edges.toFinset.card = p.length := by
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]

private theorem edge_sub [Fintype G.edgeSet] {a b : V} (p : G.Walk a b) :
    p.edges.toFinset ⊆ G.edgeFinset := by
  intro e he
  exact mem_edgeFinset.mpr <| p.edges_subset_edgeSet (List.mem_toFinset.mp he)

private theorem gate_pair [Fintype G.edgeSet] {a b x y : V} (p : G.Walk a b) (hp : p.IsPath)
    {u v : V} {q : G.Walk x u} {r : G.Walk y v}
    (hq : ∀ w ∈ p.support, w ∈ q.support → w = u)
    (hr : ∀ w ∈ p.support, w ∈ r.support → w = v)
    (hu : u ∈ p.support) (hv : v ∈ p.support)
    (hpos : (p.takeUntil u hu).length ≤ (p.takeUntil v hv).length) :
    G.dist x y + p.length ≤ G.edgeFinset.card +
      ((p.takeUntil v hv).length - (p.takeUntil u hu).length) := by
  obtain ⟨m,hm⟩ := segment p hpos (p.length_takeUntil_le_length hv)
  let m' := m.copy (p.getVert_length_takeUntil hu) (p.getVert_length_takeUntil hv)
  let s := ((q.append m').append r.reverse).bypass
  have hq' := edges_disjoint_gate hq
  have hr' := edges_disjoint_gate hr
  have hs : s.edges.toFinset ⊆ (G.edgeFinset \ p.edges.toFinset) ∪ m'.edges.toFinset := by
    intro e he
    by_cases hemp : e ∈ p.edges
    · have he' := ((q.append m').append r.reverse).edges_bypass_subset_edges (List.mem_toFinset.mp he)
      simp only [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he'
      rcases he' with (he'q | he'm) | he'r
      · exact (hq' hemp he'q).elim
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr he'm)
      · exact (hr' hemp he'r).elim
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨edge_sub s he, by simpa using hemp⟩)
  have hlen := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hsPath : s.IsPath := Walk.bypass_isPath _
  rw [edge_card s hsPath] at hlen
  have hm' : m'.edges.toFinset.card ≤ m'.length := by
    simpa only [Walk.length_edges] using List.toFinset_card_le m'.edges
  have hmr : m'.length = (p.takeUntil v hv).length - (p.takeUntil u hu).length := by simp [m',hm]
  have hcard := Finset.card_sdiff_add_card_eq_card (edge_sub p)
  rw [edge_card p hp] at hcard
  have hdist := G.dist_le s
  omega

private theorem gate_pair_abs [Fintype G.edgeSet] {a b x y : V} (p : G.Walk a b)
    (hp : p.IsPath) {u v : V} {q : G.Walk x u} {r : G.Walk y v}
    (hq : ∀ w ∈ p.support, w ∈ q.support → w = u)
    (hr : ∀ w ∈ p.support, w ∈ r.support → w = v)
    (hu : u ∈ p.support) (hv : v ∈ p.support) :
    G.dist x y + p.length ≤ G.edgeFinset.card +
      max ((p.takeUntil v hv).length - (p.takeUntil u hu).length)
        ((p.takeUntil u hu).length - (p.takeUntil v hv).length) := by
  rcases le_total (p.takeUntil u hu).length (p.takeUntil v hv).length with hh|hh
  · exact (gate_pair p hp hq hr hu hv hh).trans (Nat.add_le_add_left (le_max_left ..) _)
  · rw [G.dist_comm]
    exact (gate_pair p hp hr hq hv hu hh).trans (Nat.add_le_add_left (le_max_right ..) _)

theorem diam_le_twice_edge_slack [Fintype G.edgeSet] (h : G.IsTree)
    {a b c : V} {s : ℕ}
    (hab : s ≤ G.dist a b) (hac : s ≤ G.dist a c) (hbc : s ≤ G.dist b c) :
    G.diam ≤ 2 * (G.edgeFinset.card - s) := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨x,y,hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,hpl⟩ := h.1.exists_path_of_dist x y
  rw [hxy] at hpl
  obtain ⟨u,hu,q,_,hq⟩ := gate h p a
  obtain ⟨v,hv,r,_,hr⟩ := gate h p b
  obtain ⟨w,hw,t,_,ht⟩ := gate h p c
  have ha := p.length_takeUntil_le_length hu
  have hb := p.length_takeUntil_le_length hv
  have hc := p.length_takeUntil_le_length hw
  have h₁ := gate_pair_abs p hp hq hr hu hv
  have h₂ := gate_pair_abs p hp hq ht hu hw
  have h₃ := gate_pair_abs p hp hr ht hv hw
  omega

omit [DecidableEq V] in
private theorem pathAppend_of_single_meet {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ t ∈ q.support, t ∈ p.support → t = b) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append]
  have hn := (Walk.isPath_def _).mp hq
  rw [← q.cons_tail_support, List.nodup_cons] at hn
  refine ((Walk.isPath_def _).mp hp).append hn.2 ?_
  intro t ht ht'
  have heq := h t (List.mem_of_mem_tail ht') ht
  exact hn.1 (heq ▸ ht')

theorem exists_tree_midpoint_bound [Finite V] (h : G.IsTree) :
    ∃ q : V, ∀ v : V, G.dist q v ≤ (G.diam+1)/2 := by
  have : Nonempty V := h.1.nonempty
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,hpl⟩ := h.1.exists_path_of_dist a b
  have hfin := connected_iff_ediam_ne_top.mp h.1
  have hle (v w : V) : G.dist v w ≤ p.length := by
    rw [hpl,hab]
    exact G.dist_le_diam hfin
  refine ⟨p.getVert (p.length/2), ?_⟩
  intro x
  obtain ⟨z,hz,r,hr,hrz⟩ := gate h p x
  let j := (p.takeUntil z hz).length
  have hj : j ≤ p.length := p.length_takeUntil_le_length hz
  have he : p.getVert j = z := p.getVert_length_takeUntil hz
  have hleft : (r.append (p.takeUntil z hz).reverse).IsPath := by
    refine pathAppend_of_single_meet hr (hp.takeUntil hz).reverse ?_
    intro t ht htr
    exact hrz t (p.support_takeUntil_subset_support hz (by simpa using ht)) htr
  have hright : (r.append (p.dropUntil z hz)).IsPath := by
    refine pathAppend_of_single_meet hr (hp.dropUntil hz) ?_
    intro t ht htr
    exact hrz t (p.support_dropUntil_subset_support hz ht) htr
  have hl := path_length_dist h hleft
  have hrr := path_length_dist h hright
  have ha := hle x a
  have hb := hle x b
  have hadd := congrArg Walk.length (p.take_spec hz)
  simp only [Walk.length_append,Walk.length_reverse] at hl hrr hadd
  rw [← hab, ← hpl]
  rcases le_total j (p.length/2) with hh|hh
  · obtain ⟨seg,hseg⟩ := segment p hh (Nat.div_le_self _ _)
    let t := seg.copy he rfl
    have ht := G.dist_le (r.append t)
    rw [G.dist_comm] at ht
    rw [Walk.length_append] at ht
    have he' : t.length = p.length/2-j := by simp [t,hseg]
    omega
  · obtain ⟨seg,hseg⟩ := segment p hh hj
    let t := seg.copy rfl he
    have ht := G.dist_le (t.append r.reverse)
    simp only [Walk.length_append,Walk.length_reverse] at ht
    have he' : t.length = j-p.length/2 := by simp [t,hseg]
    omega

omit [DecidableEq V] in
theorem tree_center_with_three_far [Fintype V] (h : G.IsTree)
    (a b c : V) (s : ℕ)
    (hab : s ≤ G.dist a b) (hac : s ≤ G.dist a c) (hbc : s ≤ G.dist b c) :
    ∃ q : V, ∀ v : V, G.dist q v + s + 1 ≤ Fintype.card V := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨q,hq⟩ := exists_tree_midpoint_bound h
  have hd := diam_le_twice_edge_slack h hab hac hbc
  have he := h.card_edgeFinset
  obtain ⟨p,hp,hpl⟩ := h.1.exists_path_of_dist a b
  have hs := (Finset.card_le_card (edge_sub p))
  rw [edge_card p hp,hpl] at hs
  refine ⟨q, ?_⟩
  intro v
  have hqv := hq v
  omega

#print axioms tree_center_with_three_far

end Wow232Tripod

namespace Wowii232
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem cut_walk {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (A : V → Prop) (hu : A u) (hv : ¬ A v) :
    ∃ a b, A a ∧ ¬ A b ∧ G.Adj a b := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z h p ih =>
    by_cases hy : A y
    · exact ih hy hv
    · exact ⟨x, y, hu, hy, h⟩

omit [Fintype V] in
private theorem connected_insert_of_adj {G : SimpleGraph V} {U : Finset V}
    (hU : (G.induce (↑U : Set V)).Connected) {u a : V} (hu : u ∈ U)
    (ha : G.Adj u a) :
    (G.induce (↑(insert a U) : Set V)).Connected := by
  classical
  have heq : (↑(insert a U) : Set V) = (↑U : Set V) ∪ ({u,a} : Set V) := by
    ext v
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff]
    grind
  rw [heq]
  exact G.induce_union_connected hU.preconnected (G.induce_pair_connected_of_adj ha).preconnected
    ⟨u, hu, by simp⟩

omit [Fintype V] in
private theorem connected_insert_of_mem {G : SimpleGraph V} {U : Finset V}
    (hU : (G.induce (↑U : Set V)).Connected) {a : V} (ha : a ∈ U) :
    (G.induce (↑(insert a U) : Set V)).Connected := by
  classical
  rw [Finset.insert_eq_of_mem ha]
  exact hU

omit [Fintype V] in
private theorem card_insert_upper (U : Finset V) (a : V) :
    (insert a U).card ≤ U.card + 1 := by
  classical
  by_cases ha : a ∈ U
  · simp [ha]
  · simp [Finset.card_insert_of_notMem ha]

/-- Connected induced envelope of a total dominating set using at most twice its size minus two vertices. -/
theorem connected_envelope {G : SimpleGraph V} (hG : G.Connected) (S : Finset V)
    (hS : ∀ v, ∃ w ∈ S, G.Adj v w) :
    ∃ U : Finset V, S ⊆ U ∧ (G.induce (↑U : Set V)).Connected ∧ U.card+2 ≤ 2*S.card := by
  classical
  let Good : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter
    (fun U => (G.induce (↑U : Set V)).Connected ∧ U.card+2 ≤ 2*(U∩S).card)
  have hGood (U : Finset V) : U ∈ Good ↔
      (G.induce (↑U : Set V)).Connected ∧ U.card+2 ≤ 2*(U∩S).card := by simp [Good]
  have hne : Good.Nonempty := by
    obtain ⟨v, hvs, _⟩ := hS (Classical.choice hG.nonempty)
    obtain ⟨w, hws, hvw⟩ := hS v
    refine ⟨{v,w}, (hGood _).mpr ⟨?_, ?_⟩⟩
    · rw [show ((↑({v,w} : Finset V)) : Set V) = ({v,w} : Set V) from Finset.coe_pair]
      exact G.induce_pair_connected_of_adj hvw
    · have hsub : ({v,w} : Finset V) ⊆ S := Finset.insert_subset hvs (Finset.singleton_subset_iff.mpr hws)
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hvw.ne]
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image Good (fun W => (W∩S).card) hne
  rcases (hGood _).mp hU with ⟨hUc, hUbound⟩
  by_cases hsub : S ⊆ U
  · exact ⟨U, hsub, hUc, by simpa [Finset.inter_eq_right.mpr hsub] using hUbound⟩
  exfalso
  by_cases cross : ∃ u∈ U∩S, ∃ v∈ S, v ∉ U ∧ G.Adj u v
  · obtain ⟨u, hu, v, hvS, hvU, huv⟩ := cross
    have heq : (insert v U ∩ S) = insert v (U∩S) := by
      ext x
      simp [hvS]
    have hcard : (insert v U ∩ S).card = (U∩S).card+1 := by
      rw [heq, Finset.card_insert_of_notMem (fun h => hvU (Finset.mem_inter.mp h).1)]
    have hnew : (insert v U) ∈ Good := (hGood _).mpr ⟨
      connected_insert_of_adj hUc (Finset.mem_inter.mp hu).1 huv, by
        rw [hcard, Finset.card_insert_of_notMem hvU]
        omega⟩
    have := hmax _ hnew
    omega
  · obtain ⟨v, hvS, hvU⟩ := Finset.not_subset.mp hsub
    have hn : (U∩S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h] at hUbound
      simp at hUbound
    obtain ⟨u, hu⟩ := hn
    let A : V → Prop := fun a => ∃ s ∈ U∩S, a = s ∨ G.Adj s a
    have huA : A u := ⟨u, hu, Or.inl rfl⟩
    have hvA : ¬ A v := by
      rintro ⟨p, hp, heq | hadj⟩
      · exact hvU (heq ▸ (Finset.mem_inter.mp hp).1)
      · exact cross ⟨p, hp, v, hvS, hvU, hadj⟩
    obtain ⟨path⟩ := hG u v
    obtain ⟨a,b,ha,hb,hab⟩ := cut_walk path A huA hvA
    have h1 : (G.induce (↑(insert a U) : Set V)).Connected := by
      obtain ⟨x,hx,hax | hxa⟩ := ha
      · subst a
        exact connected_insert_of_mem hUc (Finset.mem_inter.mp hx).1
      · exact connected_insert_of_adj hUc (Finset.mem_inter.mp hx).1 hxa
    obtain ⟨y, hyS, hby⟩ := hS b
    have hyU : y ∉ U := by
      intro hh
      exact hb ⟨y, Finset.mem_inter.mpr ⟨hh, hyS⟩, Or.inr hby.symm⟩
    obtain ⟨z, hzS, hyz⟩ := hS y
    have hzU : z ∉ U := by
      intro hh
      exact cross ⟨z, Finset.mem_inter.mpr ⟨hh, hzS⟩, y, hyS, hyU, hyz.symm⟩
    let W := insert z (insert y (insert b (insert a U)))
    have hW : (G.induce (↑W : Set V)).Connected := by
      apply connected_insert_of_adj _ (u := y) (by simp) hyz
      apply connected_insert_of_adj _ (u := b) (by simp) hby
      exact connected_insert_of_adj h1 (by simp) hab
    have hWcard : W.card ≤ U.card + 4 := by
      have ha' := card_insert_upper U a
      have hb' := card_insert_upper (insert a U) b
      have hy' := card_insert_upper (insert b (insert a U)) y
      have hz' := card_insert_upper (insert y (insert b (insert a U))) z
      change (insert z (insert y (insert b (insert a U)))).card ≤ _
      omega
    have hWU : (U∩S).card+2 ≤ (W∩S).card := by
      have hsubset : insert z (insert y (U∩S)) ⊆ W∩S := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_inter, W] at hk ⊢
        grind
      have hc := Finset.card_le_card hsubset
      have hy' : y ∉ U∩S := fun h => hyU (Finset.mem_inter.mp h).1
      have hz' : z ∉ insert y (U∩S) := by
        simp only [Finset.mem_insert, Finset.mem_inter, not_or]
        exact ⟨hyz.ne.symm, fun h => hzU h.1⟩
      rw [Finset.card_insert_of_notMem hz', Finset.card_insert_of_notMem hy'] at hc
      omega
    have hnew : W ∈ Good := (hGood _).mpr ⟨hW, by omega⟩
    have := hmax W hnew
    omega

end Wowii232

namespace Wowii232
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

theorem radius_add_le_of_triple
    {G : SimpleGraph V} (hG : G.Connected) (S : Finset V)
    (hS : ∀ v, ∃ w ∈ S, G.Adj v w)
    {a b c : V} {e : ℕ} (hab : e ≤ G.dist a b) (hac : e ≤ G.dist a c)
    (hbc : e ≤ G.dist b c) :
    G.radius.toNat + e ≤ 2*S.card := by
  classical
  obtain ⟨U, hSU, hU, hcard⟩ := connected_envelope hG S hS
  obtain ⟨T, hTle, hT⟩ := hU.exists_isTree_le
  let f : T →g G := (Embedding.induce (G := G) (↑U : Set V)).toHom.comp (Hom.ofLE hTle)
  have hf (u v : (↑U : Set V)) : G.dist u.val v.val ≤ T.dist u v := by
    obtain ⟨p, hp⟩ := hT.1.exists_walk_length_eq_dist u v
    have hpG := G.dist_le (p.map f)
    rw [Walk.length_map, hp] at hpG
    exact hpG
  choose g hgS hgA using hS
  let k (v : V) : (↑U : Set V) := ⟨g v, hSU (hgS v)⟩
  have hk (u v : V) (h : e ≤ G.dist u v) : e-2 ≤ T.dist (k u) (k v) := by
    have h1 := hG.dist_triangle (u := u) (v := g u) (w := v)
    have h2 := hG.dist_triangle (u := g u) (v := g v) (w := v)
    have hu := G.dist_eq_one_iff_adj.mpr (hgA u)
    have hv := G.dist_eq_one_iff_adj.mpr (hgA v).symm
    have hf' := hf (k u) (k v)
    change G.dist (g u) (g v) ≤ _ at hf'
    omega
  obtain ⟨q,hq⟩ := Wow232Tripod.tree_center_with_three_far hT (k a) (k b) (k c) (e-2) (hk a b hab) (hk a c hac) (hk b c hbc)
  have hq' (v : V) : G.dist q.val v + (e-2) ≤ U.card := by
    have h1 := hG.dist_triangle (u := q.val) (v := g v) (w := v)
    have hv := G.dist_eq_one_iff_adj.mpr (hgA v).symm
    have hf' := hf q (k v)
    change G.dist q.val (g v) ≤ _ at hf'
    have hqv := hq (k v)
    rw [← Set.toFinset_card (↑U : Set V), Finset.toFinset_coe] at hqv
    omega
  have hr : G.radius.toNat ≤ U.card-(e-2) := by
    have hed : ∀ v, G.edist q.val v ≤ (U.card-(e-2) : ℕ) := by
      intro v
      rw [← ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (hG q.val v))]
      exact_mod_cast (by have := hq' v; omega : G.dist q.val v ≤ U.card-(e-2))
    have hecc : G.eccent q.val ≤ (U.card-(e-2) : ℕ) := iSup_le hed
    exact ENat.toNat_le_toNat (G.radius_le_eccent.trans hecc) (by simp)
  have := hq' a
  omega

/-- The minimum size of a set giving a neighbor to every vertex. -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf { t : ℕ | ∃ S : Finset V, (∀ v, ∃ w ∈ S, G.Adj v w) ∧ S.card = t }

/-- The vertices of maximum eccentricity. -/
def periphery (G : SimpleGraph V) : Set V :=
  { v | G.eccent v = G.ediam }

/-- A shortest distance from a given vertex to the periphery. -/
noncomputable def distanceToPeriphery (G : SimpleGraph V) (x : V) : ℕ :=
  sInf {d | ∃ b ∈ periphery G, G.dist x b = d}

/-- The eccentricity of the periphery is the farthest distance to that set. -/
noncomputable def peripheralEcc (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (distanceToPeriphery G)

theorem conjecture232 {G : SimpleGraph V} [Nontrivial V] (hG : G.Connected) :
    G.radius.toNat + peripheralEcc G ≤ 2*totalDominationNumber G := by
  classical
  have hall (v : V) : ∃ w ∈ (Finset.univ : Finset V), G.Adj v w := by
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact ⟨w, Finset.mem_univ _, hw⟩
  have htotalset : { t : ℕ | ∃ S : Finset V, (∀ v, ∃ w ∈ S, G.Adj v w) ∧ S.card = t }.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, hall, rfl⟩
  obtain ⟨S, hS, hSc⟩ := csInf_mem htotalset
  change S.card = totalDominationNumber G at hSc
  obtain ⟨a,b,hab⟩ := G.exists_edist_eq_ediam_of_finite
  have ha : a ∈ periphery G := by
    change G.eccent a = G.ediam
    exact le_antisymm eccent_le_ediam (hab ▸ le_iSup (G.edist a) b)
  have hb : b ∈ periphery G := by
    change G.eccent b = G.ediam
    exact le_antisymm eccent_le_ediam (hab ▸ edist_comm ▸ le_iSup (G.edist b) a)
  have hbound (x : V) : G.radius.toNat + distanceToPeriphery G x ≤ 2*S.card := by
    have hxa : distanceToPeriphery G x ≤ G.dist x a := csInf_le' ⟨a,ha,rfl⟩
    have hxb : distanceToPeriphery G x ≤ G.dist x b := csInf_le' ⟨b,hb,rfl⟩
    have hxab : distanceToPeriphery G x ≤ G.dist a b := by
      have hdiam : G.dist a b = G.diam := congrArg ENat.toNat hab
      exact hxa.trans (hdiam.symm ▸ G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hG))
    rw [dist_comm] at hxa hxb
    exact radius_add_le_of_triple hG S hS hxab hxa hxb
  have hsup : peripheralEcc G ≤ 2*S.card - G.radius.toNat := by
    apply Finset.sup_le
    intro x _
    have := hbound x
    omega
  have hr := hbound a
  omega

#print axioms conjecture232
#print axioms radius_add_le_of_triple
#print axioms connected_envelope

end Wowii232
