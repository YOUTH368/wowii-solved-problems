/-
SPDX-License-Identifier: MIT
Adapted from YOUTH368, REGSCaterpillarTwins.lean, commit 0d6b8b91b09f56895334922b3291e06530b723c3.
Generalize the previous construction to arbitrary rulers and use the
spine budget of both copies at once.
-/
import REGSCaterpillarTwins
open SimpleGraph
open scoped BigOperators
namespace CaterpillarTwins.Rulers

private theorem copy_preserves_dist {s : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (hc : H.Connected) (f : Copy H (cat w)) (x y : V) :
    (cat w).dist (f x) (f y) = H.dist x y := by
  obtain ⟨p,hp,hplen⟩ := hc.exists_path_of_dist x y
  have hreach : (cat w).Reachable (f x) (f y) := ⟨p.map f.toHom⟩
  obtain ⟨q,hq,hqlen⟩ := hreach.exists_path_of_dist
  have hp' := hp.map f.injective
  have he : p.map f.toHom = q :=
    by
      have : Subsingleton ((cat w).Path (f x) (f y)) := (cat_isAcyclic w).subsingleton_path _ _
      exact congrArg Subtype.val (Subsingleton.elim ⟨_,hp'⟩ ⟨_,hq⟩)
  have hh := congrArg Walk.length he
  rw [Walk.length_map,hplen,hqlen] at hh
  exact hh.symm

private theorem copy_has_spine_edge {s : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (hc : H.Connected) (f : Copy H (cat w))
    {x y : V} {i j : Fin s} (hij : i.val+1 = j.val)
    (hx : (base (f x)).val ≤ i.val) (hy : i.val < (base (f y)).val) :
    s((Sum.inl i : Vert w),Sum.inl j) ∈ Set.range (fun e : H.edgeSet => e.val.map f) := by
  obtain ⟨p⟩ := hc x y
  have he := walk_has_spine_edge w hij hx hy (p.map f.toHom)
  rw [Walk.edges_map] at he
  obtain ⟨e,hem,hee⟩ := List.mem_map.mp he
  exact ⟨⟨e,p.edges_subset_edgeSet hem⟩,hee⟩

private theorem copy_branch_is_heavy {s : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (f : Copy H (cat w)) {x : V} (hx : isBranch H x) :
    ∃ i : Fin s, f x = .inl i ∧ 0 < w i := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := hx
  have hA := f.toHom.map_rel ha
  have hB := f.toHom.map_rel hb
  have hC := f.toHom.map_rel hc
  have hab' : f a ≠ f b := fun e => hab (f.injective e)
  have hac' : f a ≠ f c := fun e => hac (f.injective e)
  have hbc' : f b ≠ f c := fun e => hbc (f.injective e)
  change (cat w).Adj (f x) (f a) at hA
  change (cat w).Adj (f x) (f b) at hB
  change (cat w).Adj (f x) (f c) at hC
  cases he : f x with
  | inr l =>
      rw [he] at hA hB
      cases ea : f a <;> cases eb : f b <;> rw [ea] at hA <;> rw [eb] at hB <;> rw [ea,eb] at hab'
      · rename_i a' b'
        change a' = l.1 at hA
        change b' = l.1 at hB
        exact False.elim (hab' (congrArg Sum.inl (hA.trans hB.symm)))
      · exact False.elim hB
      · exact False.elim hA
      · exact False.elim hA
  | inl i =>
      refine ⟨i,rfl,?_⟩
      rw [he] at hA hB hC
      by_contra hn
      have honly (v : Vert w) (h : (cat w).Adj (.inl i) v) :
          ∃ j : Fin s, v = .inl j ∧ spineAdj i j := by
        rcases v with j|⟨j,k⟩
        · exact ⟨j,rfl,h⟩
        · change i = j at h
          subst j
          exact False.elim (hn (Nat.zero_le _ |>.trans_lt k.isLt))
      obtain ⟨a',ea,ha'⟩ := honly _ hA
      obtain ⟨b',eb,hb'⟩ := honly _ hB
      obtain ⟨c',ec,hc'⟩ := honly _ hC
      rw [ea,eb] at hab'
      rw [ea,ec] at hac'
      rw [eb,ec] at hbc'
      have hne (u v : Fin s) (h : (Sum.inl u : Vert w) ≠ Sum.inl v) : u.val ≠ v.val :=
        fun e => h (congrArg Sum.inl (Fin.ext e))
      have h1 := hne _ _ hab'
      have h2 := hne _ _ hac'
      have h3 := hne _ _ hbc'
      unfold spineAdj at ha' hb' hc'
      omega

def Ruler {s : ℕ} (w : Fin s → ℕ) : Prop :=
  ∀ i j k l : Fin s, 0 < w i → 0 < w j → 0 < w k → 0 < w l →
    i.val ≠ j.val → k.val ≠ l.val →
    j.val-i.val + (i.val-j.val) = l.val-k.val + (k.val-l.val) →
      (i=k ∧ j=l) ∨ (i=l ∧ j=k)

theorem ruler_branch {s : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (hc : H.Connected) (f g : Copy H (cat w))
    (hdisj : Disjoint (Set.range (fun e : H.edgeSet => e.val.map f))
                      (Set.range (fun e : H.edgeSet => e.val.map g)))
    (hr : Ruler w)
    {x y : V} (hx : isBranch H x) (hy : isBranch H y) : x = y := by
  by_contra hne
  obtain ⟨i,hfi,hi⟩ := copy_branch_is_heavy f hx
  obtain ⟨j,hfj,hj⟩ := copy_branch_is_heavy f hy
  obtain ⟨k,hgk,hk⟩ := copy_branch_is_heavy g hx
  obtain ⟨l,hgl,hl⟩ := copy_branch_is_heavy g hy
  have hneq : i.val ≠ j.val := by
    intro h
    apply hne
    apply f.injective
    change f x = f y
    rw [hfi,hfj,Fin.ext h]
  have hneq' : k.val ≠ l.val := by
    intro h
    apply hne
    apply g.injective
    change g x = g y
    rw [hgk,hgl,Fin.ext h]
  have he : j.val-i.val + (i.val-j.val) = l.val-k.val + (k.val-l.val) := by
    rw [← cat_spine_dist w, ← cat_spine_dist w, ← hfi, ← hfj, ← hgk, ← hgl,
      copy_preserves_dist hc f, copy_preserves_dist hc g]
  have hsame := hr i j k l hi hj hk hl hneq hneq' he
  have cross {a b : Fin s} {u v u' v' : V} (hab : a.val < b.val)
      (hf1 : f u = .inl a) (hf2 : f v = .inl b)
      (hg1 : g u' = .inl a) (hg2 : g v' = .inl b) : False := by
    let t : Fin s := ⟨a.val+1,by have := b.isLt; omega⟩
    have h1 : (base (f u)).val ≤ a.val := by rw [hf1]; rfl
    have h2 : a.val < (base (f v)).val := by rw [hf2]; exact hab
    have h3 : (base (g u')).val ≤ a.val := by rw [hg1]; rfl
    have h4 : a.val < (base (g v')).val := by rw [hg2]; exact hab
    exact Set.disjoint_left.mp hdisj
      (copy_has_spine_edge hc f (j := t) rfl h1 h2)
      (copy_has_spine_edge hc g (j := t) rfl h3 h4)
  rcases hsame with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases lt_or_gt_of_ne hneq with h | h
  · exact cross h hfi hfj hgk hgl
  · exact cross h hfj hfi hgl hgk
  · exact cross h hfi hfj hgl hgk
  · exact cross h hfj hfi hgk hgl

private instance cat_decidableAdj {s : ℕ} (w : Fin s → ℕ) : DecidableRel (cat w).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i.val+1 = j.val ∨ j.val+1 = i.val))
  | .inl i, .inr p => inferInstanceAs (Decidable (i = p.1))
  | .inr p, .inl i => inferInstanceAs (Decidable (i = p.1))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private theorem leaf_degree_le {s : ℕ} (w : Fin s → ℕ)
    (l : Σ i : Fin s, Fin (w i)) :
    (cat w).degree (.inr l) ≤ 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have h : (cat w).neighborFinset (.inr l) ⊆ {Sum.inl l.1} := by
    intro v hv
    have ha := ((cat w).mem_neighborFinset _ _).mp hv
    rcases v with v|v
    · change v = l.1 at ha
      simp [ha]
    · exact False.elim ha
  simpa using Finset.card_le_card h

private theorem spine_degree_le {s : ℕ} (w : Fin s → ℕ) (i : Fin s) :
    (cat w).degree (.inl i) ≤ w i+2 := by
  classical
  let A : Finset (Fin s) := Finset.univ.filter (spineAdj i)
  let B : Finset (Fin (w i)) := Finset.univ
  let a : Fin s ↪ Vert w := ⟨Sum.inl, Sum.inl_injective⟩
  let b : Fin (w i) ↪ Vert w := ⟨fun j => .inr ⟨i,j⟩, by
    intro x y h
    exact Fin.ext (congrArg (fun p : Σ i : Fin s, Fin (w i) => p.2.val) (Sum.inr.inj h))⟩
  have hA : A.card ≤ 2 := by
    by_contra hn
    obtain ⟨a,b,c,ha,hb,hc,haB,haC,hbC⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < A.card)
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' := (Finset.mem_filter.mp hc).2
    have h1 : a.val ≠ b.val := fun e => haB (Fin.ext e)
    have h2 : a.val ≠ c.val := fun e => haC (Fin.ext e)
    have h3 : b.val ≠ c.val := fun e => hbC (Fin.ext e)
    unfold spineAdj at ha' hb' hc'
    omega
  have h : (cat w).neighborFinset (.inl i) ⊆ A.map a ∪ B.map b := by
    intro v hv
    have ha := ((cat w).mem_neighborFinset _ _).mp hv
    rcases v with v|⟨j,v⟩
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)
    · change i = j at ha
      subst j
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  rw [← card_neighborFinset_eq_degree]
  calc
    _ ≤ (A.map a ∪ B.map b).card := Finset.card_le_card h
    _ ≤ A.card + w i := by
      simpa [B] using Finset.card_union_le (A.map a) (B.map b)
    _ ≤ _ := by omega

private theorem branch_iff_degree {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (x : V) : isBranch H x ↔ 2 < H.degree x := by
  rw [← card_neighborFinset_eq_degree, Finset.two_lt_card_iff]
  unfold isBranch
  simp only [mem_neighborFinset]
  constructor
  · rintro ⟨a,b,c,h1,h2,h3,h4,h5,h6⟩
    exact ⟨a,b,c,h4,h5,h6,h1,h2,h3⟩
  · rintro ⟨a,b,c,h4,h5,h6,h1,h2,h3⟩
    exact ⟨a,b,c,h1,h2,h3,h4,h5,h6⟩

private theorem spine_overlap {s : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (hc : H.Connected) (f g : Copy H (cat w))
    (hdisj : Disjoint (Set.range (fun e : H.edgeSet => e.val.map f))
                      (Set.range (fun e : H.edgeSet => e.val.map g)))
    (i j : Fin s) (fi : .inl i ∈ Set.range f) (fj : .inl j ∈ Set.range f)
    (gi : .inl i ∈ Set.range g) (gj : .inl j ∈ Set.range g) : i=j := by
  wlog hij : i.val ≤ j.val generalizing i j
  · exact (this j i fj fi gj gi (by omega)).symm
  by_contra hn
  have hn' : i.val ≠ j.val := fun e => hn (Fin.ext e)
  let t : Fin s := ⟨i.val+1,by omega⟩
  have he (k : Copy H (cat w)) (a : Sum.inl i ∈ Set.range k) (b : Sum.inl j ∈ Set.range k) :
      s((Sum.inl i : Vert w), Sum.inl t) ∈ Set.range (fun e : H.edgeSet => e.val.map k) := by
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    have h1 : (base (k x)).val ≤ i.val := by rw [hx]; rfl
    have h2 : i.val < (base (k y)).val := by rw [hy]; change i.val < j.val; omega
    exact copy_has_spine_edge hc k (j := t) rfl h1 h2
  exact Set.disjoint_left.mp hdisj (he f fi fj) (he g gi gj)

/-- The joint spine budget, counted through the nonleaves of H. -/
theorem ruler_upper {s d m : ℕ} {w : Fin s → ℕ} (hw : ∀ i, w i ≤ d)
    (hr : Ruler w) (h : hasTwins (cat w) m) : 2*m ≤ s + 2*d + 3 := by
  classical
  obtain ⟨V,hV',H,f,g,hc,hm,hdisj⟩ := h
  have hbranch {x y : V} (hx : isBranch H x) (hy : isBranch H y) : x = y :=
    ruler_branch hc f g hdisj hr hx hy
  have ht : H.IsTree := ⟨hc,(cat_isAcyclic w).comap f.toHom f.injective⟩
  let Z := Finset.univ.filter (fun x : V => H.degree x ≤ 1)
  let P := Finset.univ.filter (fun x : V => ¬ H.degree x ≤ 1)
  let A (k : Copy H (cat w)) := Finset.univ.filter fun i : Fin s => Sum.inl i ∈ Set.range k
  have hnon (k : Copy H (cat w)) : P.card ≤ (A k).card := by
    have him (x : P) : k x = Sum.inl (base (k x)) := by
      have hne := (Finset.mem_filter.mp x.property).2
      cases eq : k x with
      | inl i => rfl
      | inr l =>
        exact False.elim (hne ((k.degree_le x).trans (eq ▸ leaf_degree_le w l)))
    let F (x : P) : A k := ⟨base (k x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, him x⟩⟩
    have hi : Function.Injective F := by
      intro x y he
      apply Subtype.ext
      apply k.injective
      have hb : base (k x) = base (k y) := congrArg Subtype.val he
      exact (him x).trans ((congrArg Sum.inl hb).trans (him y).symm)
    simpa using Fintype.card_le_of_injective F hi
  have hover : (A f ∩ A g).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi1,hi2⟩ := Finset.mem_inter.mp hi
    obtain ⟨hj1,hj2⟩ := Finset.mem_inter.mp hj
    exact spine_overlap hc f g hdisj i j (Finset.mem_filter.mp hi1).2
      (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hj2).2
  have hunion : (A f ∪ A g).card ≤ s := by
    simpa using Finset.card_le_univ (A f ∪ A g)
  have hcards := Finset.card_union_add_card_inter (A f) (A g)
  have hn₁ := hnon f
  have hn₂ := hnon g
  have hsplit : Z.card + P.card = Fintype.card V := by
    simpa [Z,P] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (fun x => H.degree x ≤ 1))
  obtain ⟨v,hv⟩ : ∃ v : V, ∀ x, isBranch H x → x = v := by
    by_cases hb : ∃ v, isBranch H v
    · obtain ⟨v,hv⟩ := hb
      exact ⟨v,fun x hx => hbranch hx hv⟩
    · exact ⟨Classical.choice hc.nonempty,fun x hx => False.elim (hb ⟨x,hx⟩)⟩
  have hMax (x : V) : H.degree x ≤ d+2 := by
    refine (f.degree_le x).trans ?_
    cases h : f x with
    | inl i => exact (spine_degree_le w i).trans (by have := hw i; omega)
    | inr l => exact (leaf_degree_le w l).trans (by omega)
  have hpt (x : V) :
      H.degree x + (if H.degree x ≤ 1 then 1 else 0) ≤ 2 + (if x=v then d else 0) := by
    by_cases hn : H.degree x ≤ 1
    · simp [hn]
      omega
    · simp [hn]
      by_cases hex : x = v
      · simpa [hex,Nat.add_comm] using hMax x
      · simp [hex]
        by_contra hh
        exact hex (hv x ((branch_iff_degree H x).mpr (by omega)))
  have hcard := ht.card_edgeFinset
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hcount : (∑ x : V, if H.degree x ≤ 1 then 1 else 0) = Z.card := by
    simp [Z]
  have hh : (∑ x : V, (H.degree x + (if H.degree x ≤ 1 then 1 else 0))) ≤
             ∑ x : V, (2 + (if x=v then d else 0)) := Finset.sum_le_sum (fun x _ => hpt x)
  simp only [Finset.sum_add_distrib] at hh
  rw [hcount,hsum] at hh
  have hr : (∑ x : V, (2 : ℕ)) + ∑ x : V, (if x = v then d else 0) = 2 * Fintype.card V + d := by
    simp [Nat.mul_comm]
  rw [hr] at hh
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card] at hm
  omega

/-- A ruler with p marks on s positions. -/
def UniqueDistances {s p : ℕ} (e : Fin p ↪ Fin s) : Prop :=
  ∀ a b c d : Fin p, (e a).val ≠ (e b).val → (e c).val ≠ (e d).val →
    (e b).val-(e a).val + ((e a).val-(e b).val) =
      (e d).val-(e c).val + ((e c).val-(e d).val) →
    (e a=e c ∧ e b=e d) ∨ (e a=e d ∧ e b=e c)

/-- The finite graph implication used with Singer's theorem.
The antecedent expresses existence of the ruler and makes no assumption on copies. -/
theorem distribute_on_ruler {s p n : ℕ} (hp : 0 < p) (hn : s ≤ n)
    (e : Fin p ↪ Fin s) (hu : UniqueDistances e) :
    ∃ w : Fin s → ℕ, s + (∑ i, w i) = n ∧
      ∀ m, hasTwins (cat w) m → 2*m ≤ s + 2*((n-s+p-1)/p) + 3 := by
  classical
  let q := (n-s)/p
  let r := (n-s)%p
  let l (a : Fin p) := q + (if a.val < r then 1 else 0)
  let w (i : Fin s) := ∑ a : Fin p, if e a = i then l a else 0
  have hl (a : Fin p) : l a ≤ (n-s+p-1)/p := by
    have hm : r + p*q = n-s := Nat.mod_add_div _ _
    rw [Nat.le_div_iff_mul_le hp, mul_comm]
    unfold l
    split
    · rw [Nat.mul_add, Nat.mul_one]
      omega
    · rw [Nat.add_zero]
      omega
  have hw (i : Fin s) : w i ≤ (n-s+p-1)/p := by
    by_cases h : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h
      simpa [w, e.injective.eq_iff] using hl a
    · have H (a : Fin p) : ¬ e a = i := fun ha => h ⟨a,ha⟩
      simp [w,H]
  have hmarks (i : Fin s) (hi : 0 < w i) : ∃ a, e a = i := by
    by_contra h
    have H (a : Fin p) : ¬ e a = i := fun ha => h ⟨a,ha⟩
    simp [w,H] at hi
  have hruler : Ruler w := by
    intro i j k l hi hj hk hl'
    obtain ⟨a,rfl⟩ := hmarks i hi
    obtain ⟨b,rfl⟩ := hmarks j hj
    obtain ⟨c,rfl⟩ := hmarks k hk
    obtain ⟨d,rfl⟩ := hmarks l hl'
    exact hu a b c d
  have hr : r < p := Nat.mod_lt _ hp
  have hsR : (∑ a : Fin p, if a.val < r then (1 : ℕ) else 0) = r := by
    classical
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun a : Fin p => a.val < r)).card = r := by
      let emb : Fin r ↪ Fin p := ⟨fun a => ⟨a.val, a.isLt.trans hr⟩,
        fun _ _ h => Fin.ext (congrArg (fun a : Fin p => a.val) h)⟩
      have hset : Finset.univ.map emb = Finset.univ.filter (fun a : Fin p => a.val < r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨by rintro ⟨a,rfl⟩; exact a.isLt,
          fun hi => ⟨⟨i.val,hi⟩,rfl⟩⟩
      rw [← hset, Finset.card_map,Finset.card_univ,Fintype.card_fin]
    simp [hcard]
  have hsv : s + ∑ i, w i = n := by
    have hsW : (∑ i, w i) = ∑ a, l a := by
      unfold w
      rw [Finset.sum_comm]
      simp
    rw [hsW]
    unfold l
    rw [Finset.sum_add_distrib, hsR]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmod : r + p*q = n-s := Nat.mod_add_div _ _
    change s + (p*q+r) = n
    omega
  refine ⟨w,hsv, fun m hm => ?_⟩
  exact ruler_upper hw hruler hm

#print axioms distribute_on_ruler
#print axioms ruler_upper
end CaterpillarTwins.Rulers

