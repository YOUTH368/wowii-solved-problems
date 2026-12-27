/- SPDX-License-Identifier: MIT -/
import OptimalDuality
namespace AssignmentPrices
open DirectedEuler
variable {V E : Type}

theorem walk_empty_eq {src dst : E→V} {s t : V} (h : Walk src dst s t []) :
    s=t := by cases h; rfl

theorem walk_snoc_aux {src dst : E→V} {s t : V} {xs : List E}
    (hw : Walk src dst s t xs) :
    ∀ ys e, xs=ys++[e] → Walk src dst s (src e) ys ∧ dst e=t := by
    induction hw with
    | nil v =>
      intro ys e he
      simp at he
    | cons a ha ih =>
      intro ys e he
      cases ys with
      | nil =>
        simp at he
        obtain ⟨he1,he2⟩ := he
        subst e
        have hnil := walk_empty_eq (he2 ▸ ha)
        exact ⟨.nil _,hnil⟩
      | cons b bs =>
        simp only [List.cons_append,List.cons.injEq] at he
        obtain ⟨rfl,he⟩:=he
        obtain ⟨hp,hd⟩:=ih bs e he
        exact ⟨.cons _ hp,hd⟩

theorem walk_snoc_inv {src dst : E→V} {s t : V} {ys : List E} {e : E}
    (h : Walk src dst s t (ys++[e])) :
    Walk src dst s (src e) ys ∧ dst e=t :=
  walk_snoc_aux h ys e rfl

theorem price_walk_lower (src dst : E→V) (w : E→Int) (allowed : List E)
    (price : V→Int) (hprice : ∀ e∈allowed,price (dst e)≤price (src e)+w e)
    (hzero : ∀ v,price v≤0)
    {s t : V} {es : List E} (hw : Walk src dst s t es) (ha : es⊆allowed) :
    price t≤walkWeight w es := by
  have h : price t≤price s+walkWeight w es := by
    induction hw with
    | nil=>simp [walkWeight]
    | cons e hp ih =>
      have h1:=hprice e (ha List.mem_cons_self)
      have h2:=ih (fun _ hm=>ha (List.mem_cons_of_mem _ hm))
      simp only [walkWeight,List.map_cons,List.sum_cons] at h2 ⊢
      omega
  have hs:=hzero s
  omega

/-- A shortest-weight path is chosen with minimum length among tight
paths of bounded length. Its last edge is tight and its predecessor has
strictly smaller depth. No acyclicity is assumed. -/
theorem tight_predecessors (src dst : E→V) (w : E→Int)
    (allowed : List E) (states : List V) (hall : ∀ v,v∈states)
    (hnc : ∀ x es,Walk src dst x x es → es⊆allowed → 0≤walkWeight w es) :
    ∃ price : V→Int,∃ depth : V→Nat,∃ pred : V→Option E,
      (∀ e∈allowed,price (dst e)≤price (src e)+w e) ∧
      (∀ v,depth v<states.length) ∧
      ∀ v,match pred v with
      | none=>price v=0
      | some e=>e∈allowed ∧ dst e=v ∧ depth (src e)<depth v ∧
          price v=price (src e)+w e := by
  classical
  have h (v : V) := minimum_any_start src dst w allowed states hall hnc v
  let start := fun v=>Classical.choose (h v)
  let opt := fun v=>Classical.choose (Classical.choose_spec (h v))
  have hopt0 (v : V) := Classical.choose_spec (Classical.choose_spec (h v))
  let price := fun v=>walkWeight w (opt v)
  have hz : ∀ v,price v≤0 := by
    intro v
    have hmin:=(hopt0 v).2.2.2.2 v [] (.nil _) (by simp)
    exact hmin
  have hprice : ∀ e∈allowed,price (dst e)≤price (src e)+w e := by
    intro e he
    have hwalk : Walk src dst (start (src e)) (dst e) (opt (src e)++[e]) :=
      (hopt0 (src e)).1.append (.cons e (.nil _))
    have hsub : opt (src e)++[e]⊆allowed := by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact (hopt0 (src e)).2.1 hf
      · have hfe : f=e := by simpa using hf
        exact hfe ▸ he
    have hmin:=(hopt0 (dst e)).2.2.2.2 _ _ hwalk hsub
    change price (dst e) ≤ walkWeight w (opt (src e)++[e]) at hmin
    rw [walkWeight_append] at hmin
    simpa [price,walkWeight] using hmin
  have hpath (v : V) : ∃ s es,Walk src dst s v es ∧ es⊆allowed ∧
     (visited dst s es).Nodup ∧ es.length<states.length ∧ price v=walkWeight w es :=
    ⟨start v,opt v,(hopt0 v).1,(hopt0 v).2.1,(hopt0 v).2.2.1,(hopt0 v).2.2.2.1,rfl⟩
  let P := fun v es=>∃ s,Walk src dst s v es ∧ es⊆allowed ∧ price v=walkWeight w es
  have hopt (v : V) : ∃ es∈boundedWords allowed states.length,P v es ∧
      ∀ ys∈boundedWords allowed states.length,P v ys → es.length≤ys.length := by
    obtain ⟨s,es,hw,ha,_,hl,he⟩:=hpath v
    obtain ⟨z,hz,hp,hm⟩:=finite_min_witness (boundedWords allowed states.length) (P v)
      (fun es=>(es.length:Int)) ⟨es,boundedWords_complete allowed states.length es ha (by omega),s,hw,ha,he⟩
    exact ⟨z,hz,hp,fun ys hy hP=>by have hh:=hm ys hy hP;omega⟩
  let path := fun v=>Classical.choose (hopt v)
  have hp (v : V) := Classical.choose_spec (hopt v)
  let depth := fun v=>(path v).length
  have hb (v : V) : depth v<states.length := by
    obtain ⟨s,es,hw,ha,_,hl,he⟩:=hpath v
    have hm:=(hp v).2.2 es (boundedWords_complete allowed states.length es ha (by omega)) ⟨s,hw,ha,he⟩
    exact Nat.lt_of_le_of_lt hm hl
  let pred := fun v=>(path v).getLast?
  refine ⟨price,depth,pred,hprice,hb,?_⟩
  intro v
  have hP := (hp v).2.1
  obtain ⟨s,hw,ha,he⟩:=hP
  rcases List.eq_nil_or_concat (path v) with hpath'|⟨ys,e,hpath'⟩
  · change price v=walkWeight w (path v) at he
    rw [hpath'] at he
    simp [pred,hpath',walkWeight] at he ⊢
    exact he
  · rw [List.concat_eq_append] at hpath'
    change Walk src dst s v (path v) at hw
    change path v⊆allowed at ha
    change price v=walkWeight w (path v) at he
    rw [hpath'] at hw ha he
    obtain ⟨hpre,hdst⟩:=walk_snoc_inv hw
    have hmem : e∈allowed := ha (by simp)
    have hsub : ys⊆allowed := fun _ hm=>ha (List.mem_append_left _ hm)
    have h1:=price_walk_lower src dst w allowed price hprice hz hpre hsub
    have h2:=hprice e hmem
    rw [hdst] at h2
    rw [walkWeight_append] at he
    simp [walkWeight] at he
    have h3 : price (src e)=walkWeight w ys := by unfold walkWeight at h1 ⊢;omega
    have hlen : ys.length≤states.length := by have h:=hb v; simp [depth,hpath'] at h;omega
    have hmin:=(hp (src e)).2.2 ys (boundedWords_complete allowed states.length ys hsub hlen) ⟨s,hpre,hsub,h3⟩
    change (path (src e)).length≤ys.length at hmin
    simp [pred,hpath',hmem,hdst,depth]
    constructor
    · omega
    · unfold walkWeight at h3;omega
#print axioms walk_snoc_inv
#print axioms price_walk_lower
#print axioms tight_predecessors
end AssignmentPrices
