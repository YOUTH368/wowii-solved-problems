/- SPDX-License-Identifier: MIT -/
import OptimalAssignmentPrices
namespace AssignmentPrices
open DirectedEuler
variable {V E C : Type}

theorem minimum_any_start (src dst : E→V) (w : E→Int)
    (allowed : List E) (states : List V) (hall : ∀ v,v∈states)
    (hnc : ∀ x es, Walk src dst x x es → es⊆allowed → 0≤walkWeight w es)
    (t : V) :
    ∃ s es,Walk src dst s t es ∧ es⊆allowed ∧ (visited dst s es).Nodup ∧
      es.length<states.length ∧
      ∀ s' ys,Walk src dst s' t ys → ys⊆allowed → walkWeight w es≤walkWeight w ys := by
  let P := fun es=>∃ s,Walk src dst s t es ∧ es⊆allowed
  obtain ⟨best,_,⟨s,hw,ha⟩,hmin⟩ := finite_min_witness
    (boundedWords allowed states.length) P (walkWeight w)
    ⟨[],boundedWords_complete allowed states.length [] (by simp) (by simp),t,.nil _,by simp⟩
  obtain ⟨final,hf,hfs,hfN,hfle⟩ := reduce_walk w allowed hnc hw ha
  refine ⟨s,final,hf,hfs.subset.trans ha,hfN,simple_length_bound dst states hall s final hfN,?_⟩
  intro s' ys hy hya
  obtain ⟨z,hz,hza,hzN,hzw⟩ := reduce_walk w allowed hnc hy hya
  have hzl := simple_length_bound dst states hall s' z hzN
  have hza' : z⊆allowed := hza.subset.trans hya
  exact Int.le_trans hfle (Int.le_trans
    (hmin z (boundedWords_complete allowed states.length z hza' (by omega)) ⟨s',hz,hza'⟩) hzw)

/-- Equal to shortest paths from an extra root having a zero edge to
each vertex. This avoids any requirement of strong connectivity. -/
theorem any_start_prices (src dst : E→V) (w : E→Int)
    (allowed : List E) (states : List V) (hall : ∀ v,v∈states)
    (hnc : ∀ x es, Walk src dst x x es → es⊆allowed → 0≤walkWeight w es) :
    ∃ price : V→Int,
      (∀ e∈allowed,price (dst e)≤price (src e)+w e) ∧
      ∀ t,∃ s es,Walk src dst s t es ∧ es⊆allowed ∧
        (visited dst s es).Nodup ∧ es.length<states.length ∧ price t=walkWeight w es := by
  have h:=fun t=>minimum_any_start src dst w allowed states hall hnc t
  let start : V→V := fun t=>Classical.choose (h t)
  have hstart t := Classical.choose_spec (h t)
  let path : V→List E := fun t=>Classical.choose (hstart t)
  have hp t := Classical.choose_spec (hstart t)
  let price : V→Int := fun t=>walkWeight w (path t)
  refine ⟨price,?_,?_⟩
  · intro e he
    have hpath : Walk src dst (start (src e)) (dst e) (path (src e)++[e]) :=
      (hp (src e)).1.append (.cons e (.nil _))
    have hsub : path (src e)++[e]⊆allowed := by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact (hp (src e)).2.1 hf
      · have hh : f=e := by simpa using hf
        exact hh ▸ he
    have hmin := (hp (dst e)).2.2.2.2 _ _ hpath hsub
    change price (dst e)≤walkWeight w (path (src e)++[e]) at hmin
    rw [walkWeight_append] at hmin
    simpa [price,walkWeight] using hmin
  · intro t
    exact ⟨start t,path t,(hp t).1,(hp t).2.1,(hp t).2.2.1,(hp t).2.2.2.1,rfl⟩

/-- The discrete quota assignment value has an attaining integer dual
certificate for every optimal physical assignment. It is not just
conditional weak duality; prices are constructed from the actual exchange
arcs and absence of negative cycles, and attained by simple paths. -/
theorem optimal_dual_exists [DecidableEq V] [DecidableEq C]
    (cost : V→C→Int) (a : V→C) (vs : List V) (cs : List C)
    (hn : vs.Nodup) (hc : cs.Nodup) (hall : ∀ c,c∈cs)
    (hopt : ∀ b : V→C, (∀ v∈vs,b v∈cs) →
      (∀ c,quota a vs c=quota b vs c) → charge cost a vs≤charge cost b vs) :
    ∃ price : C→Int, ∃ offset : V→Int,
      (∀ v∈vs,∀ c∈cs,offset v+price c≤cost v c) ∧
      (∀ v∈vs,offset v+price (a v)=cost v (a v)) ∧
      dual price offset (quota a vs) cs vs=charge cost a vs ∧
      ∀ t,∃ s es,Walk (exchangeSrc a) Prod.snd s t es ∧ es⊆exchangeArcs vs cs ∧
        (visited Prod.snd s es).Nodup ∧ es.length<cs.length ∧
        price t=walkWeight (exchangeWeight cost a) es := by
  have ha : ∀ v∈vs,a v∈cs := fun v _=>hall (a v)
  have hnneg := optimal_no_negative_closed cost a vs cs hn ha hopt
  obtain ⟨price,hprice,hpath⟩ := any_start_prices (exchangeSrc a) Prod.snd
    (exchangeWeight cost a) (exchangeArcs vs cs) cs hall hnneg
  let offset := fun v=>cost v (a v)-price (a v)
  have hred : ∀ v∈vs,∀ c∈cs,offset v+price c≤cost v c := by
    intro v hv c hcm
    have hm := (exchangeArcs_mem vs cs (v,c)).mpr ⟨hv,hcm⟩
    have hp := hprice (v,c) hm
    change price c≤price (a v)+(cost v c-cost v (a v)) at hp
    change cost v (a v)-price (a v)+price c≤cost v c
    omega
  have heq : ∀ v∈vs,offset v+price (a v)=cost v (a v) := by
    intro v _
    change cost v (a v)-price (a v)+price (a v)=cost v (a v)
    omega
  exact ⟨price,offset,hred,heq,dual_exact cost price offset a cs vs (quota a vs) hc ha (fun _=>rfl) heq,hpath⟩

#print axioms minimum_any_start
#print axioms any_start_prices
#print axioms optimal_dual_exists
end AssignmentPrices
