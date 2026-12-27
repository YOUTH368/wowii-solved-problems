/- SPDX-License-Identifier: MIT -/
import CategorySlots
namespace AssignmentPrices
variable {V C : Type} [DecidableEq V] [DecidableEq C]

def reassign (a : V→C) (changes : List (V×C)) (v : V) : C :=
  match changes with
  | []=>a v
  | (u,c)::rest=>if v=u then c else reassign a rest v

omit [DecidableEq C] in theorem reassign_outside (a : V→C) (changes : List (V×C)) (v : V)
    (h : v∉changes.map Prod.fst) : reassign a changes v=a v := by
  induction changes with
  | nil=>rfl
  | cons x xs ih=>
    obtain ⟨u,c⟩:=x
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [reassign,h.1,ih h.2]

omit [DecidableEq C] in theorem reassign_at (a : V→C) (changes : List (V×C))
    (hn : (changes.map Prod.fst).Nodup) (v : V) (c : C)
    (h : (v,c)∈changes) : reassign a changes v=c := by
  induction changes with
  | nil=>simp at h
  | cons x xs ih=>
    obtain ⟨u,d⟩:=x
    simp only [List.map_cons,List.nodup_cons] at hn
    simp only [List.mem_cons] at h
    rcases h with hh|hh
    · cases hh; simp [reassign]
    · have hv : v≠u := by
        intro he
        apply hn.1
        exact List.mem_map.mpr ⟨(v,c),hh,he⟩
      simp [reassign,hv,ih hn.2 hh]

omit [DecidableEq C] in theorem reassign_map (a : V→C) (changes : List (V×C))
    (hn : (changes.map Prod.fst).Nodup) :
    (changes.map Prod.fst).map (reassign a changes)=changes.map Prod.snd := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact reassign_at a changes hn x.1 x.2 hx

omit [DecidableEq V] [DecidableEq C] in theorem charge_append (cost : V→C→Int) (a : V→C) (xs ys : List V) :
    charge cost a (xs++ys)=charge cost a xs+charge cost a ys := by
  simp [charge,List.sum_append]

omit [DecidableEq C] in theorem charge_changes (cost : V→C→Int) (a : V→C) (changes : List (V×C))
    (hn : (changes.map Prod.fst).Nodup) :
    charge cost (reassign a changes) (changes.map Prod.fst)=
      (changes.map (fun x=>cost x.1 x.2)).sum := by
  unfold charge
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [Function.comp_apply,reassign_at a changes hn x.1 x.2 hx]

/-- An exchange on distinct moved vertices preserves quota when their new
categories are a permutation of their old categories. Every strict decrease
on the moved vertices yields a strict decrease on the full physical set. -/
theorem exchange_improves (cost : V→C→Int) (a : V→C)
    (changes : List (V×C)) (rest vs : List V)
    (hn : (changes.map Prod.fst).Nodup)
    (hrest : ∀ v∈rest,v∉changes.map Prod.fst)
    (hp : vs.Perm (changes.map Prod.fst++rest))
    (hc : ((changes.map Prod.fst).map a).Perm (changes.map Prod.snd))
    (hgain : (changes.map (fun x=>cost x.1 x.2)).sum <
      charge cost a (changes.map Prod.fst)) :
    (∀ c,quota a vs c=quota (reassign a changes) vs c) ∧
      charge cost (reassign a changes) vs < charge cost a vs := by
  let b := reassign a changes
  have hrest_eq : rest.map b=rest.map a := by
    apply List.map_congr_left
    intro v hv
    exact reassign_outside a changes v (hrest v hv)
  have hm : ((changes.map Prod.fst).map a).Perm ((changes.map Prod.fst).map b) := by
    rw [show (changes.map Prod.fst).map b=changes.map Prod.snd from reassign_map a changes hn]
    exact hc
  have hperm : (vs.map a).Perm (vs.map b) := by
    apply (hp.map a).trans
    apply List.Perm.trans _ (hp.map b).symm
    simp only [List.map_append]
    rw [hrest_eq]
    exact hm.append_right _
  constructor
  · intro c
    have h := hperm.countP_eq (fun d=>decide (d=c))
    simpa [quota,List.countP_map,Function.comp_def] using h
  · change charge cost b vs < charge cost a vs
    rw [charge_perm cost b hp,charge_perm cost a hp,charge_append,charge_append]
    have hr : charge cost b rest=charge cost a rest := by
      unfold charge
      congr 1
      apply List.map_congr_left
      intro v hv
      rw [show b v=a v from reassign_outside a changes v (hrest v hv)]
    rw [hr, show charge cost b (changes.map Prod.fst)=_ from charge_changes cost a changes hn]
    omega

#print axioms reassign_outside
#print axioms reassign_at
#print axioms reassign_map
#print axioms charge_changes
#print axioms exchange_improves
end AssignmentPrices
