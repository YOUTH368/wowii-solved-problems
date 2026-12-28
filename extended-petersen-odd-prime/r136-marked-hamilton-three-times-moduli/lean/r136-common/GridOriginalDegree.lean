/- SPDX-License-Identifier: MIT -/
import GridLabelRect
namespace GridOriginalDegree
open Finset GridLabelRect LabelledSwitch RectangleIncidence
variable {d L:ℕ} [NeZero L]

def original (c:Fin 3) : Finset (E d L) := univ.filter fun e=>e.1=c

theorem original_mem (c:Fin 3) (e:E d L) : e∈original c ↔ e.1=c := by simp [original]

theorem original_disjoint (c f:Fin 3) (hne:c≠f) : Disjoint (original (d:=d) (L:=L) c) (original f) := by
  apply disjoint_left.mpr
  intro e he hf
  exact hne (((original_mem c e).mp he).symm.trans ((original_mem f e).mp hf))

def predCol (i:Fin d) : Fin d :=
  ⟨if i.val=0 then d-1 else i.val-1,by have:=i.isLt;split <;> omega⟩

def prevH (h:ZMod L) (v:V d L) : E d L :=
  hEdge (predCol v.1) (if v.1.val=0 then v.2-h else v.2)

omit [NeZero L] in
theorem endpoint_h_nonwrap (h B C:ZMod L) (i:Fin d) (r:ZMod L) (hi:i.val+1<d) :
    endpoint h B C (hEdge i r)=s((i,r),(⟨i.val+1,hi⟩,r)) := by
  simp [endpoint,hEdge,hi]

omit [NeZero L] in
theorem endpoint_h_wrap (h B C:ZMod L) (i:Fin d) (r:ZMod L) (hi:¬i.val+1<d) :
    endpoint h B C (hEdge i r)=s((i,r),(⟨0,by have:=i.isLt;omega⟩,r+h)) := by
  simp [endpoint,hEdge,hi]

theorem h_incident_iff (h B C:ZMod L) (hd:3≤d) (v:V d L) (e:E d L) :
    e∈(original (d:=d) (L:=L) 0).filter (fun e=>ends h B C e v=true) ↔
      e=hEdge v.1 v.2 ∨ e=prevH h v := by
  rcases v with ⟨i,r⟩
  constructor
  · intro he
    obtain ⟨hc,hm⟩:=mem_filter.mp he
    have hc':e.1=0:=(original_mem _ _).mp hc
    rcases e with ⟨c,j,s⟩
    change c=0 at hc'
    subst c
    change ends h B C (hEdge j s) (i,r)=true at hm
    simp only [ends,endBool,decide_eq_true_eq] at hm
    by_cases hj:j.val+1<d
    · rw [endpoint_h_nonwrap h B C j s hj] at hm
      rcases Sym2.mem_iff.mp hm with hx|hx
      · left
        exact congrArg (fun v:V d L=>hEdge v.1 v.2) hx.symm
      · right
        have hi:=congrArg (fun v:V d L=>v.1.val) hx
        have hr:=congrArg Prod.snd hx
        change i.val=j.val+1 at hi
        change r=s at hr
        have hi0:i.val≠0:=by omega
        have hp:predCol i=j:=Fin.ext (by simp [predCol,hi0];omega)
        simp [prevH,hEdge,hp,hi0,hr]
    · rw [endpoint_h_wrap h B C j s hj] at hm
      rcases Sym2.mem_iff.mp hm with hx|hx
      · left
        exact congrArg (fun v:V d L=>hEdge v.1 v.2) hx.symm
      · right
        have hi:=congrArg (fun v:V d L=>v.1.val) hx
        have hr:=congrArg Prod.snd hx
        change i.val=0 at hi
        change r=s+h at hr
        have hp:predCol i=j:=Fin.ext (by simp [predCol,hi];have:=j.isLt;omega)
        simp [prevH,hEdge,hp,hi,hr]
  · rintro (rfl|rfl)
    · refine mem_filter.mpr ⟨(original_mem _ _).mpr rfl,?_⟩
      simp only [ends,endBool,decide_eq_true_eq]
      by_cases hi:i.val+1<d
      · rw [endpoint_h_nonwrap h B C i r hi]
        exact Sym2.mem_mk_left _ _
      · rw [endpoint_h_wrap h B C i r hi]
        exact Sym2.mem_mk_left _ _
    · refine mem_filter.mpr ⟨(original_mem _ _).mpr rfl,?_⟩
      simp only [ends,endBool,decide_eq_true_eq,prevH]
      by_cases hi:i.val=0
      · have hn:¬(predCol i).val+1<d:=by simp [predCol,hi];omega
        simp only [hi,if_true]
        rw [endpoint_h_wrap h B C (predCol i) (r-h) hn,sub_add_cancel]
        have he:(⟨0,by have:=i.isLt;omega⟩:Fin d)=i:=Fin.ext hi.symm
        rw [he]
        exact Sym2.mem_mk_right _ _
      · have hn:(predCol i).val+1<d:=by simp [predCol,hi]; have:=i.isLt;omega
        simp only [hi,if_false]
        rw [endpoint_h_nonwrap h B C (predCol i) r hn]
        have he:(⟨(predCol i).val+1,hn⟩:Fin d)=i:=Fin.ext (by simp [predCol,hi];omega)
        rw [he]
        exact Sym2.mem_mk_right _ _

theorem original_H_degree (h B C:ZMod L) (hd:3≤d) (v:V d L) :
    incident (ends h B C) (original 0) v=2 := by
  have he : (original (d:=d) (L:=L) 0).filter (fun e=>ends h B C e v=true)={hEdge v.1 v.2,prevH h v}:=by
    ext e; rw [h_incident_iff h B C hd v e];simp
  have hn : hEdge v.1 v.2≠prevH h v:=by
    intro he
    have hh:=congrArg (fun e:E d L=>e.2.1.val) he
    change v.1.val=(predCol v.1).val at hh
    by_cases hi:v.1.val=0
    · simp [predCol,hi] at hh;omega
    · simp [predCol,hi] at hh;omega
  rw [incident,he,card_pair hn]

theorem v_incident_iff (h B C:ZMod L) (b:Bool) (v:V d L) (e:E d L) :
    e∈(original (d:=d) (L:=L) (vDir b)).filter (fun e=>ends h B C e v=true) ↔
      e=vEdge b v.1 v.2 ∨ e=vEdge b v.1 (v.2-step B C b) := by
  constructor
  · intro he
    obtain ⟨hc,hm⟩:=mem_filter.mp he
    have hc':e.1=vDir b:=(original_mem _ _).mp hc
    rcases e with ⟨c,i,r⟩
    change c=vDir b at hc'
    subst c
    change ends h B C (vEdge b i r) v=true at hm
    simp only [ends,endpoint_v,endBool,decide_eq_true_eq,Sym2.mem_iff] at hm
    rcases hm with he|he
    · left;rw [he];rfl
    · right
      rw [he]
      simp [vEdge]
  · rintro (rfl|rfl)
    · refine mem_filter.mpr ⟨(original_mem _ _).mpr rfl,?_⟩
      simp [ends,endpoint_v,endBool,Sym2.mem_iff]
    · refine mem_filter.mpr ⟨(original_mem _ _).mpr rfl,?_⟩
      simp [ends,endpoint_v,endBool,Sym2.mem_iff]
      
theorem original_V_degree (h B C:ZMod L) (b:Bool) (hs:step B C b≠0) (v:V d L) :
    incident (ends h B C) (original (vDir b)) v=2 := by
  have he : (original (d:=d) (L:=L) (vDir b)).filter (fun e=>ends h B C e v=true)={vEdge b v.1 v.2,vEdge b v.1 (v.2-step B C b)}:=by
    ext e; rw [v_incident_iff h B C b v e];simp
  have hn : vEdge b v.1 v.2≠vEdge b v.1 (v.2-step B C b):=by
    intro he
    have hh:=congrArg (fun e:E d L=>e.2.2) he
    change v.2=v.2-step B C b at hh
    exact hs (by
      have hzero:=congrArg (fun x:ZMod L=>v.2-x) hh
      simpa using hzero.symm)
  rw [incident,he,card_pair hn]

#print axioms original_H_degree
#print axioms original_V_degree
end GridOriginalDegree
