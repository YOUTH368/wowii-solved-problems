/- SPDX-License-Identifier: MIT -/
import RectangleIncidence
import Mathlib.Data.ZMod.Basic
namespace GridLabelRect
open Finset LabelledSwitch RectangleIncidence

abbrev V (d L:ℕ) := Fin d × ZMod L
abbrev E (d L:ℕ) := Fin 3 × Fin d × ZMod L
abbrev R (d L:ℕ) := Fin (d-1) × Bool × ZMod L

variable {d L:ℕ}

def leftCol (i:Fin (d-1)) : Fin d := ⟨i.val,by have:=i.isLt;omega⟩
def rightCol (i:Fin (d-1)) : Fin d := ⟨i.val+1,by have:=i.isLt;omega⟩
def vDir (b:Bool) : Fin 3 := if b then 2 else 1
def step (B C:ZMod L) (b:Bool) := if b then C else B

def hEdge (i:Fin d) (r:ZMod L) : E d L := (0,i,r)
def vEdge (b:Bool) (i:Fin d) (r:ZMod L) : E d L := (vDir b,i,r)

def endpoint (h B C:ZMod L) (e:E d L) : Sym2 (V d L) :=
  if e.1=0 then
    if hi:e.2.1.val+1<d then s((e.2.1,e.2.2),(⟨e.2.1.val+1,hi⟩,e.2.2))
    else s((e.2.1,e.2.2),(⟨0,by have:=e.2.1.isLt;omega⟩,e.2.2+h))
  else s((e.2.1,e.2.2),(e.2.1,e.2.2+(if e.1=1 then B else C)))

theorem endpoint_h (h B C:ZMod L) (i:Fin (d-1)) (r:ZMod L) :
    endpoint h B C (hEdge (leftCol i) r)=s((leftCol i,r),(rightCol i,r)) := by
  simp [endpoint,hEdge,leftCol,rightCol,show i.val+1<d by have:=i.isLt;omega]

theorem endpoint_v (h B C:ZMod L) (b:Bool) (i:Fin d) (r:ZMod L) :
    endpoint h B C (vEdge b i r)=s((i,r),(i,r+step B C b)) := by
  cases b <;> simp [endpoint,vEdge,vDir,step]

def hLabels (B C:ZMod L) (q:R d L) : Finset (E d L) :=
  {hEdge (leftCol q.1) q.2.2,hEdge (leftCol q.1) (q.2.2+step B C q.2.1)}
def vLabels (q:R d L) : Finset (E d L) :=
  {vEdge q.2.1 (leftCol q.1) q.2.2,vEdge q.2.1 (rightCol q.1) q.2.2}

def ends (h B C:ZMod L) (e:E d L) (v:V d L) : Bool := endBool (endpoint h B C e) v

theorem filter_pair_count {α:Type*} [DecidableEq α] (p:α→Bool) (a b:α) (hne:a≠b) :
    (({a,b}:Finset α).filter fun e=>p e=true).card=(if p a then 1 else 0)+(if p b then 1 else 0) := by
  rw [filter_insert,filter_singleton]
  cases ha:p a <;> cases hb:p b <;> simp_all
  
theorem pair_incident (h B C:ZMod L) (a b:E d L)
    (hne:a≠b) (v:V d L) :
    incident (ends h B C) {a,b} v=(if ends h B C a v then 1 else 0)+(if ends h B C b v then 1 else 0) :=
  filter_pair_count (fun e=>ends h B C e v) a b hne

theorem label_balance (h B C:ZMod L) (hB:B≠0) (hC:C≠0) (q:R d L) :
    ∀v,incident (ends h B C) (hLabels B C q) v=incident (ends h B C) (vLabels q) v := by
  rintro v
  rcases q with ⟨i,b,r⟩
  have hs:step B C b≠0:=by cases b <;> assumption
  have hrow:r≠r+step B C b:=by intro he; exact hs (add_left_cancel (show r+step B C b=r+0 by simpa using he.symm))
  have hcol:leftCol i≠rightCol i:=by
    intro he
    have hv:=congrArg Fin.val he
    change i.val=i.val+1 at hv
    omega
  have hh:hEdge (leftCol i) r≠hEdge (leftCol i) (r+step B C b):=by
    intro he
    exact hrow (congrArg (fun e:E d L=>e.2.2) he)
  have hv:vEdge b (leftCol i) r≠vEdge b (rightCol i) r:=by
    intro he
    exact hcol (congrArg (fun e:E d L=>e.2.1) he)
  unfold hLabels vLabels
  rw [pair_incident h B C _ _ hh,pair_incident h B C _ _ hv]
  unfold ends
  rw [endpoint_h,endpoint_h,endpoint_v,endpoint_v]
  have h1 : (leftCol i,r)≠(rightCol i,r):=by intro he; exact hcol (congrArg Prod.fst he)
  have h2 : (leftCol i,r)≠(leftCol i,r+step B C b):=by intro he;exact hrow (congrArg Prod.snd he)
  have h3 : (leftCol i,r)≠(rightCol i,r+step B C b):=by intro he;exact hcol (congrArg Prod.fst he)
  have h4 : (rightCol i,r)≠(leftCol i,r+step B C b):=by intro he;exact hcol (congrArg Prod.fst he).symm
  have h5 : (rightCol i,r)≠(rightCol i,r+step B C b):=by intro he;exact hrow (congrArg Prod.snd he)
  have h6 : (leftCol i,r+step B C b)≠(rightCol i,r+step B C b):=by intro he;exact hcol (congrArg Prod.fst he)
  simp only [endBool,Sym2.mem_iff]
  by_cases ha:v=(leftCol i,r)
  · subst v
    simp [h1,h2,h3]
  by_cases hb:v=(rightCol i,r)
  · subst v
    simp [h1.symm,h4,h5]
  by_cases hc:v=(leftCol i,r+step B C b)
  · subst v
    simp [h2.symm,h4.symm,h6]
  by_cases hd:v=(rightCol i,r+step B C b)
  · subst v
    simp [h3.symm,h5.symm,h6.symm]
  simp [ha,hb,hc,hd]

#print axioms endpoint_h
#print axioms endpoint_v
#print axioms label_balance
end GridLabelRect
