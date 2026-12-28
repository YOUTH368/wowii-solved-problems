/- SPDX-License-Identifier: MIT -/
import LabelledSwitch
import Mathlib.Data.Sym.Sym2
namespace RectangleIncidence
open Finset LabelledSwitch

variable {V : Type*} [DecidableEq V]
def endBool (e:Sym2 V) (v:V) : Bool := decide (v∈e)

def horizontal (u v x y:V) : Finset (Sym2 V) := {s(u,v),s(x,y)}
def vertical (u v x y:V) : Finset (Sym2 V) := {s(u,x),s(v,y)}

omit [DecidableEq V] in
theorem horizontal_ne (u v x y:V) (hu:x≠u) (hv:y≠u) : s(u,v)≠s(x,y) := by
  intro h
  have hm : u∈s(x,y):=h ▸ Sym2.mem_mk_left u v
  exact (Sym2.mem_iff.mp hm).elim (fun hh=>hu hh.symm) (fun hh=>hv hh.symm)

theorem incidence_eq (u v x y:V) (huv:u≠v) (hux:u≠x) (huy:u≠y)
    (hvx:v≠x) (hvy:v≠y) (hxy:x≠y) :
    ∀z,incident endBool (horizontal u v x y) z=incident endBool (vertical u v x y) z := by
  intro z
  have hh:=horizontal_ne u v x y hux.symm huy.symm
  have hv:=horizontal_ne u x v y huv.symm huy.symm
  unfold incident horizontal vertical
  simp only [filter_insert, filter_singleton, endBool, decide_eq_true_eq, Sym2.mem_iff]
  by_cases a:z=u
  · subst z
    simp [huv,hux,huy]
  by_cases b:z=v
  · subst z
    simp [huv.symm,hvx,hvy]
  by_cases c:z=x
  · subst z
    simp [hux.symm,hvx.symm,hxy]
  by_cases d:z=y
  · subst z
    simp [huy.symm,hvy.symm,hxy.symm]
  simp [a,b,c,d]

#print axioms incidence_eq
end RectangleIncidence
