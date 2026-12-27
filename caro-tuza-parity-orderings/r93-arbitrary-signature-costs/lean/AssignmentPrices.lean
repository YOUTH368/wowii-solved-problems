/- SPDX-License-Identifier: MIT -/
import Std
namespace AssignmentPrices
variable {V C : Type} [DecidableEq C]

def charge (cost : V→C→Int) (a : V→C) (vs : List V) : Int :=
  (vs.map (fun v => cost v (a v))).sum

def quota (a : V→C) (vs : List V) (c : C) : Nat :=
  vs.countP (fun v => decide (a v=c))

def quotaPrice (price : C→Int) (q : C→Nat) (cs : List C) : Int :=
  (cs.map (fun c => (q c : Int)*price c)).sum

def dual (price : C→Int) (offset : V→Int) (q : C→Nat) (cs : List C) (vs : List V) : Int :=
  quotaPrice price q cs + (vs.map offset).sum

theorem sum_add (xs : List V) (f g : V→Int) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_le (xs : List V) (f g : V→Int) (h : ∀ x∈xs,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h₁:=h x (by simp)
    have h₂:=ih (fun y hy=>h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem quota_cons (a : V→C) (v : V) (vs : List V) (c : C) :
    quota a (v::vs) c=quota a vs c+(if a v=c then 1 else 0) := by
  simp [quota,List.countP_cons]

theorem one_price (price : C→Int) (cs : List C) (c : C) (hn : cs.Nodup) :
    (cs.map (fun d=>if c=d then price d else 0)).sum=(if c∈cs then price c else 0) := by
  induction cs with
  | nil=>simp
  | cons d ds ih=>
    obtain ⟨hd,hn'⟩:=List.nodup_cons.mp hn
    by_cases h : c=d
    · subst d; simp [ih hn',hd]
    · simp [h,ih hn']

theorem quotaPrice_eq (price : C→Int) (a : V→C) (cs : List C) (vs : List V)
    (hn : cs.Nodup) (hm : ∀ v∈vs,a v∈cs) :
    quotaPrice price (quota a vs) cs=(vs.map (fun v=>price (a v))).sum := by
  induction vs with
  | nil=> induction cs with
    | nil=>rfl
    | cons c cs ih=>simp [quotaPrice,quota] at ih ⊢; exact ih (List.nodup_cons.mp hn).2
  | cons v vs ih=>
    have hmem := hm v (by simp)
    have ht : ∀ u∈vs,a u∈cs := fun u hu=>hm u (by simp [hu])
    have hrec:=ih ht
    have hex : (cs.map (fun c => (quota a (v::vs) c:Int)*price c)) =
      cs.map (fun c=>(quota a vs c:Int)*price c+(if a v=c then price c else 0)) := by
      apply List.map_congr_left
      intro c hc
      rw [quota_cons]
      by_cases h : a v=c <;> simp [h,Int.add_mul]
    unfold quotaPrice at hrec ⊢
    rw [hex,sum_add,one_price price cs _ hn,hrec]
    simp [hmem]
    omega

/-- Any feasible category prices and per-vertex reduced-cost lower bounds
give a lower bound on every physical assignment with the prescribed quota. -/
theorem dual_lower (cost : V→C→Int) (price : C→Int) (offset : V→Int)
    (a : V→C) (cs : List C) (vs : List V) (q : C→Nat)
    (hn : cs.Nodup) (hm : ∀ v∈vs,a v∈cs)
    (hq : ∀ c,q c=quota a vs c)
    (hred : ∀ v∈vs,∀ c∈cs,offset v+price c≤cost v c) :
    dual price offset q cs vs≤charge cost a vs := by
  have hq' : q=quota a vs := funext hq
  subst q
  unfold dual charge
  rw [quotaPrice_eq _ _ _ _ hn hm]
  have h := sum_le vs (fun v=>price (a v)+offset v) (fun v=>cost v (a v))
    (fun v hv=> by have hh:=hred v hv (a v) (hm v hv);omega)
  rwa [sum_add] at h

/-- Complementary slackness without a linear-programming oracle:
a physical assignment meeting its reduced-cost minima attains the dual. -/
theorem dual_exact (cost : V→C→Int) (price : C→Int) (offset : V→Int)
    (a : V→C) (cs : List C) (vs : List V) (q : C→Nat)
    (hn : cs.Nodup) (hm : ∀ v∈vs,a v∈cs)
    (hq : ∀ c,q c=quota a vs c)
    (heq : ∀ v∈vs,offset v+price (a v)=cost v (a v)) :
    dual price offset q cs vs=charge cost a vs := by
  have hq' : q=quota a vs := funext hq
  subst q
  unfold dual charge
  rw [quotaPrice_eq _ _ _ _ hn hm]
  have h : vs.map (fun v=>cost v (a v))=vs.map (fun v=>price (a v)+offset v) := by
    apply List.map_congr_left
    intro v hv
    have he:=heq v hv
    omega
  rw [h,sum_add]

theorem price_certifies_minimum (cost : V→C→Int) (price : C→Int)
    (offset : V→Int) (a b : V→C) (cs : List C) (vs : List V)
    (hn : cs.Nodup) (ha : ∀ v∈vs,a v∈cs) (hb : ∀ v∈vs,b v∈cs)
    (hquota : ∀ c,quota a vs c=quota b vs c)
    (hred : ∀ v∈vs,∀ c∈cs,offset v+price c≤cost v c)
    (heq : ∀ v∈vs,offset v+price (a v)=cost v (a v)) :
    charge cost a vs≤charge cost b vs := by
  rw [←dual_exact cost price offset a cs vs (quota a vs) hn ha (fun _=>rfl) heq]
  exact dual_lower cost price offset b cs vs (quota a vs) hn hb hquota hred

#print axioms quotaPrice_eq
#print axioms dual_lower
#print axioms dual_exact
#print axioms price_certifies_minimum
end AssignmentPrices
