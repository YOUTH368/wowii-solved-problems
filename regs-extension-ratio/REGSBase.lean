import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite
import Lean.Elab.Tactic.Omega

namespace REGS.ExtensionRatio

abbrev ArcRel (V : Type) := V → V → Prop

def Oriented {V : Type} (D : ArcRel V) : Prop :=
  ∀ ⦃x y⦄, D x y → ¬ D y x

def TopOrder {n : ℕ} (A : ArcRel (Fin n)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ ⦃x y⦄, A x y → p x < p y

def Acyclic {V : Type} (A : ArcRel V) : Prop :=
  ∀ x, ¬ Relation.TransGen A x x

def MaxAcyclic {V : Type} (D A : ArcRel V) : Prop :=
  Acyclic A ∧ (∀ ⦃x y⦄, A x y → D x y) ∧
    ∀ C : ArcRel V, Acyclic C → (∀ ⦃x y⦄, A x y → C x y) →
      (∀ ⦃x y⦄, C x y → D x y) → ∀ ⦃x y⦄, C x y → A x y

theorem acyclic_of_rank {V : Type} {A : ArcRel V} {r : V → Nat}
    (hr : ∀ ⦃x y⦄, A x y → r x < r y) : Acyclic A := by
  intro x h
  have hpath {a b : V} (hab : Relation.TransGen A a b) : r a < r b := by
    induction hab with
    | single he => exact hr he
    | tail _ he ih => exact ih.trans (hr he)
  exact (lt_irrefl _) (hpath h)

theorem maxAcyclic_of_backward_paths {V : Type} {D A : ArcRel V}
    (hA : Acyclic A) (hsub : ∀ ⦃x y⦄, A x y → D x y)
    (hback : ∀ ⦃x y⦄, D x y → ¬ A x y → Relation.TransGen A y x) :
    MaxAcyclic D A := by
  refine ⟨hA,hsub,?_⟩
  intro C hC hAC hCD x y hxy
  by_contra hn
  have h := hback (hCD hxy) hn
  have hc : Relation.TransGen C y x :=
    Relation.TransGen.mono (fun _ _ hp => hAC hp) y x h
  exact hC y (.tail hc hxy)

def layer {n : ℕ} (x : Fin n) : Nat :=
  if x.val = 1 then 1 else if x.val = 0 ∨ x.val % 2 = 1 then 0 else 2

def hubArcs {n : ℕ} (x y : Fin n) : Prop :=
  (layer x = 0 ∧ layer y = 1) ∨ (layer x = 1 ∧ layer y = 2)

def pathArc {n : ℕ} (x y : Fin n) : Prop := y.val = x.val + 1

def ambient {n : ℕ} (x y : Fin n) : Prop := hubArcs x y ∨ pathArc x y
def many {n : ℕ} (x y : Fin n) : Prop := ambient x y ∧ layer x < layer y
def one {n : ℕ} (x y : Fin n) : Prop := ambient x y ∧ x < y

theorem layer_center {n : ℕ} (hn : 2 ≤ n) : layer (⟨1,by omega⟩ : Fin n) = 1 := by
  simp [layer]

theorem layer_eq_one_iff {n : ℕ} (x : Fin n) : layer x = 1 ↔ x.val = 1 := by
  unfold layer
  split <;> simp_all
  split <;> simp_all

theorem hub_increases_layer {n : ℕ} {x y : Fin n} (h : hubArcs x y) :
    layer x < layer y := by
  rcases h with h|h <;> rw [h.1,h.2] <;> decide

theorem path_layer_cases {n : ℕ} {x y : Fin n} (h : pathArc x y) :
    layer x < layer y ∨ (layer x = 2 ∧ layer y = 0) := by
  unfold pathArc at h
  unfold layer
  split <;> split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega

theorem ambient_oriented {n : ℕ} : Oriented (@ambient n) := by
  intro x y hxy hyx
  rcases hxy with hxy|hxy <;> rcases hyx with hyx|hyx
  · have h₁ := hub_increases_layer hxy
    have h₂ := hub_increases_layer hyx
    omega
  · have h := hub_increases_layer hxy
    have hp := path_layer_cases hyx
    rcases hp with hp|hp
    · omega
    · rcases hxy with q|q <;> omega
  · have h := hub_increases_layer hyx
    have hp := path_layer_cases hxy
    rcases hp with hp|hp
    · omega
    · rcases hyx with q|q <;> omega
  · unfold pathArc at *
    omega

theorem many_maximal {n : ℕ} (hn : 2 ≤ n) : MaxAcyclic (@ambient n) many := by
  refine maxAcyclic_of_backward_paths (acyclic_of_rank (r := layer) (fun {_ _} h => h.2))
    (fun {_ _} h => h.1) ?_
  intro x y hxy hnA
  have hfalse : ¬ layer x < layer y := fun h => hnA ⟨hxy,h⟩
  have hpath : pathArc x y := by
    rcases hxy with hh|hh
    · exact (hfalse (hub_increases_layer hh)).elim
    · exact hh
  have ht := (path_layer_cases hpath).resolve_left hfalse
  let c : Fin n := ⟨1,by omega⟩
  have hc : layer c = 1 := layer_center hn
  have hyc : hubArcs y c := Or.inl ⟨ht.2,hc⟩
  have hcx : hubArcs c x := Or.inr ⟨hc,ht.1⟩
  exact .tail (.single ⟨.inl hyc,hub_increases_layer hyc⟩)
    ⟨.inl hcx,hub_increases_layer hcx⟩

theorem one_path {n : ℕ} (a : Fin n) : ∀ b : Fin n, a < b →
    Relation.TransGen one a b := by
  intro b hb
  let P (k : Nat) := ∀ (x : Fin n), x.val = k → a < x → Relation.TransGen one a x
  have hP (k : Nat) : P k := by
    induction k with
    | zero => intro x hx hax; have := hax; change a.val < x.val at this; omega
    | succ k ih =>
      intro x hx hax
      change a.val < x.val at hax
      let pred : Fin n := ⟨k, by have := x.isLt; omega⟩
      have hpred : pathArc pred x := by simpa [pathArc,pred,Nat.succ_eq_add_one] using hx
      have hp : pred < x := by change k < x.val; omega
      have he : one pred x := ⟨.inr hpred,hp⟩
      by_cases ha : a.val = k
      · have hae : a = pred := Fin.ext ha
        rw [hae]
        exact .single he
      · have hap : a < pred := by change a.val < k; omega
        exact .tail (ih pred rfl hap) he
  exact hP b.val b rfl hb

theorem one_maximal {n : ℕ} : MaxAcyclic (@ambient n) one := by
  refine maxAcyclic_of_backward_paths (acyclic_of_rank (r := fun x : Fin n => x.val)
    (fun {_ _} h => h.2)) (fun {_ _} h => h.1) ?_
  intro x y hxy hn
  have hne : x ≠ y := fun he => ambient_oriented hxy (by simpa [he] using hxy)
  have hlt : y < x := lt_of_le_of_ne (le_of_not_gt (fun h => hn ⟨hxy,h⟩)) (Ne.symm hne)
  exact one_path y x hlt

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.many_maximal
#print axioms REGS.ExtensionRatio.one_maximal

namespace REGS.ExtensionRatio

noncomputable def extCount (n : ℕ) (A : ArcRel (Fin n)) : Nat := by
  classical exact Fintype.card {p : Equiv.Perm (Fin n) // TopOrder A p}

theorem topOrder_mono_on_path {n : ℕ} {A : ArcRel (Fin n)} {p : Equiv.Perm (Fin n)}
    (hp : TopOrder A p) {a b : Fin n} (h : Relation.TransGen A a b) : p a < p b := by
  induction h with
  | single h => exact hp h
  | tail _ h ih => exact ih.trans (hp h)

theorem one_extCount (n : ℕ) : extCount n one = 1 := by
  classical
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨Equiv.refl _, fun {_ _} h => h.2⟩, ?_⟩
  intro p
  apply Subtype.ext
  have hm : StrictMono p.val := fun a b h => topOrder_mono_on_path p.property (one_path a b h)
  have hi := hm.eq_id
  exact Equiv.ext (congrFun hi)

abbrev Block (k : ℕ) := Fin k ⊕ (Unit ⊕ Fin k)

def slotFun {k : ℕ} (hk : 0 < k) : Block k → Fin (2*k+1)
  | .inl i => ⟨if i.val = 0 then 0 else 2*i.val+1, by split <;> have := i.isLt <;> omega⟩
  | .inr (.inl _) => ⟨1,by omega⟩
  | .inr (.inr i) => ⟨2*i.val+2,by have := i.isLt; omega⟩

def rankFun {k : ℕ} : Block k → Fin (2*k+1)
  | .inl i => ⟨i.val,by have := i.isLt; omega⟩
  | .inr (.inl _) => ⟨k,by omega⟩
  | .inr (.inr i) => ⟨k+1+i.val,by have := i.isLt; omega⟩

theorem slotFun_inj {k : ℕ} (hk : 0 < k) : Function.Injective (slotFun hk) := by
  rintro (a | (_ | a)) (b | (_ | b)) h
  all_goals try rfl
  all_goals have hv := congrArg Fin.val h
  all_goals simp only [slotFun] at hv
  · apply congrArg Sum.inl
    apply Fin.ext
    split at hv <;> split at hv <;> omega
  · split at hv <;> omega
  · split at hv <;> omega
  · split at hv <;> omega
  · omega
  · split at hv <;> omega
  · omega
  · apply congrArg Sum.inr
    apply congrArg Sum.inr
    exact Fin.ext (by omega)

theorem rankFun_inj (k : ℕ) : Function.Injective (@rankFun k) := by
  rintro (a | (_ | a)) (b | (_ | b)) h
  all_goals try rfl
  all_goals have hv := congrArg Fin.val h
  all_goals simp only [rankFun] at hv
  · apply congrArg Sum.inl
    exact Fin.ext hv
  · have := a.isLt
    omega
  · have := a.isLt
    omega
  · have := b.isLt
    omega
  · omega
  · have := b.isLt
    omega
  · omega
  · apply congrArg Sum.inr
    apply congrArg Sum.inr
    exact Fin.ext (by omega)

theorem block_card (k : ℕ) : Fintype.card (Block k) = Fintype.card (Fin (2*k+1)) := by
  simp only [Block,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  omega

noncomputable def slotEquiv {k : ℕ} (hk : 0 < k) : Block k ≃ Fin (2*k+1) :=
  Equiv.ofBijective (slotFun hk) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨slotFun_inj hk,block_card k⟩)

noncomputable def rankEquiv (k : ℕ) : Block k ≃ Fin (2*k+1) :=
  Equiv.ofBijective rankFun ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rankFun_inj k,block_card k⟩)

def blockPerm {k : ℕ} (p q : Equiv.Perm (Fin k)) : Equiv.Perm (Block k) :=
  Equiv.sumCongr p (Equiv.sumCongr (Equiv.refl Unit) q)

noncomputable def assembled {k : ℕ} (hk : 0 < k) (p q : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (2*k+1)) :=
  (slotEquiv hk).symm.trans ((blockPerm p q).trans (rankEquiv k))

theorem layer_slot_left {k : ℕ} (hk : 0 < k) (a : Fin k) :
    layer (slotEquiv hk (.inl a)) = 0 := by
  change layer (slotFun hk (.inl a)) = 0
  simp only [slotFun,layer]
  by_cases ha : a.val = 0
  · simp [ha]
  · have h2 : (2*a.val+1)%2 = 1 := by omega
    simp [ha,h2]
    omega

theorem layer_slot_middle {k : ℕ} (hk : 0 < k) (a : Unit) :
    layer (slotEquiv hk (.inr (.inl a))) = 1 := by
  change layer (slotFun hk (.inr (.inl a))) = 1
  simp [slotFun,layer]

theorem layer_slot_right {k : ℕ} (hk : 0 < k) (a : Fin k) :
    layer (slotEquiv hk (.inr (.inr a))) = 2 := by
  change layer (slotFun hk (.inr (.inr a))) = 2
  simp only [slotFun,layer]
  have h1 : 2*a.val+2 ≠ 1 := by omega
  simp [h1]

theorem assembled_simp {k : ℕ} (hk : 0 < k) (p q : Equiv.Perm (Fin k)) (x : Block k) :
    assembled hk p q (slotEquiv hk x) = rankEquiv k (blockPerm p q x) := by
  simp [assembled]

theorem assembled_isTopOrder {k : ℕ} (hk : 0 < k) (p q : Equiv.Perm (Fin k)) :
    TopOrder many (assembled hk p q) := by
  intro a b hab
  obtain ⟨a,rfl⟩ := (slotEquiv hk).surjective a
  obtain ⟨b,rfl⟩ := (slotEquiv hk).surjective b
  have hs := hab.2
  rw [assembled_simp,assembled_simp]
  rcases a with a| (a|a) <;> rcases b with b| (b|b) <;>
    simp only [layer_slot_left,layer_slot_middle,layer_slot_right] at hs <;> try omega
  all_goals change (rankFun (blockPerm p q _)).val < (rankFun (blockPerm p q _)).val
  all_goals simp [blockPerm,rankFun]
  all_goals try have := (p a).isLt
  all_goals omega

theorem assembled_inj {k : ℕ} (hk : 0 < k) :
    Function.Injective
      (fun pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) => assembled hk pq.1 pq.2) := by
  intro pq qr h
  have hAt (x : Block k) : blockPerm pq.1 pq.2 x = blockPerm qr.1 qr.2 x :=
    (rankEquiv k).injective (by simpa only [assembled_simp] using (Equiv.congr_fun h (slotEquiv hk x)))
  apply Prod.ext
  · exact Equiv.ext fun i => Sum.inl.inj (hAt (.inl i))
  · exact Equiv.ext fun i => Sum.inr.inj (Sum.inr.inj (hAt (.inr (.inr i))))

theorem many_extCount_lower {k : ℕ} (hk : 0 < k) :
    Nat.factorial k * Nat.factorial k ≤ extCount (2*k+1) many := by
  classical
  let f (pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
      {p : Equiv.Perm (Fin (2*k+1)) // TopOrder many p} :=
    ⟨assembled hk pq.1 pq.2,assembled_isTopOrder hk pq.1 pq.2⟩
  have hf : Function.Injective f := fun _ _ h => assembled_inj hk (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,extCount] using h

theorem odd_family {k : ℕ} (hk : 0 < k) :
    ∃ (D A B : ArcRel (Fin (2*k+1))), Oriented D ∧ MaxAcyclic D A ∧ MaxAcyclic D B ∧
      Nat.factorial k * Nat.factorial k ≤ extCount (2*k+1) A ∧
      extCount (2*k+1) B = 1 :=
  ⟨ambient,many,one,ambient_oriented,many_maximal (by omega),one_maximal,
    many_extCount_lower hk,one_extCount _⟩

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.odd_family

namespace REGS.ExtensionRatio

theorem separator_image {k : ℕ} (hk : 0 < k) {p : Equiv.Perm (Fin (2*k+1))}
    (hP : TopOrder many p) :
    (p (slotEquiv hk (.inr (.inl ())))).val = k := by
  let c := slotEquiv hk (.inr (.inl ()))
  have hc : layer c = 1 := layer_slot_middle hk ()
  have hb (i : Fin k) : p (slotEquiv hk (.inl i)) < p c := by
    have hh : hubArcs (slotEquiv hk (.inl i)) c := .inl ⟨layer_slot_left hk i,hc⟩
    exact hP ⟨.inl hh,hub_increases_layer hh⟩
  have ht (i : Fin k) : p c < p (slotEquiv hk (.inr (.inr i))) := by
    have hh : hubArcs c (slotEquiv hk (.inr (.inr i))) :=
      .inr ⟨hc,layer_slot_right hk i⟩
    exact hP ⟨.inl hh,hub_increases_layer hh⟩
  let bottom (i : Fin k) : Fin (p c).val :=
    ⟨(p (slotEquiv hk (.inl i))).val, hb i⟩
  have hbi : Function.Injective bottom := by
    intro i j h
    have hv : (bottom i).val = (bottom j).val := congrArg Fin.val h
    exact Sum.inl.inj ((slotEquiv hk).injective (p.injective (Fin.ext hv)))
  let top (i : Fin k) : Fin (2*k-(p c).val) :=
    ⟨(p (slotEquiv hk (.inr (.inr i)))).val-(p c).val-1,
      by have hi := (p (slotEquiv hk (.inr (.inr i)))).isLt
         have hh : (p c).val < (p (slotEquiv hk (.inr (.inr i)))).val := ht i
         omega⟩
  have hti : Function.Injective top := by
    intro i j he
    have h : (top i).val = (top j).val := congrArg Fin.val he
    have hi : (p c).val < (p (slotEquiv hk (.inr (.inr i)))).val := ht i
    have hj : (p c).val < (p (slotEquiv hk (.inr (.inr j)))).val := ht j
    change (p (slotEquiv hk (.inr (.inr i)))).val-(p c).val-1 =
      (p (slotEquiv hk (.inr (.inr j)))).val-(p c).val-1 at h
    exact Sum.inr.inj (Sum.inr.inj ((slotEquiv hk).injective (p.injective (Fin.ext (by omega)))))
  have hleft := Fintype.card_le_of_injective bottom hbi
  have hright := Fintype.card_le_of_injective top hti
  simp only [Fintype.card_fin] at hleft hright
  change (p c).val = k
  omega

theorem assembled_surj {k : ℕ} (hk : 0 < k) {p : Equiv.Perm (Fin (2*k+1))}
    (hP : TopOrder many p) :
    ∃ (r s : Equiv.Perm (Fin k)), assembled hk r s = p := by
  let c := slotEquiv hk (.inr (.inl ()))
  have hc : layer c = 1 := layer_slot_middle hk ()
  have hsep : (p c).val = k := separator_image hk hP
  have hb (i : Fin k) : (p (slotEquiv hk (.inl i))).val < k := by
    have hh : hubArcs (slotEquiv hk (.inl i)) c := .inl ⟨layer_slot_left hk i,hc⟩
    have h : (p (slotEquiv hk (.inl i))).val < (p c).val :=
      hP ⟨.inl hh,hub_increases_layer hh⟩
    rwa [hsep] at h
  have ht (i : Fin k) : k < (p (slotEquiv hk (.inr (.inr i)))).val := by
    have hh : hubArcs c (slotEquiv hk (.inr (.inr i))) :=
      .inr ⟨hc,layer_slot_right hk i⟩
    have h : (p c).val < (p (slotEquiv hk (.inr (.inr i)))).val :=
      hP ⟨.inl hh,hub_increases_layer hh⟩
    rwa [hsep] at h
  let bottom (i : Fin k) : Fin k :=
    ⟨(p (slotEquiv hk (.inl i))).val,hb i⟩
  have hbi : Function.Injective bottom := by
    intro i j h
    have hv : (bottom i).val = (bottom j).val := congrArg Fin.val h
    exact Sum.inl.inj ((slotEquiv hk).injective (p.injective (Fin.ext hv)))
  let top (i : Fin k) : Fin k :=
    ⟨(p (slotEquiv hk (.inr (.inr i)))).val-k-1,
      by have hi := (p (slotEquiv hk (.inr (.inr i)))).isLt
         have hh := ht i
         omega⟩
  have hti : Function.Injective top := by
    intro i j he
    have h : (top i).val = (top j).val := congrArg Fin.val he
    have hi := ht i
    have hj := ht j
    change (p (slotEquiv hk (.inr (.inr i)))).val-k-1 =
      (p (slotEquiv hk (.inr (.inr j)))).val-k-1 at h
    exact Sum.inr.inj (Sum.inr.inj ((slotEquiv hk).injective (p.injective (Fin.ext (by omega)))))
  let r := Equiv.ofBijective bottom ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hbi,rfl⟩)
  let s := Equiv.ofBijective top ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hti,rfl⟩)
  refine ⟨r,s,Equiv.ext ?_⟩
  intro x
  obtain ⟨a,rfl⟩ := (slotEquiv hk).surjective x
  rw [assembled_simp]
  apply Fin.ext
  rcases a with a| (a|a)
  · rfl
  · cases a
    exact hsep.symm
  · change k+1+((p (slotEquiv hk (.inr (.inr a)))).val-k-1) =
      (p (slotEquiv hk (.inr (.inr a)))).val
    have := ht a
    omega

theorem many_extCount_exact {k : ℕ} (hk : 0 < k) :
    extCount (2*k+1) many = Nat.factorial k * Nat.factorial k := by
  classical
  let f (pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
      {p : Equiv.Perm (Fin (2*k+1)) // TopOrder many p} :=
    ⟨assembled hk pq.1 pq.2,assembled_isTopOrder hk pq.1 pq.2⟩
  have hf : Function.Injective f := fun _ _ h => assembled_inj hk (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨r,s,h⟩ := assembled_surj hk p.property
    exact ⟨(r,s),Subtype.ext h⟩
  have h := Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
  simpa only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,extCount] using h.symm

theorem odd_family_exact {k : ℕ} (hk : 0 < k) :
    ∃ (D A B : ArcRel (Fin (2*k+1))), Oriented D ∧ MaxAcyclic D A ∧ MaxAcyclic D B ∧
      extCount (2*k+1) A = Nat.factorial k * Nat.factorial k ∧
      extCount (2*k+1) B = 1 :=
  ⟨ambient,many,one,ambient_oriented,many_maximal (by omega),one_maximal,
    many_extCount_exact hk,one_extCount _⟩

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.odd_family_exact

namespace REGS.ExtensionRatio

def cover {V : Type} (P : ArcRel V) (x y : V) : Prop :=
  P x y ∧ ∀ z, P x z → ¬ P z y

def Comparable {V : Type} (P : ArcRel V) (x y : V) : Prop := P x y ∨ P y x

def CompatibleCovers {V : Type} (P Q : ArcRel V) : Prop :=
  (∀ ⦃x y⦄, cover P x y → Comparable Q x y) ∧
  (∀ ⦃x y⦄, cover Q x y → Comparable P x y) ∧
  (∀ ⦃x y⦄, cover P x y → ¬ cover Q y x)

def extendOne {V : Type} (A : ArcRel V) (x y : V) (a b : V) : Prop :=
  A a b ∨ (a = x ∧ b = y)

theorem added_path_decomp {V : Type} {A : ArcRel V} {x y a b : V}
    (h : Relation.TransGen (extendOne A x y) a b) :
    Relation.TransGen A a b ∨ (Relation.ReflTransGen A a x ∧ Relation.ReflTransGen A y b) := by
  induction h with
  | single h =>
    rcases h with hh|⟨rfl,rfl⟩
    · exact .inl (.single hh)
    · exact .inr ⟨.refl,.refl⟩
  | tail _ h ih =>
    rcases h with ht|⟨rfl,rfl⟩ <;> rcases ih with ih|⟨ha,hb⟩
    · exact .inl (.tail ih ht)
    · exact .inr ⟨ha,.tail hb ht⟩
    · exact .inr ⟨ih.to_reflTransGen,.refl⟩
    · exact .inr ⟨ha,.refl⟩

theorem maximal_backward {V : Type} {D A : ArcRel V} (hD : Oriented D)
    (hA : MaxAcyclic D A) {x y : V} (hxy : D x y) (hn : ¬ A x y) :
    Relation.TransGen A y x := by
  by_contra h
  have hne : x ≠ y := by
    intro e
    exact hD hxy (by simpa only [e] using hxy)
  let C := extendOne A x y
  have hC : Acyclic C := by
    intro a ha
    rcases added_path_decomp ha with hA'|⟨hp,hq⟩
    · exact hA.1 a hA'
    · have hA' := hq.trans hp
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hA' with he|ht
      · exact hne he
      · exact h ht
  have hAD : ∀ ⦃a b⦄, A a b → C a b := fun {_ _} h => .inl h
  have hCD : ∀ ⦃a b⦄, C a b → D a b := by
    intro a b hab
    rcases hab with ha|⟨rfl,rfl⟩
    · exact hA.2.1 ha
    · exact hxy
  exact hn (hA.2.2 C hC hAD hCD (.inr ⟨rfl,rfl⟩))

theorem maximal_comparable {V : Type} {D A : ArcRel V} (hD : Oriented D)
    (hA : MaxAcyclic D A) {x y : V} (hxy : D x y) :
    Comparable (Relation.TransGen A) x y := by
  by_cases h : A x y
  · exact .inl (.single h)
  · exact .inr (maximal_backward hD hA hxy h)

theorem cover_reaches_arc {V : Type} {A : ArcRel V} {x y : V}
    (h : cover (Relation.TransGen A) x y) : A x y := by
  obtain ⟨hxy,hNo⟩ := h
  cases hxy with
  | single h => exact h
  | tail hp he => exact (hNo _ hp (.single he)).elim

theorem compatible_of_maximal_realization {V : Type} {D A B : ArcRel V}
    (hD : Oriented D) (hA : MaxAcyclic D A) (hB : MaxAcyclic D B) :
    CompatibleCovers (Relation.TransGen A) (Relation.TransGen B) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    exact maximal_comparable hD hB (hA.2.1 (cover_reaches_arc h))
  · intro x y h
    exact maximal_comparable hD hA (hB.2.1 (cover_reaches_arc h))
  · intro x y hp hq
    exact hD (hA.2.1 (cover_reaches_arc hp)) (hB.2.1 (cover_reaches_arc hq))

theorem realize_one_of_cover {V : Type} {P D : ArcRel V}
    (hi : ∀ x, ¬ P x x) (ht : ∀ ⦃x y z⦄, P x y → P y z → P x z)
    (hgen : ∀ ⦃x y⦄, P x y → Relation.TransGen (cover P) x y)
    (hD : ∀ ⦃x y⦄, D x y → Comparable P x y)
    (hs : ∀ ⦃x y⦄, cover P x y → D x y) :
    let A : ArcRel V := fun x y => D x y ∧ P x y
    MaxAcyclic D A ∧ Relation.TransGen A = P := by
  dsimp only
  let A : ArcRel V := fun x y => D x y ∧ P x y
  have hPA {x y : V} (hp : P x y) : Relation.TransGen A x y :=
    Relation.TransGen.mono (fun _ _ h => ⟨hs h,h.1⟩) x y (hgen hp)
  have hAP {x y : V} (hp : Relation.TransGen A x y) : P x y := by
    induction hp with
    | single h => exact h.2
    | tail _ h ih => exact ht ih h.2
  change MaxAcyclic D A ∧ Relation.TransGen A = P
  refine ⟨maxAcyclic_of_backward_paths (fun x hx => hi x (hAP hx)) (fun {_ _} h => h.1) ?_,
    funext (fun x => funext (fun y => propext ⟨hAP,hPA⟩))⟩
  intro x y h hn
  exact hPA ((hD h).resolve_left (fun hp => hn ⟨h,hp⟩))

theorem cover_compatibility_realization {V : Type} {P Q : ArcRel V}
    (hPi : ∀ x, ¬ P x x) (hPt : ∀ ⦃x y z⦄, P x y → P y z → P x z) (hQi : ∀ x, ¬ Q x x) (hQt : ∀ ⦃x y z⦄, Q x y → Q y z → Q x z)
    (hPg : ∀ ⦃x y⦄, P x y → Relation.TransGen (cover P) x y)
    (hQg : ∀ ⦃x y⦄, Q x y → Relation.TransGen (cover Q) x y) :
    CompatibleCovers P Q ↔
      ∃ D A B : ArcRel V, Oriented D ∧ MaxAcyclic D A ∧ MaxAcyclic D B ∧
        Relation.TransGen A = P ∧ Relation.TransGen B = Q := by
  constructor
  · intro h
    let D : ArcRel V := fun x y => cover P x y ∨ cover Q x y
    have hD : Oriented D := by
      intro x y hp hq
      rcases hp with hp|hp <;> rcases hq with hq|hq
      · exact hPi x (hPt hp.1 hq.1)
      · exact h.2.2 hp hq
      · exact h.2.2 hq hp
      · exact hQi x (hQt hp.1 hq.1)
    have hRP := realize_one_of_cover hPi hPt hPg (D := D)
      (fun {_ _} hd => hd.elim (fun hp => .inl hp.1) (fun hq => h.2.1 hq))
      (fun {_ _} hp => .inl hp)
    have hRQ := realize_one_of_cover hQi hQt hQg (D := D)
      (fun {_ _} hd => hd.elim (fun hp => h.1 hp) (fun hq => .inl hq.1))
      (fun {_ _} hq => .inr hq)
    exact ⟨D,_,_,hD,hRP.1,hRQ.1,hRP.2,hRQ.2⟩
  · rintro ⟨D,A,B,hD,hA,hB,hAP,hBQ⟩
    rw [← hAP, ← hBQ]
    exact compatible_of_maximal_realization hD hA hB

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.cover_compatibility_realization

namespace REGS.ExtensionRatio

def pairLeft {n : ℕ} (i : Fin (n/2)) : Fin n := ⟨2*i.val, by have := i.isLt; omega⟩
def pairRight {n : ℕ} (i : Fin (n/2)) : Fin n := ⟨2*i.val+1, by have := i.isLt; omega⟩

def swapSlotsFun {n : ℕ} (bits : Fin (n/2) → Bool) (x : Fin n) : Fin n :=
  if h : x.val/2 < n/2 then
    if bits ⟨x.val/2,h⟩ then
      if he : x.val%2=0 then ⟨x.val+1,by omega⟩ else ⟨x.val-1,by omega⟩
    else x
  else x

theorem pairLR_ne {n : ℕ} (i : Fin (n/2)) : pairLeft i ≠ pairRight i := by
  intro h
  have q := congrArg Fin.val h
  change 2*i.val = 2*i.val+1 at q
  omega

theorem swapSlots_at_left {n : ℕ} (bits : Fin (n/2) → Bool) (i : Fin (n/2)) :
    swapSlotsFun bits (pairLeft i) = if bits i then pairRight i else pairLeft i := by
  have hd : (pairLeft i).val/2 = i.val := by change 2*i.val/2 = i.val; omega
  have hh : (pairLeft i).val/2 < n/2 := hd.symm ▸ i.isLt
  have hi : (⟨(pairLeft i).val/2,hh⟩ : Fin (n/2)) = i := Fin.ext hd
  have hm : (pairLeft i).val%2=0 := by change (2*i.val)%2=0; omega
  unfold swapSlotsFun
  rw [dif_pos hh,hi,dif_pos hm]
  rfl

theorem swapSlots_at_right {n : ℕ} (bits : Fin (n/2) → Bool) (i : Fin (n/2)) :
    swapSlotsFun bits (pairRight i) = if bits i then pairLeft i else pairRight i := by
  have hd : (pairRight i).val/2 = i.val := by change (2*i.val+1)/2 = i.val; omega
  have hh : (pairRight i).val/2 < n/2 := hd.symm ▸ i.isLt
  have hi : (⟨(pairRight i).val/2,hh⟩ : Fin (n/2)) = i := Fin.ext hd
  have hm : (pairRight i).val%2 ≠ 0 := by change (2*i.val+1)%2 ≠ 0; omega
  have hs : (⟨(pairRight i).val-1,by have := (pairRight i).isLt; omega⟩ : Fin n) =
      pairLeft i := Fin.ext (by change (2*i.val+1)-1=2*i.val; omega)
  unfold swapSlotsFun
  rw [dif_pos hh,hi,dif_neg hm,hs]

theorem belongs_pair {n : ℕ} {x : Fin n} (h : x.val/2<n/2) :
    x = pairLeft (⟨x.val/2,h⟩ : Fin (n/2)) ∨ x = pairRight (⟨x.val/2,h⟩ : Fin (n/2)) := by
  by_cases h0 : x.val%2=0
  · exact .inl (Fin.ext (by change x.val=2*(x.val/2); omega))
  · exact .inr (Fin.ext (by change x.val=2*(x.val/2)+1; omega))

theorem swapSlots_involutive {n : ℕ} (bits : Fin (n/2) → Bool) :
    Function.Involutive (swapSlotsFun bits) := by
  intro x
  by_cases h : x.val/2<n/2
  · obtain hx|hx := belongs_pair h <;> rw [hx] <;>
      cases hb : bits (⟨x.val/2,h⟩ : Fin (n/2)) <;>
      simp [swapSlots_at_left,swapSlots_at_right,hb]
  · have hh : swapSlotsFun bits x = x := by unfold swapSlotsFun; rw [dif_neg h]
    rw [hh,hh]

def swapSlots {n : ℕ} (bits : Fin (n/2) → Bool) : Equiv.Perm (Fin n) :=
  (swapSlots_involutive bits).toPerm _

theorem swapSlots_div {n : ℕ} (bits : Fin (n/2) → Bool) (x : Fin n) :
    (swapSlots bits x).val/2 = x.val/2 := by
  change (swapSlotsFun bits x).val/2 = x.val/2
  by_cases h : x.val/2<n/2
  · obtain hx|hx := belongs_pair h <;> rw [hx] <;>
      cases hb : bits (⟨x.val/2,h⟩ : Fin (n/2)) <;>
      simp only [swapSlots_at_left,swapSlots_at_right,hb,Bool.coe_false,
        if_true, if_false] <;> simp only [pairLeft,pairRight] <;> omega
  · unfold swapSlotsFun
    rw [dif_neg h]

theorem swapSlots_order {n : ℕ} (bits : Fin (n/2) → Bool) {x y : Fin n}
    (hxy : x < y) (hbits : ∀ i, x = pairLeft i → y = pairRight i → bits i = false) :
    swapSlots bits x < swapSlots bits y := by
  have hx := swapSlots_div bits x
  have hy := swapSlots_div bits y
  have hxy' : x.val<y.val := hxy
  by_cases hs : x.val/2 < y.val/2
  · change (swapSlots bits x).val < (swapSlots bits y).val
    omega
  · have heq : x.val/2 = y.val/2 := by omega
    have hI : x.val/2 < n/2 := by have := y.isLt; omega
    let i : Fin (n/2) := ⟨x.val/2,hI⟩
    have xl : x = pairLeft i := Fin.ext (by change x.val=2*(x.val/2); omega)
    have yr : y = pairRight i := Fin.ext (by change y.val=2*(x.val/2)+1; omega)
    have hf := hbits i xl yr
    change swapSlotsFun bits x < swapSlotsFun bits y
    simpa [xl,yr,swapSlots_at_left,swapSlots_at_right,hf] using hxy

noncomputable def pairsMask {n : ℕ} (K : Fin (n/2) → Prop)
    (bits : Fin (n/2) → Bool) : Fin (n/2) → Bool := by
  classical exact fun i => if K i then bits i else false

def leftVertex {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin (n/2)) : Fin n :=
  p.symm (pairLeft i)
def rightVertex {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin (n/2)) : Fin n :=
  p.symm (pairRight i)

def flipVertices {n : ℕ} (p : Equiv.Perm (Fin n)) (bits : Fin (n/2) → Bool) :
    Equiv.Perm (Fin n) := p.trans ((swapSlots bits).trans p.symm)

theorem flip_left {n : ℕ} (p : Equiv.Perm (Fin n)) (bits : Fin (n/2) → Bool)
    (i : Fin (n/2)) :
    flipVertices p bits (leftVertex p i) =
      if bits i then rightVertex p i else leftVertex p i := by
  simp only [flipVertices,leftVertex,rightVertex,Equiv.trans_apply,Equiv.apply_symm_apply]
  change p.symm (swapSlotsFun bits (pairLeft i)) = _
  rw [swapSlots_at_left]
  split <;> rfl

theorem flip_right {n : ℕ} (p : Equiv.Perm (Fin n)) (bits : Fin (n/2) → Bool)
    (i : Fin (n/2)) :
    flipVertices p bits (rightVertex p i) =
      if bits i then leftVertex p i else rightVertex p i := by
  simp only [flipVertices,leftVertex,rightVertex,Equiv.trans_apply,Equiv.apply_symm_apply]
  change p.symm (swapSlotsFun bits (pairRight i)) = _
  rw [swapSlots_at_right]
  split <;> rfl

theorem freeSwap_isTopOrder {n : ℕ} {B : ArcRel (Fin n)} (p : Equiv.Perm (Fin n))
    (hp : TopOrder B p) (bits : Fin (n/2) → Bool) :
    TopOrder B (p.trans (swapSlots
      (pairsMask (fun i => ¬ B (leftVertex p i) (rightVertex p i)) bits))) := by
  classical
  intro x y h
  apply swapSlots_order _ (hp h)
  intro i hx hy
  have h1 : x = leftVertex p i := by unfold leftVertex; rw [← hx]; exact (p.symm_apply_apply x).symm
  have h2 : y = rightVertex p i := by unfold rightVertex; rw [← hy]; exact (p.symm_apply_apply y).symm
  simp [pairsMask,← h1,← h2,h]

end REGS.ExtensionRatio

namespace REGS.ExtensionRatio

theorem flip_decoding {n : ℕ} {a b c d : Fin n} (hne : a ≠ b)
    (sign : a < b ↔ c < d) (X Y : Bool)
    (hl : (if X then b else a) = (if Y then d else c))
    (hr : (if X then a else b) = (if Y then c else d)) : X = Y := by
  have contra : ¬ (a < b ↔ b < a) := by
    intro h
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact hlt.not_gt (h.mp hlt)
    · exact hgt.not_gt (h.mpr hgt)
  cases X <;> cases Y
  · rfl
  · simp at hl hr
    exact (contra (by simpa only [← hl, ← hr] using sign)).elim
  · simp at hl hr
    exact (contra (by simpa only [← hl, ← hr] using sign)).elim
  · rfl

theorem comparable_sign {n : ℕ} {A : ArcRel (Fin n)} {x y : Fin n}
    (h : Comparable (Relation.TransGen A) x y) {p q : Equiv.Perm (Fin n)}
    (hp : TopOrder A p) (hq : TopOrder A q) : p x < p y ↔ q x < q y := by
  rcases h with h | h
  · exact iff_of_true (topOrder_mono_on_path hp h) (topOrder_mono_on_path hq h)
  · exact iff_of_false (topOrder_mono_on_path hp h).not_gt (topOrder_mono_on_path hq h).not_gt

theorem pair_upper_with_topOrder {n : ℕ} {D A B : ArcRel (Fin n)}
    (hD : Oriented D) (hA : MaxAcyclic D A) (hB : ∀ ⦃x y⦄, B x y → D x y)
    (pB : Equiv.Perm (Fin n)) (hpB : TopOrder B pB) :
    2^(n/2) * extCount n A ≤ Nat.factorial n * extCount n B := by
  classical
  let K (i : Fin (n/2)) := B (leftVertex pB i) (rightVertex pB i)
  let aOut (p : Equiv.Perm (Fin n)) (bits : Fin (n/2) → Bool) :=
    (flipVertices pB (pairsMask K bits)).trans p
  let bOut (bits : Fin (n/2) → Bool) :=
    pB.trans (swapSlots (pairsMask (fun i => ¬ K i) bits))
  let f (z : {p : Equiv.Perm (Fin n) // TopOrder A p} × (Fin (n/2) → Bool)) :
      Equiv.Perm (Fin n) × {p : Equiv.Perm (Fin n) // TopOrder B p} :=
    (aOut z.1.val z.2,⟨bOut z.2,freeSwap_isTopOrder pB hpB z.2⟩)
  have haL (p : Equiv.Perm (Fin n)) (bits : Fin (n/2) → Bool) (i : Fin (n/2))
      (hi : K i) :
      aOut p bits (leftVertex pB i) =
        if bits i then p (rightVertex pB i) else p (leftVertex pB i) := by
    change p (flipVertices pB (pairsMask K bits) (leftVertex pB i)) = _
    rw [flip_left]
    simp only [pairsMask,if_pos hi]
    split <;> rfl
  have haR (p : Equiv.Perm (Fin n)) (bits : Fin (n/2) → Bool) (i : Fin (n/2))
      (hi : K i) :
      aOut p bits (rightVertex pB i) =
        if bits i then p (leftVertex pB i) else p (rightVertex pB i) := by
    change p (flipVertices pB (pairsMask K bits) (rightVertex pB i)) = _
    rw [flip_right]
    simp only [pairsMask,if_pos hi]
    split <;> rfl
  have hbL (bits : Fin (n/2) → Bool) (i : Fin (n/2)) (hi : ¬ K i) :
      bOut bits (leftVertex pB i) = if bits i then pairRight i else pairLeft i := by
    change swapSlotsFun (pairsMask (fun j => ¬ K j) bits) (pB (leftVertex pB i)) = _
    simp [leftVertex,swapSlots_at_left,pairsMask,hi]
  have hf : Function.Injective f := by
    intro x y h
    have hAeq : aOut x.1.val x.2 = aOut y.1.val y.2 := congrArg Prod.fst h
    have hBeq : bOut x.2 = bOut y.2 := congrArg (fun z => z.2.val) h
    have hbits : x.2 = y.2 := by
      funext i
      by_cases hi : K i
      · have hh := comparable_sign (maximal_comparable hD hA (hB hi))
            x.1.property y.1.property
        have hl := Equiv.congr_fun hAeq (leftVertex pB i)
        have hr := Equiv.congr_fun hAeq (rightVertex pB i)
        rw [haL _ _ _ hi,haL _ _ _ hi] at hl
        rw [haR _ _ _ hi,haR _ _ _ hi] at hr
        have hn : x.1.val (leftVertex pB i) ≠ x.1.val (rightVertex pB i) := fun he =>
          pairLR_ne i (pB.symm.injective (x.1.val.injective he))
        exact flip_decoding hn hh _ _ hl hr
      · have he := Equiv.congr_fun hBeq (leftVertex pB i)
        rw [hbL _ _ hi,hbL _ _ hi] at he
        cases hx : x.2 i <;> cases hy : y.2 i
        · rfl
        · simp [hx,hy] at he
          exact (pairLR_ne i he).elim
        · simp [hx,hy] at he
          exact (pairLR_ne i he.symm).elim
        · rfl
    apply Prod.ext ?_ hbits
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rw [hbits] at hAeq
    obtain ⟨v,rfl⟩ := (flipVertices pB (pairsMask K y.2)).surjective a
    exact Equiv.congr_fun hAeq v
  have hfin := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,Nat.mul_comm,extCount] using hfin

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.pair_upper_with_topOrder

namespace REGS.ExtensionRatio

def TopoVertices (n : ℕ) := Fin n

theorem finite_acyclic_has_topOrder {n : ℕ} {B : ArcRel (Fin n)} (hB : Acyclic B) :
    ∃ p : Equiv.Perm (Fin n), TopOrder B p := by
  classical
  let _ : PartialOrder (TopoVertices n) := {
    le := fun x y => Relation.ReflTransGen B x y
    le_refl := fun _ => .refl
    le_trans := fun _ _ _ x y => x.trans y
    le_antisymm := by
      intro x y hx hy
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hx with he|hxy
      · exact he.symm
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hy with he|hyx
      · exact he
      · exact (hB x (hxy.trans hyx)).elim }
  let e : Fin n ≃ LinearExtension (TopoVertices n) := Equiv.refl (Fin n)
  let _ : Fintype (LinearExtension (TopoVertices n)) := Fintype.ofEquiv _ e
  have hc : Fintype.card (LinearExtension (TopoVertices n)) = n :=
    (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  let I := (Fintype.orderIsoFinOfCardEq (LinearExtension (TopoVertices n)) hc).symm
  refine ⟨I.toEquiv,?_⟩
  intro x y h
  have hxy : Relation.ReflTransGen B x y := .single h
  let j := toLinearExtension (α := TopoVertices n)
  have hle := j.monotone (a := x) (b := y) hxy
  have hne : j x ≠ j y := by
    intro he
    have hh : x = y := he
    have h' : B x x := by simpa only [← hh] using h
    exact hB x (.single h')
  exact I.strictMono (lt_of_le_of_ne hle hne)

theorem pair_upper {n : ℕ} {D A B : ArcRel (Fin n)}
    (hD : Oriented D) (hA : MaxAcyclic D A) (hB : MaxAcyclic D B) :
    2^(n/2) * extCount n A ≤ Nat.factorial n * extCount n B := by
  obtain ⟨p,hp⟩ := finite_acyclic_has_topOrder hB.1
  exact pair_upper_with_topOrder hD hA hB.2.1 p hp

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.pair_upper

namespace REGS.ExtensionRatio

def strictRel {V : Type} (P : PartialOrder V) : ArcRel V :=
  letI : PartialOrder V := P
  fun x y => x < y

theorem strictRel_irrefl {V : Type} (P : PartialOrder V) :
    ∀ x, ¬ strictRel P x x := by
  let _ : PartialOrder V := P
  exact lt_irrefl

theorem strictRel_trans {V : Type} (P : PartialOrder V) :
    ∀ ⦃x y z⦄, strictRel P x y → strictRel P y z → strictRel P x z := by
  let _ : PartialOrder V := P
  exact fun {_ _ _} h₁ h₂ => lt_trans h₁ h₂

theorem strictRel_cover_generated {V : Type} [Finite V] (P : PartialOrder V) :
    ∀ ⦃x y⦄, strictRel P x y → Relation.TransGen (cover (strictRel P)) x y := by
  let _ : PartialOrder V := P
  let _ : LocallyFiniteOrder V := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  intro x y h
  exact (lt_iff_transGen_covBy).mp h

theorem finite_cover_compatibility_realization {V : Type} [Finite V] (P Q : PartialOrder V) :
    CompatibleCovers (strictRel P) (strictRel Q) ↔
      ∃ D A B : ArcRel V, Oriented D ∧ MaxAcyclic D A ∧ MaxAcyclic D B ∧
        Relation.TransGen A = strictRel P ∧ Relation.TransGen B = strictRel Q :=
  cover_compatibility_realization (strictRel_irrefl P)
    (fun {_ _ _} h₁ h₂ => strictRel_trans P h₁ h₂) (strictRel_irrefl Q)
    (fun {_ _ _} h₁ h₂ => strictRel_trans Q h₁ h₂)
    (fun {_ _} h => strictRel_cover_generated P h)
    (fun {_ _} h => strictRel_cover_generated Q h)

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.finite_cover_compatibility_realization
