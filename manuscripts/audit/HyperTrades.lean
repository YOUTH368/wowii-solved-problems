import HyperPadding
import HyperCancellation

noncomputable section
namespace HyperPadding
open Finset HyperCycles
variable {n : Cycles} {u : ℕ}

abbrev PEdge (n : Cycles) (u : ℕ) := Finset (V n ⊕ Fin u)
def possible (n : Cycles) (u : ℕ) : Finset (PEdge n u) :=
  (univ : Finset (V n ⊕ Fin u)).powersetCard (3 + u)

def signCount (x : Bits n) (f : PEdge n u → ℕ) (e : PEdge n u) : ℤ :=
  if e ∈ lifted u x then f e else -(f e : ℤ)

def paddedTrade (u : ℕ) (x : Bits n) (distinct : Bool) (t : ℕ) : Prop :=
  ∃ f : PEdge n u → ℕ,
    (∀ v, ∑ e ∈ (possible n u).filter (fun e => v ∈ e), signCount x f e = 0) ∧
    (∑ e ∈ possible n u, if e ∈ lifted u x then f e else 0) = t ∧
    (∑ e ∈ possible n u, if e ∈ lifted u x then 0 else f e) = t ∧
    (distinct = true → ∀ e ∈ possible n u, f e ≤ 1)

lemma total_sign {α : Type*} [DecidableEq α] (D H : Finset α) (f : α → ℕ) (t : ℕ)
    (h : (∑ e ∈ D, if e ∈ H then f e else 0) = t)
    (h' : (∑ e ∈ D, if e ∈ H then 0 else f e) = t) :
    (∑ e ∈ D, if e ∈ H then (f e : ℤ) else -(f e : ℤ)) = 0 := by
  have hs : ((∑ e ∈ D, if e ∈ H then f e else 0) : ℤ) -
      ((∑ e ∈ D, if e ∈ H then 0 else f e) : ℤ) = 0 := by
    have h1 := congrArg Nat.cast (α := ℕ) (β := ℤ) h
    have h2 := congrArg Nat.cast (α := ℕ) (β := ℤ) h'
    push_cast at h1 h2
    rw [h1,h2,sub_self]
  rw [← sum_sub_distrib] at hs
  simpa [ite_sub_ite] using hs

lemma padAllowed {e : Edge n} (he : e ∈ allEdges n) :
    padEdge e ∈ possible n u := by
  rw [possible,mem_powersetCard,padEdge_card,Fintype.card_fin,(allEdges_iff_card e).mp he]
  exact ⟨subset_univ _,rfl⟩

lemma in_lifted (x : Bits n) (e : Edge n) : padEdge e ∈ lifted u x ↔ e ∈ graph x := by
  rw [lifted,pad,mem_image]
  constructor
  · rintro ⟨a,ha,he⟩
    rwa [← padEdge_injective he]
  · exact fun h => ⟨e,h,rfl⟩

lemma support_pad {x : Bits n} {f : PEdge n u → ℕ}
    (ht : (∑ e ∈ possible n u,signCount x f e) = 0)
    (hb : ∀ v, ∑ e ∈ (possible n u).filter (fun e => v ∈ e), signCount x f e = 0) :
    ∀ e ∈ possible n u, e ∉ pad (allEdges n) → f e = 0 := by
  intro e he hn
  have hn' : ¬ ∀ b : Fin u, Sum.inr b ∈ e := by
    intro hall
    have hc := (mem_powersetCard.mp he).2
    have hp := pad_strip e hall
    have hq := congrArg Finset.card hp
    rw [padEdge_card,Fintype.card_fin,hc] at hq
    exact hn (mem_image.mpr ⟨stripEdge e,(allEdges_iff_card _).mpr (by omega), hp⟩)
  obtain ⟨b,hb'⟩ := not_forall.mp hn'
  let D := (possible n u).filter (fun e => Sum.inr b ∉ e)
  have hz : (∑ e ∈ D, signCount x f e) = 0 := by
    have hp := sum_filter_add_sum_filter_not (possible n u) (fun e => Sum.inr b ∈ e) (signCount x f)
    rw [ht,hb,zero_add] at hp
    exact hp
  have hn0 : ∀ a ∈ D, a ∉ lifted u x := by
    intro a ha h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp ha).2 (inr_mem_padEdge _ _)
  have hs : (∑ a ∈ D, (f a : ℤ)) = 0 := by
    have hh : (∑ a ∈ D, signCount x f a) = ∑ a ∈ D, -(f a : ℤ) := by
      apply sum_congr rfl
      intro a ha
      simp [signCount,hn0 a ha]
    rw [hh, sum_neg_distrib] at hz
    exact neg_eq_zero.mp hz
  have ha := (sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ D) => Int.natCast_nonneg (f a))).mp
    hs e (mem_filter.mpr ⟨he,hb'⟩)
  exact_mod_cast ha

lemma sum_lift {A : Type} [AddCommMonoid A] (f : PEdge n u → ℕ)
    (hs : ∀ e ∈ possible n u, e ∉ pad (allEdges n) → f e = 0)
    (g : PEdge n u → A) (hz : ∀ e, f e = 0 → g e = 0) :
    ∑ e ∈ possible n u, g e = ∑ e ∈ allEdges n, g (padEdge e) := by
  have hp : pad (allEdges n) ⊆ possible n u := image_subset_iff.mpr fun _ he => padAllowed he
  rw [← sum_subset hp (fun e he hn => hz e (hs e he hn)),pad,sum_image padEdge_injective.injOn]

theorem trade_lift_iff (u : ℕ) (x : Bits n) (distinct : Bool) (t : ℕ) :
    paddedTrade u x distinct t ↔ trade x distinct t := by
  constructor
  · rintro ⟨f,hb,h,h',hd⟩
    have hs := support_pad (x := x) (f := f) (total_sign _ _ _ _ h h') hb
    refine ⟨fun e => f (padEdge e),?_,?_,?_,fun ht e he => hd ht _ (padAllowed he)⟩
    · intro v
      have hh := hb (Sum.inl v)
      rw [sum_filter,sum_lift f hs _ (by intro e he; simp [signCount,he])] at hh
      rw [sum_filter]
      simpa only [signCount,in_lifted,inl_mem_padEdge,net] using hh
    · rw [sum_lift f hs _ (by intro e he; simp [he])] at h
      simpa only [in_lifted] using h
    · rw [sum_lift f hs _ (by intro e he; simp [he])] at h'
      simpa only [in_lifted] using h'
  · rintro ⟨f,hb,h,h',hd⟩
    let g : PEdge n u → ℕ := fun e => if e ∈ pad (allEdges n) then f (stripEdge e) else 0
    have hs : ∀ e ∈ possible n u, e ∉ pad (allEdges n) → g e = 0 := by
      intro e _ hn
      simp [g,hn]
    have hg (e : Edge n) (he : e ∈ allEdges n) : g (padEdge e) = f e := by
      have hm : padEdge e ∈ pad (β := Fin u) (allEdges n) := mem_image_of_mem _ he
      simp [g,hm]
    have hnet (e : Edge n) (he : e ∈ allEdges n) :
        signCount x g (padEdge e) = net x f e := by simp [signCount,net,hg e he,in_lifted]
    refine ⟨g,?_,?_,?_,?_⟩
    · intro v
      rw [sum_filter,sum_lift g hs _ (by intro e he; simp [he,signCount])]
      cases v with
      | inl v =>
        have hv := hb v
        rw [sum_filter] at hv
        refine Eq.trans ?_ hv
        apply sum_congr rfl
        intro e he
        simp [hnet e he]
      | inr b =>
        refine Eq.trans ?_ (total_sign _ _ _ _ h h')
        apply sum_congr rfl
        intro e he
        simp [hnet e he,net]
    · rw [sum_lift g hs _ (by intro e he; simp [he])]
      refine Eq.trans ?_ h
      apply sum_congr rfl
      intro e he
      simp [hg e he,in_lifted]
    · rw [sum_lift g hs _ (by intro e he; simp [he])]
      refine Eq.trans ?_ h'
      apply sum_congr rfl
      intro e he
      simp [hg e he,in_lifted]
    · intro ht e _
      by_cases hm : e ∈ pad (allEdges n)
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
        rw [hg _ ha]
        exact hd ht a ha
      · simp [g,hm]

theorem all_cancellation_orders (u : ℕ) (x : Bits n) (distinct : Bool) (t : ℕ) :
    paddedTrade u x distinct t ↔ ∃ m : Fin n.q → ℕ,
      (distinct = true → ∀ j, m j ≤ 1) ∧ (∑ j, (n.r j + 3) * m j) = t := by
  rw [trade_lift_iff, cancellation_orders]
end HyperPadding

