import HyperIsolates
noncomputable section
namespace HyperPadding
open Finset
open HyperCycles (Cycles V Bits)
variable {α : Type} [DecidableEq α] {n : Cycles}

def feasible (k : ℕ) (F G : Hyper α) := Uniform k G ∧ ∀ v, degree G v = degree F v
def move (k b : ℕ) (iso : Bool) (F G : Hyper α) :=
  feasible k F G ∧ ((F \ G).card ≤ b ∨ (iso = true ∧ ∃ p : α ≃ α, rename p F = G))

def reaches (k b : ℕ) (iso : Bool) (F G : Hyper α) :=
  Relation.ReflTransGen (move k b iso) F G

def universal (k N b : ℕ) (iso : Bool) :=
  ∀ (A : Type) [Fintype A] [DecidableEq A], Fintype.card A = N →
  ∀ F G : Hyper A, Uniform k F → feasible k F G → reaches k b iso F G

theorem budget_exists (k N : ℕ) (iso : Bool) : ∃ b, universal k N b iso := by
  refine ⟨2^N,?_⟩
  intro A _ _ hn F G _ hh
  apply Relation.ReflTransGen.single
  exact ⟨hh,Or.inl ((card_le_univ _).trans (by simp [hn]))⟩

open scoped Classical
def budget (k N : ℕ) (iso : Bool) := Nat.find (budget_exists k N iso)

theorem quotient_bound (k N : ℕ) : budget k N true ≤ budget k N false := by
  apply Nat.find_min'
  intro A _ _ hn F G hu h
  have hp := Nat.find_spec (budget_exists k N false) A hn F G hu h
  have hm : @move A _ k (budget k N false) false ≤ @move A _ k (budget k N false) true := by
    rintro X Y ⟨h1,h2 | ⟨hf,_⟩⟩
    · exact ⟨h1,Or.inl h2⟩
    · contradiction
  exact Relation.ReflTransGen.mono hm F G hp

abbrev Nodes (n : Cycles) (u m : ℕ) := (V n ⊕ Fin u) ⊕ Fin m
def family (u m : ℕ) (x : Bits n) : Hyper (Nodes n u m) := extra m (lifted u x)

theorem family_exact (u m : ℕ) (x : Bits n) (H : Hyper (Nodes n u m)) :
    feasible (3+u) (family u m x) H ↔ ∃ z : Bits n, H = family u m z := by
  rw [feasible,family,extra_fiber]
  constructor
  · rintro ⟨G,hu,hd,rfl⟩
    obtain ⟨z,rfl⟩ := (lifted_fiber_iff u x G).mp ⟨hu,hd⟩
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,lifted_uniform u z,lifted_same_degree u z x,rfl⟩

theorem family_iso (u m : ℕ) (x z : Bits n) (p : Nodes n u m ≃ Nodes n u m)
    (he : rename p (family u m x) = family u m z) : x = z := by
  by_cases hq : n.q = 0
  · funext j
    have := j.isLt
    omega
  have hp (a : V n ⊕ Fin u) : 0 < degree (lifted u x) a := by
    cases a with
    | inl v =>
      rw [lifted,pad_degree_left]
      change 0 < HyperCycles.degree (HyperCycles.graph x) v
      rw [HyperCycles.graph_degree,HyperCycles.Gred,
        HyperCycles.degree_union HyperCycles.red_pos_disj,HyperCycles.red_degree]
      omega
    | inr i =>
      rw [lifted,pad_degree_right]
      let v : V n := (0,⟨⟨0,Nat.pos_of_ne_zero hq⟩,0⟩)
      exact lt_of_le_of_lt (Nat.zero_le _) (degree_lt x v)
  obtain ⟨q,hq⟩ := extra_isomorphism _ _ p hp he
  exact lifted_iso u x z q hq

theorem family_inj (n : Cycles) (u m : ℕ) : Function.Injective (@family n u m) := by
  intro x z h
  have he : HyperCycles.cost x z = 0 := by
    rw [← lifted_exact_cost u,← extra_difference m]
    change (family u m x \ family u m z).card = 0
    simp [h]
  funext j
  by_contra hn
  have := HyperCycles.cost_coordinate x z j hn
  omega

theorem isolated (u m b : ℕ) (iso : Bool) (h : ∀ j, b < n.r j + 3)
    (x : Bits n) {H} (hs : move (3+u) b iso (family u m x) H) : H = family u m x := by
  obtain ⟨hf,hc⟩ := hs
  obtain ⟨z,rfl⟩ := (family_exact _ _ _ _).mp hf
  suffices x = z by rw [this]
  rcases hc with hc | ⟨_,p,hp⟩
  · rw [family,family,extra_difference,lifted_exact_cost] at hc
    funext j
    by_contra hn
    exact not_le.mpr (h j) (le_trans (HyperCycles.cost_coordinate x z j hn) hc)
  · exact family_iso u m x z p hp

theorem trapped (u m b : ℕ) (iso : Bool) (h : ∀ j, b < n.r j + 3)
    (x : Bits n) {H} (hs : reaches (3+u) b iso (family u m x) H) : H = family u m x := by
  induction hs with
  | refl => rfl
  | tail _ ht ih => rw [ih] at ht; exact isolated u m b iso h x ht

def repeated (q r : ℕ) : Cycles := ⟨q,fun _ => r - 3⟩

theorem family_size (u m q r : ℕ) (hr : 3 ≤ r) :
    Fintype.card (Nodes (repeated q r) u m) = 3 * (q*r) + u + m := by
  rw [Fintype.card_sum,Fintype.card_sum,HyperCycles.vertex_card]
  change 3 * (∑ _ : Fin q, (r-3+3)) + Fintype.card (Fin u) + Fintype.card (Fin m) = _
  simp [Nat.sub_add_cancel hr]

set_option maxHeartbeats 800000 in
theorem universal_lower (k N b : ℕ) (h : universal k N b true) (hk : 3 ≤ k) (hn : k+6 ≤ N) :
    (N-k+3)/3 ≤ b := by
  let u := k-3
  let r := (N-k+3)/3
  let m := N-(3*r+u)
  have hr : 3 ≤ r := by unfold r; omega
  have ek : k = 3+u := by unfold u; omega
  have hc : Fintype.card (Nodes (repeated 1 r) u m) = N := by
    rw [family_size _ _ _ _ hr,one_mul]
    unfold m r u
    omega
  let x : Bits (repeated 1 r) := fun _ => false
  let z : Bits (repeated 1 r) := fun _ => true
  by_contra! hlt
  rw [ek] at h
  have ht := h _ hc (family u m x) (family u m z) (extra_uniform (lifted_uniform u x))
    ((family_exact _ _ _ _).mpr ⟨z,rfl⟩)
  have hh := trapped u m b true (n := repeated 1 r) (fun _ => by
    change b < r-3+3; unfold r at *; omega) x ht
  have hf := congrFun (family_inj _ _ _ hh) (⟨0,by decide⟩ : Fin 1)
  exact Bool.noConfusion (show true = false from hf)

theorem budget_lower (k N : ℕ) (hk : 3 ≤ k) (hn : k+6 ≤ N) :
    (N-k+3)/3 ≤ budget k N true :=
  universal_lower k N _ (Nat.find_spec (budget_exists k N true)) hk hn

lemma bit_count (q : ℕ) : Fintype.card (Fin q → Bool) = 2^q := by simp

theorem many_isolates (k N b : ℕ) (hk : 3 ≤ k) (hn : k-3 + 3*max 3 (b+1) ≤ N) :
    ∃ (n : Cycles) (u m : ℕ), 3+u = k ∧ Fintype.card (Nodes n u m) = N ∧
      Fintype.card (Bits n) = 2^((N-k+3)/(3*max 3 (b+1))) ∧
      Function.Injective (@family n u m) ∧
      (∀ x : Bits n, Uniform k (family u m x)) ∧
      (∀ x z : Bits n, feasible k (family u m x) (family u m z)) ∧
      (∀ x z : Bits n, ∀ p, rename p (family u m x) = family u m z → x = z) ∧
      ∀ iso (x : Bits n) H, move k b iso (family u m x) H → H = family u m x := by
  let r := max 3 (b+1)
  let q := (N-k+3)/(3*r)
  let u := k-3
  let m := N-(3*(q*r)+u)
  have ek : 3+u = k := by unfold u; omega
  have hr : 3 ≤ r := le_max_left _ _
  have hs : 3*(q*r) ≤ N-k+3 := by
    rw [show 3*(q*r) = q*(3*r) by ring]
    exact Nat.div_mul_le_self _ _
  refine ⟨repeated q r,u,m,ek,?_,?_,family_inj _ _ _,?_,?_,family_iso _ _,?_⟩
  · rw [family_size _ _ _ _ hr]
    unfold m u
    change u + 3*r ≤ N at hn
    unfold u at hn
    omega
  · exact bit_count q
  · intro x; rw [← ek]; exact extra_uniform (lifted_uniform _ _)
  · intro x z; rw [← ek]; exact (family_exact _ _ _ _).mpr ⟨z,rfl⟩
  · intro iso x H hh
    rw [← ek] at hh
    exact isolated _ _ _ _ (fun _ => by change b < r-3+3; unfold r; omega) x hh

end HyperPadding
