import TriangleChain
import Mathlib.GroupTheory.Perm.Fin

namespace REGS.ExtensionRatio
def padOne {n : ℕ} (A : ArcRel (Fin n)) (x y : Fin (n+1)) : Prop :=
  ∃ a b : Fin n, x = a.succ ∧ y = b.succ ∧ A a b

@[simp] theorem padOne_succ {n : ℕ} (A : ArcRel (Fin n)) (x y : Fin n) :
    padOne A x.succ y.succ ↔ A x y := by simp [padOne]

noncomputable def insertOrder {n : ℕ} (s : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.cases s (fun i => s.succAbove (p i))) (by
    constructor
    · intro x y h
      induction x using Fin.cases <;> induction y using Fin.cases
      · rfl
      · exact (Fin.succAbove_ne _ _ h.symm).elim
      · exact (Fin.succAbove_ne _ _ h).elim
      · exact congrArg Fin.succ (p.injective (Fin.succAbove_right_injective h))
    · intro x
      by_cases h : x = s
      · exact ⟨0,h.symm⟩
      · obtain ⟨i,hi⟩ := (finSuccAboveEquiv s).surjective ⟨x,h⟩
        refine ⟨(p.symm i).succ,?_⟩
        change s.succAbove (p (p.symm i)) = x
        rw [p.apply_symm_apply]
        exact congrArg Subtype.val hi)

@[simp] theorem insertOrder_zero {n : ℕ} (s : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    insertOrder s p 0 = s := rfl

@[simp] theorem insertOrder_succ {n : ℕ} (s : Fin (n+1)) (p : Equiv.Perm (Fin n))
    (x : Fin n) : insertOrder s p x.succ = s.succAbove (p x) := rfl

def deleteOrder {n : ℕ} (q : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin n) :=
  ((finSuccAboveEquiv (0 : Fin (n+1))).trans
    (q.subtypeEquiv fun i => by simp [q.injective.eq_iff])).trans (finSuccAboveEquiv (q 0)).symm

@[simp] theorem above_deleteOrder {n : ℕ} (q : Equiv.Perm (Fin (n+1))) (x : Fin n) :
    (q 0).succAbove (deleteOrder q x) = q x.succ := by
  have h := (finSuccAboveEquiv (q 0)).apply_symm_apply
    ((q.subtypeEquiv fun i => by simp [q.injective.eq_iff]) (finSuccAboveEquiv 0 x))
  exact congrArg Subtype.val h

theorem top_padOne_iff {n : ℕ} (A : ArcRel (Fin n)) (s : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    TopOrder (padOne A) (insertOrder s p) ↔ TopOrder A p := by
  constructor
  · intro hp x y h
    exact Fin.succAbove_lt_succAbove_iff.mp (hp ((padOne_succ A x y).mpr h))
  · rintro hp _ _ ⟨a,b,rfl,rfl,h⟩
    exact Fin.succAbove_lt_succAbove_iff.mpr (hp h)

noncomputable def paddedOrderEquiv {n : ℕ} (A : ArcRel (Fin n)) :
    (Fin (n+1) × {p : Equiv.Perm (Fin n) // TopOrder A p}) ≃
    {q : Equiv.Perm (Fin (n+1)) // TopOrder (padOne A) q} :=
  Equiv.ofBijective (fun z => ⟨insertOrder z.1 z.2.1,(top_padOne_iff A z.1 z.2.1).mpr z.2.2⟩)
    (by
      constructor
      · rintro ⟨s,p⟩ ⟨t,q⟩ h
        have he := congrArg Subtype.val h
        have hs := DFunLike.congr_fun he 0
        simp only [insertOrder_zero] at hs
        subst t
        have hp (i : Fin n) := DFunLike.congr_fun he i.succ
        simp only [insertOrder_succ] at hp
        exact Prod.ext rfl (Subtype.ext (Equiv.ext fun i => Fin.succAbove_right_injective (hp i)))
      · intro q
        have hq : insertOrder (q.1 0) (deleteOrder q.1) = q.1 := by
          ext i
          induction i using Fin.cases <;> simp
        refine ⟨⟨q.1 0,⟨deleteOrder q.1,(top_padOne_iff A _ _).mp (hq ▸ q.2)⟩⟩,Subtype.ext hq⟩)

theorem padOne_extCount {n : ℕ} (A : ArcRel (Fin n)) :
    extCount (n+1) (padOne A) = (n+1) * extCount n A := by
  classical
  unfold extCount
  rw [← Fintype.card_congr (paddedOrderEquiv A),Fintype.card_prod,Fintype.card_fin]

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.padOne_extCount

namespace REGS.ExtensionRatio
def restrictOne {n : ℕ} (C : ArcRel (Fin (n+1))) (x y : Fin n) : Prop :=
  C x.succ y.succ

theorem restrictOne_acyclic {n : ℕ} {C : ArcRel (Fin (n+1))} (h : Acyclic C) :
    Acyclic (restrictOne C) := by
  intro x hx
  exact h x.succ (Relation.TransGen.lift Fin.succ (fun _ _ h => h) x x hx)

theorem padOne_acyclic {n : ℕ} {A : ArcRel (Fin n)} (h : Acyclic A) :
    Acyclic (padOne A) := by
  obtain ⟨p,hp⟩ := finite_acyclic_has_topOrder h
  have hq := (top_padOne_iff A 0 p).mpr hp
  exact acyclic_of_rank (r := fun x => (insertOrder 0 p x).val) (fun _ _ h => hq h)

theorem padOne_mono {n : ℕ} {A D : ArcRel (Fin n)}
    (h : ∀ ⦃x y⦄, A x y → D x y) : ∀ ⦃x y⦄, padOne A x y → padOne D x y := by
  rintro _ _ ⟨x,y,rfl,rfl,hxy⟩
  exact ⟨x,y,rfl,rfl,h hxy⟩

theorem padOne_oriented {n : ℕ} {D : ArcRel (Fin n)} (h : Oriented D) :
    Oriented (padOne D) := by
  rintro _ _ ⟨x,y,rfl,rfl,hxy⟩ hyx
  exact h hxy ((padOne_succ D y x).mp hyx)

def padEdges {n : ℕ} : (Fin n × Fin n) ↪ (Fin (n+1) × Fin (n+1)) :=
  (Fin.succEmb n).prodMap (Fin.succEmb n)

theorem padOne_edgeSet {n : ℕ} (A : ArcRel (Fin n)) :
    edgeSet (padOne A) = (edgeSet A).map padEdges := by
  classical
  ext e
  rcases e with ⟨x,y⟩
  simp only [mem_edgeSet,Finset.mem_map]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact ⟨(a,b),h,rfl⟩
  · rintro ⟨⟨a,b⟩,h,he⟩
    change (a.succ,b.succ) = (x,y) at he
    rw [← Prod.mk.inj he |>.1,← Prod.mk.inj he |>.2]
    exact ⟨a,b,rfl,rfl,h⟩

theorem padOne_maximum {n : ℕ} {D A : ArcRel (Fin n)} (h : MaximumAcyclic D A) :
    MaximumAcyclic (padOne D) (padOne A) := by
  refine ⟨padOne_acyclic h.1,padOne_mono h.2.1,?_⟩
  intro C hC hCD
  have hR : ∀ ⦃x y⦄, restrictOne C x y → D x y :=
    fun x y hxy => (padOne_succ D x y).mp (hCD hxy)
  have heq : C = padOne (restrictOne C) := by
    funext x y
    apply propext
    constructor
    · intro hxy
      obtain ⟨a,b,rfl,rfl,_⟩ := hCD hxy
      exact ⟨a,b,rfl,rfl,hxy⟩
    · rintro ⟨a,b,rfl,rfl,hxy⟩
      exact hxy
  rw [heq,padOne_edgeSet,padOne_edgeSet,Finset.card_map,Finset.card_map]
  exact h.2.2 (restrictOne C) (restrictOne_acyclic hC) hR

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.padOne_maximum

namespace REGS.ExtensionRatio

def padMany {n : ℕ} : (r : ℕ) → ArcRel (Fin n) → ArcRel (Fin (n+r))
  | 0, A => A
  | r+1, A => padOne (padMany r A)

theorem padMany_count_exact {n : ℕ} (r : ℕ) (A : ArcRel (Fin n)) :
    n.factorial * extCount (n+r) (padMany r A) =
    (n+r).factorial * extCount n A := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change n.factorial * extCount ((n+r)+1) (padOne (padMany r A)) =
      ((n+r)+1).factorial * extCount n A
    rw [padOne_extCount,Nat.factorial_succ]
    calc
      _ = ((n+r)+1) * (n.factorial * extCount (n+r) (padMany r A)) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

theorem padMany_count_div {n : ℕ} (r : ℕ) (A : ArcRel (Fin n)) :
    extCount (n+r) (padMany r A) = ((n+r).factorial / n.factorial) * extCount n A := by
  have hd : n.factorial ∣ (n+r).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right n r)
  have h := padMany_count_exact r A
  have hx := Nat.div_mul_cancel hd
  have hcalc : n.factorial * (((n+r).factorial / n.factorial) * extCount n A) =
      (n+r).factorial * extCount n A := by
    calc
      _ = (((n+r).factorial / n.factorial) * n.factorial) * extCount n A := by ac_rfl
      _ = _ := by rw [hx]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (h.trans hcalc.symm)

theorem padMany_maximum {n : ℕ} (r : ℕ) {D A : ArcRel (Fin n)} (h : MaximumAcyclic D A) :
    MaximumAcyclic (padMany r D) (padMany r A) := by
  induction r with
  | zero => exact h
  | succ r ih => exact padOne_maximum ih

theorem padMany_oriented {n : ℕ} (r : ℕ) {D : ArcRel (Fin n)} (h : Oriented D) :
    Oriented (padMany r D) := by
  induction r with
  | zero => exact h
  | succ r ih => exact padOne_oriented ih

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.padMany_count_exact
#print axioms REGS.ExtensionRatio.padMany_count_div
#print axioms REGS.ExtensionRatio.padMany_maximum

namespace REGS.TriangleChain
open REGS.ExtensionRatio

theorem factorial_padding_loss (m r : ℕ) (hr : r < 3) :
    ((m+r).factorial : ℝ) / ((m+r+1 : ℕ) : ℝ)^2 ≤ (m.factorial : ℝ) := by
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hs : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hs with rfl|rfl|rfl
  · apply (div_le_iff₀ (by positivity)).mpr
    have hh : (1:ℝ) ≤ ((m+0+1 : ℕ) : ℝ)^2 := by push_cast; nlinarith
    simpa only [Nat.add_zero,mul_one] using mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (m.factorial : ℝ) from by positivity)
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [Nat.factorial_succ]
    push_cast
    have hh : (m:ℝ)+1 ≤ ((m:ℝ)+1+1)^2 := by nlinarith
    simpa only [mul_comm (show ℝ from (m:ℝ)+1)] using
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (m.factorial : ℝ) from by positivity)
  · apply (div_le_iff₀ (by positivity)).mpr
    change (((m+1)+1).factorial : ℝ) ≤ (m.factorial : ℝ) * ((m+2+1 : ℕ):ℝ)^2
    rw [Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    have hh : ((m:ℝ)+1+1)*((m:ℝ)+1) ≤ ((m:ℝ)+2+1)^2 := by nlinarith
    calc
      _ = (m.factorial : ℝ) * (((m:ℝ)+1+1)*((m:ℝ)+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem chained_triangles_all_orders (n : ℕ) :
    ∃ D A B : ArcRel (Fin n), Oriented D ∧ MaximumAcyclic D A ∧ MaximumAcyclic D B ∧
      0 < extCount n B ∧
      (((n.factorial : ℝ) / ((n+1 : ℕ):ℝ)^2) * ((37/60:ℝ)*(19/150)^(n/3))) *
        (extCount n B : ℝ) ≤ (extCount n A : ℝ) := by
  let b := n/3
  let r := n%3
  have hn : n = 3*b+r := by have := Nat.mod_add_div n 3; unfold b r; omega
  have hnr : (3*b+r)/3 = b := by rw [← hn]
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  obtain ⟨D,A,B,hD,hA,hB,hOne,hBound⟩ := chained_triangles_max_exponential b
  let q := (3*b+r).factorial / (3*b).factorial
  have hq : 0 < q := Nat.div_pos (Nat.factorial_le (Nat.le_add_right _ _)) (Nat.factorial_pos _)
  rw [hn]
  refine ⟨padMany r D,padMany r A,padMany r B,padMany_oriented r hD,padMany_maximum r hA,
    padMany_maximum r hB,?_,?_⟩
  · rw [padMany_count_div r B,hOne,mul_one]
    exact hq
  · rw [padMany_count_div r B,padMany_count_div r A,hOne,mul_one,hnr,Nat.cast_mul]
    change (((((3*b+r).factorial : ℝ) / ((3*b+r+1 : ℕ):ℝ)^2) *
      ((37/60:ℝ)*(19/150)^b))) * (q:ℝ) ≤ (q:ℝ) * (extCount (3*b) A : ℝ)
    have hf := mul_le_mul_of_nonneg_right (factorial_padding_loss (3*b) r hr)
      (show 0 ≤ (37/60:ℝ)*(19/150)^b by positivity)
    rw [mul_comm _ (q:ℝ)]
    exact mul_le_mul_of_nonneg_left (hf.trans hBound) (by positivity)

end REGS.TriangleChain
#print axioms REGS.TriangleChain.chained_triangles_all_orders
