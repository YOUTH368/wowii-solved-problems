import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace RegsLadderBinary

abbrev Edge (n : ℕ) := Fin (n + 1) ⊕ (Bool × Fin n)

def Legal {n : ℕ} (red : Finset (Edge n)) : Prop :=
  ∀ f : Fin n, ¬ (Sum.inl f.castSucc ∈ red ∧ Sum.inl f.succ ∈ red ∧
    Sum.inr (false, f) ∈ red ∧ Sum.inr (true, f) ∈ red)

def Step {n : ℕ} (s t : Finset (Edge n)) : Prop :=
  ∃ e, e ∉ s ∧ t = insert e s ∧ Legal t

inductive Reachable {n : ℕ} : Finset (Edge n) → Prop
  | empty : Reachable ∅
  | play {s t} : Reachable s → Step s t → Reachable t

def RungAdj {n : ℕ} (u v : Fin (n + 1)) : Prop :=
  ∃ f : Fin n, (u = f.castSucc ∧ v = f.succ) ∨ (v = f.castSucc ∧ u = f.succ)

def RailRed {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Edge n) :=
  S.disjSum Finset.univ

def Independent {n : ℕ} (S : Finset (Fin (n + 1))) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ RungAdj u v

def Available {n : ℕ} (S : Finset (Fin (n + 1))) (x : Fin (n + 1)) : Prop :=
  x ∉ S ∧ ∀ y ∈ S, ¬ RungAdj x y

theorem rungAdj_swap {n : ℕ} {u v : Fin (n + 1)} (h : RungAdj u v) :
    RungAdj v u := by
  obtain ⟨f,h⟩ := h
  exact ⟨f,h.symm⟩

theorem rungAdj_iff_consecutive {n : ℕ} (u v : Fin (n + 1)) :
    RungAdj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  constructor
  · rintro ⟨f, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;> simp
  · rintro (h | h)
    · let f : Fin n := ⟨u.val, by omega⟩
      exact ⟨f, Or.inl ⟨Fin.ext rfl, Fin.ext h.symm⟩⟩
    · let f : Fin n := ⟨v.val, by omega⟩
      exact ⟨f, Or.inr ⟨Fin.ext rfl, Fin.ext h.symm⟩⟩

theorem rungAdj_irrefl {n : ℕ} (x : Fin (n + 1)) : ¬ RungAdj x x := by
  rw [rungAdj_iff_consecutive]
  omega

theorem legal_mono {n : ℕ} {s t : Finset (Edge n)} (hs : s ⊆ t)
    (ht : Legal t) : Legal s := by
  intro f h
  exact ht f ⟨hs h.1, hs h.2.1, hs h.2.2.1, hs h.2.2.2⟩

theorem legal_reachable {n : ℕ} (T : Finset (Edge n)) (h : Legal T) :
    Reachable T := by
  induction T using Finset.induction_on with
  | empty => exact Reachable.empty
  | @insert a s hs ih =>
    refine Reachable.play (ih (legal_mono (Finset.subset_insert _ _) h)) ?_
    exact ⟨a,hs,rfl,h⟩

theorem legal_railRed_iff {n : ℕ} (S : Finset (Fin (n + 1))) :
    Legal (RailRed S) ↔ Independent S := by
  simp only [Legal, RailRed, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
    Finset.mem_univ, and_true]
  constructor
  · intro h u hu v hv
    rintro ⟨f,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact h f ⟨hu,hv⟩
    · exact h f ⟨hv,hu⟩
  · intro h f hf
    exact h _ hf.1 _ hf.2 ⟨f,Or.inl ⟨rfl,rfl⟩⟩

theorem all_rails_checkpoint_reachable (n : ℕ) :
    Reachable (RailRed (∅ : Finset (Fin (n + 1)))) := by
  apply legal_reachable
  rw [legal_railRed_iff]
  intro u hu
  simp at hu

theorem independent_insert_iff {n : ℕ} (S : Finset (Fin (n + 1)))
    (hS : Independent S) {x : Fin (n + 1)} (hx : x ∉ S) :
    Independent (insert x S) ↔ Available S x := by
  constructor
  · intro h
    exact ⟨hx, fun y hy => h x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)⟩
  · rintro ⟨_, h⟩ u hu v hv
    rcases Finset.mem_insert.mp hu with rfl | hum
    · rcases Finset.mem_insert.mp hv with rfl | hvm
      · exact rungAdj_irrefl _
      · exact h _ hvm
    · rcases Finset.mem_insert.mp hv with rfl | hvm
      · exact fun hn => h _ hum (rungAdj_swap hn)
      · exact hS _ hum _ hvm

theorem insert_rung_railRed {n : ℕ} (S : Finset (Fin (n + 1))) (x : Fin (n + 1)) :
    insert (Sum.inl x) (RailRed S) = RailRed (insert x S) := by
  ext z
  cases z <;> simp [RailRed]

theorem step_from_railRed_iff {n : ℕ} (S : Finset (Fin (n + 1)))
    (hS : Independent S) (T : Finset (Edge n)) :
    Step (RailRed S) T ↔ ∃ x, Available S x ∧ T = RailRed (insert x S) := by
  constructor
  · rintro ⟨e, he, rfl, h⟩
    cases e with
    | inr r => exact (he (by simp [RailRed])).elim
    | inl x =>
      have hx : x ∉ S := by simpa [RailRed] using he
      rw [insert_rung_railRed, legal_railRed_iff, independent_insert_iff S hS hx] at h
      exact ⟨x,h,insert_rung_railRed S x⟩
  · rintro ⟨x, h, rfl⟩
    refine ⟨Sum.inl x, by simpa [RailRed] using h.1, (insert_rung_railRed S x).symm, ?_⟩
    exact (legal_railRed_iff _).mpr ((independent_insert_iff S hS h.1).mpr h)

theorem available_after_rung_iff {n : ℕ} (S : Finset (Fin (n + 1)))
    (x y : Fin (n + 1)) :
    Available (insert x S) y ↔ Available S y ∧ y ≠ x ∧ ¬ RungAdj y x := by
  simp only [Available, Finset.mem_insert]
  grind

#print axioms rungAdj_iff_consecutive
#print axioms all_rails_checkpoint_reachable
#print axioms step_from_railRed_iff
#print axioms available_after_rung_iff

abbrev Vertex (n : ℕ) := Bool × Fin (n + 1)

def GridAdj {n : ℕ} (a b : Vertex n) : Prop :=
  (a.1 ≠ b.1 ∧ a.2.val = b.2.val) ∨
    (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val))

def FourAdjacent {n : ℕ} (a b c d : Vertex n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    GridAdj a b ∧ GridAdj b c ∧ GridAdj c d ∧ GridAdj d a

theorem gridAdj_swap {n : ℕ} {a b : Vertex n} (h : GridAdj a b) : GridAdj b a := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨Ne.symm h₁,h₂.symm⟩
  · exact Or.inr ⟨h₁.symm,h₂.symm⟩

theorem four_rotate {n : ℕ} {a b c d : Vertex n} (h : FourAdjacent a b c d) :
    FourAdjacent b c d a := by
  rcases h with ⟨hab,hac,had,hbc,hbd,hcd,ab,bc,cd,da⟩
  exact ⟨hbc,hbd,Ne.symm hab,hcd,Ne.symm hac,Ne.symm had,bc,cd,da,ab⟩

theorem four_reverse {n : ℕ} {a b c d : Vertex n} (h : FourAdjacent a b c d) :
    FourAdjacent b a d c := by
  rcases h with ⟨hab,hac,had,hbc,hbd,hcd,ab,bc,cd,da⟩
  exact ⟨Ne.symm hab,hbd,hbc,had,hac,Ne.symm hcd,
    gridAdj_swap ab,gridAdj_swap da,gridAdj_swap cd,gridAdj_swap bc⟩

theorem square_from_rightward_edge {n : ℕ} {a b c d : Vertex n}
    (h : FourAdjacent a b c d) (hr : a.1 = b.1) (ha : a.2.val + 1 = b.2.val) :
    ∃ i : Fin n, a = (a.1,i.castSucc) ∧ b = (a.1,i.succ) ∧
      c = (!a.1,i.succ) ∧ d = (!a.1,i.castSucc) := by
  obtain ⟨r,a⟩ := a
  obtain ⟨s,b⟩ := b
  obtain ⟨t,c⟩ := c
  obtain ⟨u,d⟩ := d
  change r = s at hr
  subst s
  change a.val + 1 = b.val at ha
  have hi : a.val < n := by omega
  let i : Fin n := ⟨a.val,hi⟩
  rcases h with ⟨_,hac,_,_,hbd,_,_,hbc,hcd,hda⟩
  have key : t = !r ∧ u = !r ∧ c.val = b.val ∧ d.val = a.val := by
    cases r <;> cases t <;> cases u <;>
      simp [GridAdj,Prod.mk.injEq,Fin.ext_iff] at * <;> omega
  exact ⟨i,rfl,Prod.ext rfl (Fin.ext ha.symm),
    Prod.ext key.1 (Fin.ext (key.2.2.1.trans ha.symm)),
    Prod.ext key.2.1 (Fin.ext key.2.2.2)⟩

def RightwardSquare {n : ℕ} (a b c d : Vertex n) : Prop :=
  ∃ (i : Fin n) (r : Bool), a = (r,i.castSucc) ∧ b = (r,i.succ) ∧
    c = (!r,i.succ) ∧ d = (!r,i.castSucc)

theorem grid_four_cycle_is_square {n : ℕ} {a b c d : Vertex n}
    (h : FourAdjacent a b c d) :
    RightwardSquare a b c d ∨ RightwardSquare b a d c ∨
      RightwardSquare b c d a ∨ RightwardSquare c b a d := by
  have toSquare {a b c d : Vertex n} (h : FourAdjacent a b c d)
      (hr : a.1 = b.1) (ha : a.2.val + 1 = b.2.val) : RightwardSquare a b c d := by
    obtain ⟨i,hi⟩ := square_from_rightward_edge h hr ha
    exact ⟨i,a.1,hi⟩
  by_cases hab : a.1 = b.1
  · have hor : a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val := by
      rcases h.2.2.2.2.2.2.1 with ⟨hv,_⟩ | ⟨_,hv⟩
      · exact (hv hab).elim
      · exact hv
    rcases hor with h₁ | h₂
    · exact Or.inl (toSquare h hab h₁)
    · exact Or.inr (Or.inl (toSquare (four_reverse h) hab.symm h₂))
  · have habCol : a.2.val = b.2.val := by
      rcases h.2.2.2.2.2.2.1 with ⟨_,hv⟩ | ⟨hv,_⟩
      · exact hv
      · exact (hab hv).elim
    have hrows : b.1 = c.1 := by
      by_contra hh
      have hcCol : b.2.val = c.2.val := by
        rcases h.2.2.2.2.2.2.2.1 with ⟨_,hv⟩ | ⟨hv,_⟩
        · exact hv
        · exact (hh hv).elim
      apply h.2.1
      refine Prod.ext ?_ (Fin.ext (habCol.trans hcCol))
      cases ha : a.1 <;> cases hb : b.1 <;> cases hc : c.1 <;> simp_all
    have hor : b.2.val + 1 = c.2.val ∨ c.2.val + 1 = b.2.val := by
      rcases h.2.2.2.2.2.2.2.1 with ⟨hv,_⟩ | ⟨_,hv⟩
      · exact (hv hrows).elim
      · exact hv
    rcases hor with h₁ | h₂
    · exact Or.inr (Or.inr (Or.inl (toSquare (four_rotate h) hrows h₁)))
    · exact Or.inr (Or.inr (Or.inr
        (toSquare (four_reverse (four_rotate h)) hrows.symm h₂)))

#print axioms grid_four_cycle_is_square

def RedGridAdj {n : ℕ} (T : Finset (Edge n)) (a b : Vertex n) : Prop :=
  (∃ (i : Fin n) (r : Bool), Sum.inr (r,i) ∈ T ∧
    ((a = (r,i.castSucc) ∧ b = (r,i.succ)) ∨
      (b = (r,i.castSucc) ∧ a = (r,i.succ)))) ∨
  (∃ i : Fin (n + 1), Sum.inl i ∈ T ∧
    ((a = (false,i) ∧ b = (true,i)) ∨ (b = (false,i) ∧ a = (true,i))))

theorem redGridAdj_swap {n : ℕ} {T : Finset (Edge n)} {a b : Vertex n}
    (h : RedGridAdj T a b) : RedGridAdj T b a := by
  rcases h with ⟨i,r,hi,hh⟩ | ⟨i,hi,hh⟩
  · exact Or.inl ⟨i,r,hi,hh.symm⟩
  · exact Or.inr ⟨i,hi,hh.symm⟩

theorem red_horizontal_iff {n : ℕ} (T : Finset (Edge n))
    (i : Fin n) (r : Bool) :
    RedGridAdj T (r,i.castSucc) (r,i.succ) ↔ Sum.inr (r,i) ∈ T := by
  constructor
  · rintro (⟨j,s,hj, (⟨ha,_⟩ | ⟨ha,hb⟩)⟩ | ⟨j,_, (⟨ha,hb⟩ | ⟨ha,hb⟩)⟩)
    · have hs : r = s := congrArg Prod.fst ha
      have hi : i = j := Fin.ext (congrArg (fun v : Vertex n => v.2.val) ha)
      rwa [hs,hi]
    · have ha' : i.val + 1 = j.val := congrArg (fun v : Vertex n => v.2.val) ha
      have hb' : i.val = j.val + 1 := congrArg (fun v : Vertex n => v.2.val) hb
      omega
    · have ha' : r = false := congrArg Prod.fst ha
      have hb' : r = true := congrArg Prod.fst hb
      simp_all
    · have ha' : r = false := congrArg Prod.fst ha
      have hb' : r = true := congrArg Prod.fst hb
      simp_all
  · intro hi
    exact Or.inl ⟨i,r,hi,Or.inl ⟨rfl,rfl⟩⟩

theorem red_vertical_iff {n : ℕ} (T : Finset (Edge n))
    (i : Fin (n + 1)) (r : Bool) :
    RedGridAdj T (r,i) (!r,i) ↔ Sum.inl i ∈ T := by
  constructor
  · rintro (⟨j,s,_, (⟨ha,hb⟩ | ⟨ha,hb⟩)⟩ | ⟨j,hj, (⟨ha,_⟩ | ⟨_,ha⟩)⟩)
    · have ha' : i.val = j.val := congrArg (fun v : Vertex n => v.2.val) ha
      have hb' : i.val = j.val + 1 := congrArg (fun v : Vertex n => v.2.val) hb
      omega
    · have ha' : i.val = j.val := congrArg (fun v : Vertex n => v.2.val) ha
      have hb' : i.val = j.val + 1 := congrArg (fun v : Vertex n => v.2.val) hb
      omega
    · have hi : i = j := congrArg Prod.snd ha
      rwa [hi]
    · have hi : i = j := congrArg Prod.snd ha
      rwa [hi]
  · intro hi
    cases r
    · exact Or.inr ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨i,hi,Or.inr ⟨rfl,rfl⟩⟩

def GridC4Free {n : ℕ} (T : Finset (Edge n)) : Prop :=
  ∀ a b c d : Vertex n, FourAdjacent a b c d →
    ¬ (RedGridAdj T a b ∧ RedGridAdj T b c ∧ RedGridAdj T c d ∧ RedGridAdj T d a)

theorem canonical_square_adjacent {n : ℕ} (i : Fin n) (r : Bool) :
    FourAdjacent (r,i.castSucc) (r,i.succ) (!r,i.succ) (!r,i.castSucc) := by
  cases r <;> simp [FourAdjacent, GridAdj, Prod.mk.injEq, Fin.ext_iff]

theorem legal_iff_grid_c4_free {n : ℕ} (T : Finset (Edge n)) :
    Legal T ↔ GridC4Free T := by
  constructor
  · intro h a b c d hab ⟨ab,bc,cd,da⟩
    have hs {a b c d : Vertex n} (hw : RightwardSquare a b c d)
        (ab : RedGridAdj T a b) (bc : RedGridAdj T b c)
        (cd : RedGridAdj T c d) (da : RedGridAdj T d a) : False := by
      obtain ⟨i,r,rfl,rfl,rfl,rfl⟩ := hw
      have hr := (red_horizontal_iff T i r).mp ab
      have hnr := (red_horizontal_iff T i (!r)).mp (redGridAdj_swap cd)
      have hL := (red_vertical_iff T i.castSucc (!r)).mp (by simp only [Bool.not_not]; exact da)
      have hR := (red_vertical_iff T i.succ r).mp bc
      cases r
      · exact h i ⟨hL,hR,hr,hnr⟩
      · exact h i ⟨hL,hR,hnr,hr⟩
    rcases grid_four_cycle_is_square hab with h₁ | h₂ | h₃ | h₄
    · exact hs h₁ ab bc cd da
    · exact hs h₂ (redGridAdj_swap ab) (redGridAdj_swap da)
        (redGridAdj_swap cd) (redGridAdj_swap bc)
    · exact hs h₃ bc cd da ab
    · exact hs h₄ (redGridAdj_swap bc) (redGridAdj_swap ab)
        (redGridAdj_swap da) (redGridAdj_swap cd)
  · intro h i ⟨hL,hR,hF,hT⟩
    exact h _ _ _ _ (canonical_square_adjacent i false)
      ⟨(red_horizontal_iff T i false).mpr hF, (red_vertical_iff T i.succ false).mpr hR,
        redGridAdj_swap ((red_horizontal_iff T i true).mpr hT),
        (red_vertical_iff T i.castSucc true).mpr hL⟩

#print axioms legal_iff_grid_c4_free

def GridStep {n : ℕ} (s t : Finset (Edge n)) : Prop :=
  ∃ e, e ∉ s ∧ t = insert e s ∧ GridC4Free t

inductive GridReachable {n : ℕ} : Finset (Edge n) → Prop
  | empty : GridReachable ∅
  | play {s t} : GridReachable s → GridStep s t → GridReachable t

theorem gridStep_iff_step {n : ℕ} (s t : Finset (Edge n)) :
    GridStep s t ↔ Step s t := by
  simp only [GridStep, Step, legal_iff_grid_c4_free]

theorem gridReachable_of_reachable {n : ℕ} {s : Finset (Edge n)} (h : Reachable s) :
    GridReachable s := by
  induction h with
  | empty => exact GridReachable.empty
  | play _ hs ih => exact GridReachable.play ih ((gridStep_iff_step _ _).mpr hs)

theorem actual_grid_all_rails_checkpoint_reachable (n : ℕ) :
    GridReachable (RailRed (∅ : Finset (Fin (n + 1)))) :=
  gridReachable_of_reachable (all_rails_checkpoint_reachable n)

theorem actual_grid_step_from_railRed_iff {n : ℕ} (S : Finset (Fin (n + 1)))
    (hS : Independent S) (T : Finset (Edge n)) :
    GridStep (RailRed S) T ↔ ∃ x, Available S x ∧ T = RailRed (insert x S) :=
  (gridStep_iff_step _ _).trans (step_from_railRed_iff S hS T)

#print axioms actual_grid_all_rails_checkpoint_reachable
#print axioms actual_grid_step_from_railRed_iff

end RegsLadderBinary
