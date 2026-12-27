/- SPDX-License-Identifier: MIT -/
import WeightEpigraph

namespace ParityWeights
variable {V : Type}

def badCount (flags : List Bool) : Nat := flags.countP id
def goodCount (flags : List Bool) : Nat := flags.countP (!·)

def badSlots : List Bool→List V→List V
  | b::bs,x::xs => if b then x::badSlots bs xs else badSlots bs xs
  | _,_=>[]

def weightedSlots (w : V→Int) (flags : List Bool) (xs : List V) : Int :=
  ((badSlots flags xs).map w).sum

/-- Deterministic allocation of the prescribed cheap vertices to bad slots,
and all remaining vertices to good slots. Inputs may be arbitrary on
invalid lengths; correctness below requires exact counts. -/
def fillSlots : List Bool→List V→List V→List V
  | [],_,_=>[]
  | true::bs,x::bad,good=>x::fillSlots bs bad good
  | false::bs,bad,x::good=>x::fillSlots bs bad good
  | _,_,_=>[]

theorem count_total (flags : List Bool) : badCount flags+goodCount flags=flags.length := by
  induction flags with
  | nil=>rfl
  | cons b bs ih =>
    cases b <;> simp [badCount,goodCount] at ih ⊢ <;> omega

theorem badSlots_sublist (flags : List Bool) (xs : List V) :
    (badSlots flags xs).Sublist xs := by
  induction flags generalizing xs with
  | nil=>simp [badSlots]
  | cons b bs ih=>
    cases xs with
    | nil=>simp [badSlots]
    | cons x xs=>
      cases b
      · exact (ih xs).cons x
      · exact (ih xs).cons_cons x

theorem badSlots_length (flags : List Bool) (xs : List V)
    (h : flags.length=xs.length) : (badSlots flags xs).length=badCount flags := by
  induction flags generalizing xs with
  | nil=>rfl
  | cons b bs ih=>
    cases xs with
    | nil=>simp at h
    | cons x xs=>
      have hl : bs.length=xs.length := by simpa using h
      cases b <;> simp [badSlots,badCount,ih xs hl]

theorem fillSlots_exact (flags : List Bool) (bad good : List V)
    (hb : bad.length=badCount flags) (hg : good.length=goodCount flags) :
    (fillSlots flags bad good).Perm (bad++good) ∧
      badSlots flags (fillSlots flags bad good)=bad := by
  induction flags generalizing bad good with
  | nil=>
    have hb' : bad=[] := List.length_eq_zero_iff.mp hb
    have hg' : good=[] := List.length_eq_zero_iff.mp hg
    subst bad;subst good
    exact ⟨.nil,rfl⟩
  | cons b bs ih=>
    cases b
    · cases good with
      | nil=>simp [goodCount] at hg
      | cons x good=>
        have hb' : bad.length=badCount bs := by simpa [badCount] using hb
        have hg' : good.length=goodCount bs := by simpa [goodCount] using hg
        obtain ⟨hp,hb''⟩ := ih bad good hb' hg'
        exact ⟨(hp.cons x).trans List.perm_middle.symm,hb''⟩
    · cases bad with
      | nil=>simp [badCount] at hb
      | cons x bad=>
        have hb' : bad.length=badCount bs := by simpa [badCount] using hb
        have hg' : good.length=goodCount bs := by simpa [goodCount] using hg
        obtain ⟨hp,hb''⟩ := ih bad good hb' hg'
        exact ⟨hp.cons x,congrArg (x::·) hb''⟩

theorem perm_int_sum {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil=>rfl
  | cons _ _ ih=>simp [ih]
  | swap _ _ _=>simp [Int.add_left_comm]
  | trans _ _ h1 h2=>exact h1.trans h2

/-- Every allocation of actual distinct vertices to slots has weighted
charge at least the sorted-prefix bound. Ordering of the allocation is
irrelevant because the selected physical vertices form a set. -/
theorem weightedSlots_lower [BEq V] [LawfulBEq V]
    (w : V→Int) (verts order : List V) (flags : List Bool)
    (hn : verts.Nodup) (hs : (verts.map w).Pairwise (·≤·))
    (hp : verts.Perm order) (hlen : flags.length=verts.length) :
    prefixCost (verts.map w) (badCount flags)≤weightedSlots w flags order := by
  let selected := badSlots flags order
  let canonical := verts.filter (selected.contains ·)
  have hsel : selected.Sublist order := badSlots_sublist flags order
  have hnSel := hsel.nodup (hp.nodup hn)
  have hnCan : canonical.Nodup := List.filter_sublist.nodup hn
  have hperm : canonical.Perm selected := by
    apply (List.perm_ext_iff_of_nodup hnCan hnSel).mpr
    intro u
    change u∈verts.filter (selected.contains ·) ↔ u∈selected
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun h=>⟨hp.mem_iff.mpr (hsel.subset h),h⟩⟩
  have hC : canonical.Sublist verts := List.filter_sublist
  have hW : (canonical.map w).Sublist (verts.map w) := hC.map w
  have hl : (canonical.map w).length=badCount flags := by
    simp only [List.length_map]
    rw [hperm.length_eq]
    exact badSlots_length flags order (hlen.trans hp.length_eq)
  have hbound := sorted_prefix_le_sublist (verts.map w) (canonical.map w) hs hW
  rw [hl,perm_int_sum (hperm.map w)] at hbound
  exact hbound

/-- Actual cheap-to-bad assignment attains the prefix-sum value and is
a permutation of all physical vertices. -/
theorem weightedSlots_attain (w : V→Int) (verts : List V) (flags : List Bool)
    (hL : flags.length=verts.length) :
    let q:=badCount flags
    let order:=fillSlots flags (verts.take q) (verts.drop q)
    order.Perm verts ∧ weightedSlots w flags order=prefixCost (verts.map w) q := by
  let q:=badCount flags
  have hcount := count_total flags
  have hq : q≤verts.length := by dsimp [q];omega
  have hb : (verts.take q).length=badCount flags := by simp [q,List.length_take,Nat.min_eq_left hq]
  have hg : (verts.drop q).length=goodCount flags := by simp [List.length_drop];dsimp [q];omega
  obtain ⟨hp,he⟩ := fillSlots_exact flags (verts.take q) (verts.drop q) hb hg
  refine ⟨hp.trans (List.Perm.of_eq (List.take_append_drop _ _)),?_⟩
  unfold weightedSlots prefixCost
  rw [he,List.map_take]

theorem weightedSlots_minimum [BEq V] [LawfulBEq V]
    (w : V→Int) (verts : List V) (flags : List Bool)
    (hn : verts.Nodup) (hs : (verts.map w).Pairwise (·≤·))
    (hL : flags.length=verts.length) :
    ∃ order,verts.Perm order ∧
      weightedSlots w flags order=prefixCost (verts.map w) (badCount flags) ∧
      ∀ order',verts.Perm order' → weightedSlots w flags order≤weightedSlots w flags order' := by
  obtain ⟨hp,he⟩ := weightedSlots_attain w verts flags hL
  refine ⟨_,hp.symm,he,?_⟩
  intro order' hp'
  rw [he]
  exact weightedSlots_lower w verts order' flags hn hs hp' hL

#print axioms count_total
#print axioms badSlots_sublist
#print axioms badSlots_length
#print axioms fillSlots_exact
#print axioms weightedSlots_lower
#print axioms weightedSlots_attain
#print axioms weightedSlots_minimum
end ParityWeights
