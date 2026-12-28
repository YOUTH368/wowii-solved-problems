/- SPDX-License-Identifier: MIT -/
import PacketOrbit
namespace PacketOrbit
open Finset PacketPath PacketSnake PacketCuts PacketPlaced EPGOrbit CompositePairCycles

def SnakeClass (k d t:ℕ) (e:Sym2 (V k)):Prop :=
  (∃ x:V k, x∈castStarts k (moved t (unitStarts d)) ∧ e=orbitEdge 1 x) ∨
  (∃ x:V k, x∉castStarts k (moved t (vertStarts d)) ∧ e=orbitEdge (d:V k) x)

theorem rowStep_eq (k d q c r:ℕ) (hn:4*k+1=d*q) :
    ((c+d*stepRow q r:ℕ):V k)=((c+d*r:ℕ):V k)+(d:V k) := by
  unfold stepRow
  split
  · rename_i he
    have hzero : ((d*q:ℕ):V k)=0 := by rw [←hn];exact ZMod.natCast_self _
    simp only [Nat.mul_zero,Nat.add_zero]
    have hh:c+d*r+d=c+d*q:=by rw [←he,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    calc
      _=(c:V k)+((d*q:ℕ):V k) := by rw [hzero,add_zero]
      _=((c+d*q:ℕ):V k) := by rw [Nat.cast_add]
      _=((c+d*r:ℕ):V k)+(d:V k) := by rw [←hh,Nat.cast_add]
  · push_cast
    ring

theorem snake_class_zero (k d q:ℕ) (hd:3 ≤ d) (ho:d%2=1) (hq:3 ≤ q)
    (hn:4*k+1=d*q) (z:V k) :
    SnakeClass k d 0 s(snake k d q z,snake k d q (z+1)) := by
  have hv : ∀x∈vertStarts d,x < 4*k+1:=by
    intro x hx
    have hh:=vert_bound d x hx
    have hmul:=Nat.mul_le_mul_left d (show 2 ≤ q by omega)
    omega
  have hz : z.val < d*q:=hn ▸ z.val_lt
  let i:=z.val
  let j:=nxt d q i
  have hi':i < d*q:=hz
  have hj':j < d*q:=by
    unfold j nxt
    split <;> omega
  have hc:=col_bound d q i (by omega) hi'
  have hc':=col_bound d q j (by omega) hj'
  have hbi:=index_bound d q i (by omega) hq hi'
  have hbj:=index_bound d q j (by omega) hq hj'
  have hg : Good d q (col d q i) (row d q i) (col d q j) (row d q j) := snake_good d q i hd ho hq hi'
  have hj:(z+1).val=j:=by
    rw [CompositeSnakeCover.next_val]
    unfold j i nxt
    by_cases h:z.val+1=4*k+1
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
  unfold snake
  rw [hj]
  change SnakeClass k d 0 s(((index d q i:ℕ):V k),((index d q j:ℕ):V k))
  have hmove {x:ℕ} {S:Finset ℕ} : x∈moved 0 S ↔ x∈S:=by simp [moved_mem]
  rcases hg with h|h|h|h
  · left
    refine ⟨index d q i,mem_image.mpr ⟨_,?_,rfl⟩,?_⟩
    · rw [hmove]
      have hh:=horizontalCut_nat d (col d q i) (row d q i) hd h.2.2
      simpa [index,add_comm] using hh
    · apply CompositeThreeRowFirst.orbitEdge_nat_forward (d:=1)
      unfold index
      rw [h.1,h.2.1]
      omega
  · left
    refine ⟨index d q j,mem_image.mpr ⟨_,?_,rfl⟩,?_⟩
    · rw [hmove]
      have hh:=horizontalCut_nat d (col d q j) (row d q j) hd h.2.2
      simpa [index,add_comm] using hh
    · apply CompositeThreeRowFirst.orbitEdge_nat_backward (d:=1)
      unfold index
      rw [h.1,h.2.1]
      omega
  · right
    refine ⟨index d q i,?_,?_⟩
    · have he:moved 0 (vertStarts d)=vertStarts d:=by ext x;simp [hmove]
      rw [he,cast_mem_iff k _ hv _ (hn.symm ▸ hbi)]
      intro hh
      apply h.2.2
      apply (verticalCut_nat_iff d (col d q i) (row d q i) hd hc).mp
      simpa [index,add_comm] using hh
    · unfold index
      rw [h.1,h.2.1,rowStep_eq k d q _ _ hn,orbitEdge]
  · right
    refine ⟨index d q j,?_,?_⟩
    · have he:moved 0 (vertStarts d)=vertStarts d:=by ext x;simp [hmove]
      rw [he,cast_mem_iff k _ hv _ (hn.symm ▸ hbj)]
      intro hh
      apply h.2.2
      apply (verticalCut_nat_iff d (col d q j) (row d q j) hd hc').mp
      simpa [index,add_comm] using hh
    · unfold index
      rw [h.1,h.2.1,rowStep_eq k d q _ _ hn,orbitEdge,Sym2.eq_swap]

theorem snake_class_shift (k d q t:ℕ) (hd:3 ≤ d) (ho:d%2=1) (hq:3 ≤ q)
    (hn:4*k+1=d*q) (z:V k) :
    SnakeClass k d t s(snake k d q z+(t:V k),snake k d q (z+1)+(t:V k)) := by
  have hmove (S:Finset ℕ) : moved 0 S=S:=by ext x;simp [moved_mem]
  have hg:=snake_class_zero k d q hd ho hq hn z
  rcases hg with ⟨x,hx,he⟩|⟨x,hx,he⟩
  · left
    refine ⟨x+t,?_,?_⟩
    · rw [hmove] at hx
      rw [cast_moved_iff]
      
      exact hx
    · have h:=congrArg (Sym2.map (fun a:V k=>a+t)) he
      simpa [orbitEdge,add_assoc,add_comm,add_left_comm] using h
  · right
    refine ⟨x+t,?_,?_⟩
    · rw [hmove] at hx
      exact fun hh=>hx ((cast_moved_iff k t _ x).mp hh)
    · have h:=congrArg (Sym2.map (fun a:V k=>a+t)) he
      simpa [orbitEdge,add_assoc,add_comm,add_left_comm] using h

#print axioms rowStep_eq
#print axioms snake_class_zero
#print axioms snake_class_shift
end PacketOrbit
