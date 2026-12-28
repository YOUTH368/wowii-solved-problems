/- SPDX-License-Identifier: MIT -/
import IndependentPacket
namespace IndependentMarks
open Finset PacketCuts IndependentPlaced IndependentPacket
open PacketOrbit (castStarts cast_mem_iff cast_moved_iff)
open PacketPlaced (moved moved_mem)
open EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open ThreeRectangleTransport ThreeRectangleTranslation
open ThreeRectangleKeying (translated_disjoint translated_partition)
abbrev V (k:ℕ) := ZMod (4*k+1)

theorem avoid_big (k b:ℕ) (_hb:3 ≤ b) (hN:7*b ≤ 4*k+1) (y:V k) :
    ∃ r:ℕ, (r=0 ∨ r=4*k+1-3*b) ∧ y-(r:V k)∉castStarts k (vertStarts b) := by
  by_cases h:y∈castStarts k (vertStarts b)
  · refine ⟨4*k+1-3*b,Or.inr rfl,?_⟩
    intro hh
    obtain ⟨a,ha,hea⟩:=mem_image.mp h
    obtain ⟨d,hd,hed⟩:=mem_image.mp hh
    have ha' :=vert_bound b a ha
    have hd' :=vert_bound b d hd
    have he : ((d+(4*k+1-3*b):ℕ):V k)=(a:V k):=by
      push_cast only [Nat.cast_add]
      rw [hed,hea]
      abel
    have hv:=congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · exact ⟨0,Or.inl rfl,by simpa using h⟩

theorem avoid_small (k b c:ℕ) (hc:3 ≤ c) (hN:3*b+5*c<4*k+1) (z:V k) :
    ∃ s:ℕ,3*b ≤ s ∧ finish s c<4*k+1 ∧ z∉castStarts k (rightVert s c) := by
  let R:=Icc (3*b) (4*k+1-3*c)
  let S:=castStarts k (vertStarts c)
  let T:=S.image (fun d=>z-d)
  have hR:R.card=4*k+1-3*c+1-3*b:=by simp [R,Nat.card_Icc]
  have hT:T.card ≤ 2*(c-1):=card_image_le.trans (card_image_le.trans (vert_card_le c))
  have hInj:Set.InjOn (fun s:ℕ=>(s:V k)) ↑R:=by
    intro x hx y hy he
    change x∈R at hx
    change y∈R at hy
    have hx':x<4*k+1:=by dsimp [R] at hx; rw [mem_Icc] at hx;omega
    have hy':y<4*k+1:=by dsimp [R] at hy; rw [mem_Icc] at hy;omega
    have hh:=congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt hx',ZMod.val_natCast_of_lt hy'] at hh
  have hCard:(R.image (fun s:ℕ=>(s:V k))).card=R.card:=card_image_of_injOn hInj
  have he:∃ v∈R.image (fun s:ℕ=>(s:V k)),v∉T:=by
    by_contra! h
    have hh:=card_le_card h
    omega
  obtain ⟨v,hv,hv'⟩:=he
  obtain ⟨s,hs,rfl⟩:=mem_image.mp hv
  have hs':3*b ≤ s∧s ≤ 4*k+1-3*c:=mem_Icc.mp hs
  refine ⟨s,hs'.1,by unfold finish;omega,?_⟩
  intro hz
  have hm:z-(s:V k)∈S:=by
    apply (cast_moved_iff k s (vertStarts c) (z-(s:V k))).mp
    simpa [rightVert] using hz
  apply hv'
  exact mem_image.mpr ⟨_,hm,by abel⟩

theorem wrap_safe (k b c r s:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hs:3*b ≤ s)
    (hf:finish s c<4*k+1) (hr:r=0 ∨ r=4*k+1-3*b) :
    (-1-(r:V k))∉castStarts k (unitStarts b) ∧
    (-1-(r:V k))∉castStarts k (rightUnit s c) := by
  have hN:3*b+3*c ≤ 4*k+1:=by unfold finish at hf;omega
  let w:=4*k+1-1-r
  have hw:w<4*k+1:=by dsimp [w];omega
  have hcast:(w:V k)=-1-(r:V k):=by
    have hsum:w+1+r=4*k+1:=by dsimp [w];rcases hr with h|h <;> omega
    have hh:((w+1+r:ℕ):V k)=0:=by rw [hsum];exact ZMod.natCast_self _
    push_cast at hh
    apply eq_sub_of_add_eq
    calc
      _ = (w:V k)+1+(r:V k)-1 := by abel
      _ = -1 := by rw [hh];simp
  rw [←hcast]
  have hbnd:∀ a∈unitStarts b,a<4*k+1:=fun a ha=>by have :=unit_bound b a hb ha;omega
  have hcnd:∀ a∈rightUnit s c,a<4*k+1:=fun a ha=>by
    have h1: s ≤ a:=(moved_mem.mp ha).1
    have h2:=unit_bound c _ hc (moved_mem.mp ha).2
    unfold finish at hf
    omega
  rw [cast_mem_iff k _ hbnd w hw,cast_mem_iff k _ hcnd w hw]
  constructor
  · intro h
    have :=unit_bound b w hb h
    dsimp [w] at *
    rcases hr with h|h <;> omega
  · intro h
    have h1:s ≤ w:=(moved_mem.mp h).1
    have h2:=unit_bound c _ hc (moved_mem.mp h).2
    dsimp [w] at *
    unfold finish at hf
    rcases hr with h|h <;> omega

theorem translated_keyed (k:ℕ) (a b c x y z t:V k)
    (h:KeyedTriple k a b c (x+t) (y+t) (z+t)) : KeyedTriple k a b c x y z := by
  obtain ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,hx,hy,hz⟩:=h
  exact ⟨fun w=>A w-t,fun w=>D w-t,fun w=>E w-t,
    translate_cycle_bijective hA t,translate_cycle_bijective hD t,translate_cycle_bijective hE t,
    translated_disjoint A D t hAD,translated_disjoint A E t hAE,translated_disjoint D E t hDE,
    translated_partition A D E t _ hcov,
    (translated_cycle_orbit_mem A t a x).mpr hx,
    (translated_cycle_orbit_mem D t b y).mpr hy,
    (translated_cycle_orbit_mem E t c z).mpr hz⟩

theorem ordered_keyed (k b c q r:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1)
    (hq:7 ≤ q) (hr:7 ≤ r) (hn:4*k+1=b*q) (hn':4*k+1=c*r) (hbc:c<b)
    (x y z:V k) : KeyedTriple k 1 (b:V k) (c:V k) x y z := by
  have hB:7*b ≤ 4*k+1:=by rw [hn,Nat.mul_comm 7];exact Nat.mul_le_mul_left b hq
  have hR:9 ≤ r:=by
    by_contra! h
    have hodd:r%2=1:=by have he:=congrArg (fun n:ℕ=>n%2) hn';rw [Nat.mul_mod,hco,Nat.one_mul] at he;omega
    have hr7:r=7:=by omega
    have hC:4*k+1=7*c:=by rw [hn',hr7,Nat.mul_comm]
    omega
  have hC:9*c ≤ 4*k+1:=by rw [hn',Nat.mul_comm 9];exact Nat.mul_le_mul_left c hR
  have hN:3*b+5*c<4*k+1:=by omega
  let t:V k := -1-x
  obtain ⟨o,ho,hy⟩:=avoid_big k b hb hB (y+t)
  obtain ⟨s,hs,hf,hz⟩:=avoid_small k b c hc hN (z+t-(o:V k))
  have hx:=wrap_safe k b c o s hb hc hs hf ho
  have hx':x+t-(o:V k)=-1-(o:V k):=by dsimp [t];abel
  apply translated_keyed k 1 b c x y z (t-(o:V k))
  simpa only [add_sub_assoc] using placed_keyed k b c q r s hb hc hbo hco
    (by omega) (by omega) hn hn' (by omega) hs hf
    (x+t-(o:V k)) (y+t-(o:V k)) (z+t-(o:V k))
    (by rw [hx'];exact hx.1) (by rw [hx'];exact hx.2) hy hz

theorem normalized_keyed (k b c q r:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1)
    (hq:7 ≤ q) (hr:7 ≤ r) (hn:4*k+1=b*q) (hn':4*k+1=c*r) (hne:b≠c)
    (x y z:V k) : KeyedTriple k 1 (b:V k) (c:V k) x y z := by
  by_cases h:c<b
  · exact ordered_keyed k b c q r hb hc hbo hco hq hr hn hn' h x y z
  · exact triple_swap_last k 1 b c x y z
      (ordered_keyed k c b r q hc hb hco hbo hr hq hn' hn (by omega) x z y)
#print axioms normalized_keyed
end IndependentMarks
