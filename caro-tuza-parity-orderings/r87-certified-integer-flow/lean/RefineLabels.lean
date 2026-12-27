import FiniteCoverTrace
namespace ParityAutomaton

def digit (b : Bool) : Nat := if b then 1 else 0

def packBits : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n+1, f => digit (f 0) + 2 * packBits (fun i : Fin n => f i.succ)

def unpackBits : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n+1, z => Fin.cases (z%2 == 1) (unpackBits n (z/2))

theorem digit_bound (b : Bool) : digit b < 2 := by cases b <;> decide

theorem packBits_bound {n : Nat} (f : Fin n → Bool) : packBits f < 2^n := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    have h := ih (fun i : Fin n => f i.succ)
    have hd := digit_bound (f 0)
    rw [packBits,Nat.pow_succ]
    omega

theorem digit_mod (b : Bool) (z : Nat) :
    ((digit b + 2*z)%2==1)=b := by
  cases b <;> simp [digit] <;> omega

theorem digit_div (b : Bool) (z : Nat) : (digit b + 2*z)/2=z := by
  have h := digit_bound b
  omega

theorem unpack_pack {n : Nat} (f : Fin n → Bool) : unpackBits n (packBits f)=f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((digit (f 0)+2*packBits (fun i : Fin n => f i.succ))%2==1)=f 0
      exact digit_mod _ _
    · simp [packBits,unpackBits,digit_div,ih]

theorem packBits_inj {n : Nat} {f g : Fin n → Bool} (h : packBits f=packBits g) : f=g := by
  rw [← unpack_pack f,← unpack_pack g,h]

abbrev LabelInfo (k t : Nat) := Sum (Fin k) (Fin t × (Fin k → Bool))

def labelBound (k t : Nat) := k + t*2^k

def encodeInfo {k t : Nat} : LabelInfo k t → Nat
  | .inl v => v.val
  | .inr (c,mask) => k + (2^k*c.val + packBits mask)

theorem encodeInfo_lt {k t : Nat} (a : LabelInfo k t) : encodeInfo a < labelBound k t := by
  cases a with
  | inl v =>
    change v.val < k+t*2^k
    have h := v.isLt
    omega
  | inr p =>
    obtain ⟨c,mask⟩ := p
    have hp := packBits_bound mask
    have hmul := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt c.isLt)
    rw [Nat.mul_succ] at hmul
    change k+(2^k*c.val+packBits mask)<k+t*2^k
    rw [Nat.mul_comm t]
    omega

def decodeInfo (k t a : Nat) : Option (LabelInfo k t) :=
  if h : a<k then some (.inl ⟨a,h⟩)
  else if hh : a<labelBound k t then
    have hc : (a-k)/2^k<t := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<2))).mpr (by
      unfold labelBound at hh
      omega)
    some (.inr (⟨(a-k)/2^k,hc⟩,unpackBits k ((a-k)%2^k)))
  else none

theorem decode_encodeInfo {k t : Nat} (a : LabelInfo k t) :
    decodeInfo k t (encodeInfo a)=some a := by
  cases a with
  | inl v =>
    simp [encodeInfo,decodeInfo,v.isLt]
  | inr p =>
    obtain ⟨c,mask⟩ := p
    have hb := packBits_bound mask
    have hA := encodeInfo_lt (Sum.inr (c,mask) : LabelInfo k t)
    have hnot : ¬ encodeInfo (Sum.inr (c,mask) : LabelInfo k t)<k := by
      simp [encodeInfo]
    unfold decodeInfo
    rw [dif_neg hnot,dif_pos hA]
    have hd : (2^k*c.val + packBits mask)/2^k=c.val := by
      rw [Nat.mul_add_div (Nat.pow_pos (by decide : 0<2)),Nat.div_eq_of_lt hb,Nat.add_zero]
    have hr : (2^k*c.val + packBits mask)%2^k=packBits mask := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    simp [encodeInfo,Nat.add_sub_cancel_left,hd,hr,unpack_pack]

theorem encodeInfo_inj {k t : Nat} {a b : LabelInfo k t} (h : encodeInfo a=encodeInfo b) :
    a=b := by
  have h' := congrArg (decodeInfo k t) h
  rw [decode_encodeInfo,decode_encodeInfo] at h'
  exact Option.some.inj h'

theorem decodeInfo_none {k t a : Nat} (h : labelBound k t≤a) : decodeInfo k t a=none := by
  have hk : ¬ a<k := by unfold labelBound at h; omega
  have hh : ¬ a<labelBound k t := by omega
  simp [decodeInfo,hk,hh]

abbrev LocalVertex (k m : Nat) := Sum (Fin k) (Fin m)

-- B: cover-cover adjacency, D: unrefined outside type adjacency.
-- X: actual adjacency between each outside vertex and cover vertex.
def localAdj {k m : Nat} (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool) :
      LocalVertex k m → LocalVertex k m → Bool
  | .inl u,.inl v => B u v
  | .inl u,.inr x => X x u
  | .inr x,.inl u => X x u
  | .inr x,.inr y => E x y

def refinedInfo {k m t : Nat} (base : Fin m → Fin t) (X : Fin m → Fin k → Bool) :
    LocalVertex k m → LabelInfo k t
  | .inl u => .inl u
  | .inr x => .inr (base x,X x)

def refinedLabel {k m t : Nat} (base : Fin m → Fin t) (X : Fin m → Fin k → Bool)
    (v : LocalVertex k m) : Nat := encodeInfo (refinedInfo base X v)

def infoAdj {k t : Nat} (B : Fin k → Fin k → Bool) (D : Fin t → Fin t → Bool) :
    LabelInfo k t → LabelInfo k t → Bool
  | .inl u,.inl v => B u v
  | .inl u,.inr (_,mask) => mask u
  | .inr (_,mask),.inl u => mask u
  | .inr (c,_),.inr (d,_) => D c d

def refinedAdj (k t : Nat) (B : Fin k → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (a b : Nat) : Bool :=
  match decodeInfo k t a,decodeInfo k t b with
  | some u,some v => infoAdj B D u v
  | _,_ => false

theorem refined_label_bound {k m t : Nat} (base : Fin m → Fin t) (X : Fin m → Fin k → Bool)
    (v : LocalVertex k m) : refinedLabel base X v < labelBound k t := encodeInfo_lt _

theorem refined_homogeneous {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ x y, x≠y → E x y = D (base x) (base y)) :
    homogeneous (refinedLabel base X) (localAdj B X E) (refinedAdj k t B D) := by
  intro u v hne
  simp only [refinedLabel,refinedAdj,decode_encodeInfo]
  cases u <;> cases v
  all_goals simp [localAdj,refinedInfo,infoAdj] at *
  exact hbase _ _ hne

def coverLabel (k x : Nat) : Bool := decide (x<k)

theorem coverLabel_refined {k m t : Nat} (base : Fin m → Fin t)
    (X : Fin m → Fin k → Bool) (v : LocalVertex k m) :
    coverLabel k (refinedLabel base X v) = (match v with | .inl _ => true | .inr _ => false) := by
  cases v with
  | inl u => simp [coverLabel,refinedLabel,refinedInfo,encodeInfo]
  | inr x =>
    have h : ¬ k+(2^k*(base x).val+packBits (X x))<k := by omega
    simp [coverLabel,refinedLabel,refinedInfo,encodeInfo,h]

theorem cover_refined_inj {k m t : Nat} (base : Fin m → Fin t)
    (X : Fin m → Fin k → Bool) (u v : LocalVertex k m)
    (hu : coverLabel k (refinedLabel base X u) = true)
    (hv : coverLabel k (refinedLabel base X v) = true)
    (he : refinedLabel base X u=refinedLabel base X v) : u=v := by
  cases u with
  | inr x => simp [coverLabel_refined] at hu
  | inl u =>
    cases v with
    | inr y => simp [coverLabel_refined] at hv
    | inl v =>
      change u.val=v.val at he
      rw [Fin.ext he]

def neighborLists (n : Nat) (H : Nat → Nat → Bool) (a : Nat) : List Nat :=
  (List.range n).filter (H a)

theorem bounded_exactLists (n : Nat) (H : Nat → Nat → Bool)
    (hb : ∀ a b, n≤b → H a b=false) : exactLists H (neighborLists n H) := by
  intro a
  constructor
  · exact List.nodup_range.sublist List.filter_sublist
  · intro b
    rw [neighborLists,List.mem_filter,List.mem_range]
    constructor
    · exact And.right
    · intro h
      have hl : b<n := by
        by_cases h' : b<n
        · exact h'
        · rw [hb a b (by omega)] at h
          contradiction
      exact ⟨hl,h⟩

theorem refined_adj_bounded (k t : Nat) (B : Fin k → Fin k → Bool)
    (D : Fin t → Fin t → Bool) (a b : Nat) (hb : labelBound k t≤b) :
    refinedAdj k t B D a b=false := by
  simp [refinedAdj,decodeInfo_none hb]

theorem refined_exactLists (k t : Nat) (B : Fin k → Fin k → Bool) (D : Fin t → Fin t → Bool) :
    exactLists (refinedAdj k t B D) (neighborLists (labelBound k t) (refinedAdj k t B D)) :=
  bounded_exactLists _ _ (refined_adj_bounded k t B D)

theorem refined_restrictedLists (k t : Nat) (B : Fin k → Fin k → Bool) (D : Fin t → Fin t → Bool) :
    exactLists (restrictedAdj (coverLabel k) (refinedAdj k t B D))
      (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D))) := by
  apply bounded_exactLists
  intro a b h
  simp [restrictedAdj,refined_adj_bounded k t B D a b h]

#print axioms packBits_bound
#print axioms unpack_pack
#print axioms packBits_inj
#print axioms encodeInfo_lt
#print axioms decode_encodeInfo
#print axioms encodeInfo_inj
#print axioms decodeInfo_none
#print axioms refined_label_bound
#print axioms refined_homogeneous
#print axioms coverLabel_refined
#print axioms cover_refined_inj
#print axioms bounded_exactLists
#print axioms refined_exactLists
#print axioms refined_restrictedLists
end ParityAutomaton
