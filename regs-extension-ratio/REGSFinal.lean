import REGSRank
import REGSPath
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

namespace REGS.EulerZigzag

abbrev PermRanks (n : Nat) := Equiv.Perm (Fin n)

def Fits {n : Nat} (sig : Fin n → Bool) (p : PermRanks (n+1)) : Prop :=
  ∀ i, if sig i then p i.castSucc < p i.succ else p i.succ < p i.castSucc

def extendSig {n : Nat} (sig : Fin n → Bool) (up : Bool) : Fin (n+1) → Bool :=
  Fin.lastCases up sig

def insertRankFun {n : Nat} (r : Fin (n+1)) (p : PermRanks n) : Fin (n+1) → Fin (n+1) :=
  Fin.lastCases r (fun i => r.succAbove (p i))

theorem insertRankFun_inj {n : Nat} (r : Fin (n+1)) (p : PermRanks n) :
    Function.Injective (insertRankFun r p) := by
  intro x y h
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · rfl
  · simp [insertRankFun] at h
  · simp [insertRankFun] at h
  · simp only [insertRankFun,Fin.lastCases_castSucc] at h
    exact congrArg Fin.castSucc (p.injective (Fin.succAbove_right_injective h))

noncomputable def insertRank {n : Nat} (r : Fin (n+1)) (p : PermRanks n) : PermRanks (n+1) :=
  Equiv.ofBijective (insertRankFun r p) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨insertRankFun_inj r p,rfl⟩)

@[simp] theorem insertRank_last {n : Nat} (r : Fin (n+1)) (p : PermRanks n) :
    insertRank r p (Fin.last n) = r := by simp [insertRank,insertRankFun]

@[simp] theorem insertRank_cast {n : Nat} (r : Fin (n+1)) (p : PermRanks n) (i : Fin n) :
    insertRank r p i.castSucc = r.succAbove (p i) := by simp [insertRank,insertRankFun]

theorem insertRank_inj {n : Nat} :
    Function.Injective (fun rp : Fin (n+1) × PermRanks n => insertRank rp.1 rp.2) := by
  intro x y h
  have hr : x.1 = y.1 := by simpa using Equiv.congr_fun h (Fin.last n)
  apply Prod.ext hr
  apply Equiv.ext
  intro i
  have hp : x.1.succAbove (x.2 i) = y.1.succAbove (y.2 i) := by
    simpa using Equiv.congr_fun h i.castSucc
  rw [← hr] at hp
  exact Fin.succAbove_right_injective hp

noncomputable def rankDecomp (n : Nat) : Fin (n+1) × PermRanks n ≃ PermRanks (n+1) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨insertRank_inj,by simp [PermRanks,Fintype.card_perm,Nat.factorial_succ]⟩)

def rankCondition {n : Nat} (up : Bool) (r : Fin (n+1)) (s : Fin n) : Prop :=
  if up then s.castSucc < r else r ≤ s.castSucc

instance decRankCondition {n : Nat} (up : Bool) (r : Fin (n+1)) (s : Fin n) :
    Decidable (rankCondition up r s) := by
  unfold rankCondition
  split <;> infer_instance

theorem fits_insert {n : Nat} (sig : Fin n → Bool) (up : Bool)
    (r : Fin (n+2)) (p : PermRanks (n+1)) :
    Fits (extendSig sig up) (insertRank r p) ↔
      Fits sig p ∧ rankCondition up r (p (Fin.last n)) := by
  have aux (i : Fin n) : (i.castSucc : Fin (n+1)).succ = i.succ.castSucc := by
    apply Fin.ext
    rfl
  have hlast : (Fin.last n).succ = Fin.last (n+1) := by apply Fin.ext; rfl
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      have hi := h i.castSucc
      simpa only [extendSig,Fin.lastCases_castSucc,aux,insertRank_cast,
        Fin.succAbove_lt_succAbove_iff] using hi
    · have h₁ := h (Fin.last n)
      simpa only [extendSig,Fin.lastCases_last,hlast,insertRank_cast,insertRank_last,
        Fin.succAbove_lt_iff_castSucc_lt,Fin.lt_succAbove_iff_le_castSucc,rankCondition] using h₁
  · rintro ⟨h,h₁⟩ i
    induction i using Fin.lastCases with
    | last =>
      simpa only [extendSig,Fin.lastCases_last,hlast,insertRank_cast,insertRank_last,
        Fin.succAbove_lt_iff_castSucc_lt,Fin.lt_succAbove_iff_le_castSucc,rankCondition] using h₁
    | cast i =>
      simpa only [extendSig,Fin.lastCases_castSucc,aux,insertRank_cast,
        Fin.succAbove_lt_succAbove_iff] using h i

end REGS.EulerZigzag
#print axioms REGS.EulerZigzag.fits_insert

namespace REGS.EulerZigzag
open scoped BigOperators

abbrev Fiber {n : Nat} (sig : Fin n → Bool) (s : Fin (n+1)) :=
  {p : PermRanks (n+1) // Fits sig p ∧ p (Fin.last n) = s}

noncomputable def profile {n : Nat} (sig : Fin n → Bool) (s : Fin (n+1)) : Nat := by
  classical exact Fintype.card (Fiber sig s)

noncomputable def profileInsertEquiv {n : Nat} (sig : Fin n → Bool) (up : Bool)
    (r : Fin (n+2)) :
    {p : PermRanks (n+1) // Fits sig p ∧ rankCondition up r (p (Fin.last n))} ≃
    Fiber (extendSig sig up) r := by
  let f : {p : PermRanks (n+1) // Fits sig p ∧ rankCondition up r (p (Fin.last n))} →
      Fiber (extendSig sig up) r :=
    fun p => ⟨insertRank r p.val,(fits_insert sig up r p.val).mpr p.property,insertRank_last r p.val⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have hh : insertRank r a.val = insertRank r b.val :=
      congrArg (fun v : Fiber (extendSig sig up) r => v.val) h
    have h' : (r,a.val) = (r,b.val) := insertRank_inj hh
    exact Subtype.ext (congrArg Prod.snd h')
  · intro q
    obtain ⟨⟨s,p⟩,h⟩ := (rankDecomp (n+1)).surjective q.val
    change insertRank s p = q.val at h
    have hs : s = r := by
      have hh := Equiv.congr_fun h (Fin.last (n+1))
      rwa [insertRank_last,q.property.2] at hh
    subst s
    have hq : Fits (extendSig sig up) (insertRank r p) := h.symm ▸ q.property.1
    have hp := (fits_insert sig up r p).mp hq
    exact ⟨⟨p,hp⟩,Subtype.ext h⟩

def partitionRanks {n : Nat} (sig : Fin n → Bool) (P : Fin (n+1) → Prop) :
    {p : PermRanks (n+1) // Fits sig p ∧ P (p (Fin.last n))} ≃
      Σ s : {s // P s}, Fiber sig s.val where
  toFun p := ⟨⟨p.val (Fin.last n),p.property.2⟩,p.val,p.property.1,rfl⟩
  invFun q := ⟨q.2.val,q.2.property.1,q.2.property.2.symm ▸ q.1.property⟩
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨⟨s,hs⟩,⟨p,hp,hr⟩⟩
    change p (Fin.last n) = s at hr
    subst s
    rfl

theorem profile_step {n : Nat} (sig : Fin n → Bool) (up : Bool)
    (r : Fin (n+2)) :
    profile (extendSig sig up) r =
      ∑ s : {s // rankCondition up r s}, profile sig s.val := by
  classical
  unfold profile
  rw [← Fintype.card_congr (profileInsertEquiv sig up r),
    Fintype.card_congr (partitionRanks sig (rankCondition up r)),
    Fintype.card_sigma]

end REGS.EulerZigzag
#print axioms REGS.EulerZigzag.profile_step

namespace REGS.EulerZigzag
open Finset
open scoped BigOperators

def prefixSum {n : Nat} (f : Fin n → Nat) (r : Fin (n+1)) : Nat :=
  ∑ s : Fin n, if s.castSucc < r then f s else 0

def tailSum {n : Nat} (f : Fin n → Nat) (r : Fin (n+1)) : Nat :=
  ∑ s : Fin n, if r.rev ≤ s.castSucc then f s else 0

theorem sum_subtype_cond {ι : Type*} [Fintype ι] (C : ι → Prop) [DecidablePred C]
    (f : ι → Nat) : (∑ s : {s // C s}, f s.val) = ∑ s : ι, if C s then f s else 0 := by
  rw [← Finset.sum_subtype (univ.filter C) (by simp) f,Finset.sum_filter]

theorem prefixSum_monotone {n : Nat} (f : Fin n → Nat) : Monotone (prefixSum f) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro s _
  by_cases h : s.castSucc < a
  · simp [h,h.trans_le hab]
  · simp [h]

theorem tailSum_monotone {n : Nat} (f : Fin n → Nat) : Monotone (tailSum f) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro s _
  by_cases h : a.rev ≤ s.castSucc
  · simp [h,((Fin.rev_le_rev).mpr hab).trans h]
  · simp [h]

theorem prefixSum_mono_f {n : Nat} {f g : Fin n → Nat} (h : ∀ s, f s ≤ g s)
    (r : Fin (n+1)) : prefixSum f r ≤ prefixSum g r := by
  apply Finset.sum_le_sum
  intro s _
  split <;> simp_all

theorem tailSum_mono_f {n : Nat} {f g : Fin n → Nat} (h : ∀ s, f s ≤ g s)
    (r : Fin (n+1)) : tailSum f r ≤ tailSum g r := by
  apply Finset.sum_le_sum
  intro s _
  split <;> simp_all

def lowerSlice {n : Nat} (r : Fin (n+1)) : Fin r.val ≃ {s : Fin n // s.castSucc < r} where
  toFun i := ⟨⟨i.val,by have := i.isLt; have := r.isLt; omega⟩,i.isLt⟩
  invFun s := ⟨s.val.val,s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def upperSlice {n : Nat} (r : Fin (n+1)) : Fin r.val ≃ {s : Fin n // r.rev ≤ s.castSucc} where
  toFun i := ⟨⟨n-r.val+i.val,by have := i.isLt; have := r.isLt; omega⟩,by
    simp only [Fin.le_def,Fin.val_rev,Fin.val_castSucc]
    omega⟩
  invFun s := ⟨s.val.val-(n-r.val),by
    have h1 := s.val.isLt
    have h2 := r.isLt
    have h3 := s.property
    simp only [Fin.le_def,Fin.val_rev,Fin.val_castSucc] at h3
    omega⟩
  left_inv i := Fin.ext (by change n-r.val+i.val-(n-r.val)=i.val; omega)
  right_inv s := by
    apply Subtype.ext
    apply Fin.ext
    have h3 := s.property
    simp only [Fin.le_def,Fin.val_rev,Fin.val_castSucc] at h3
    change n-r.val+(s.val.val-(n-r.val))=s.val.val
    omega

theorem lower_le_upper {n : Nat} {f : Fin n → Nat} (hf : Monotone f) (r : Fin (n+1)) :
    prefixSum f r ≤ tailSum f r := by
  unfold prefixSum tailSum
  rw [← sum_subtype_cond (fun s : Fin n => s.castSucc < r),
    ← sum_subtype_cond (fun s : Fin n => r.rev ≤ s.castSucc)]
  rw [← Fintype.sum_equiv (lowerSlice r) (fun i => f (lowerSlice r i).val) _ (fun _ => rfl),
    ← Fintype.sum_equiv (upperSlice r) (fun i => f (upperSlice r i).val) _ (fun _ => rfl)]
  apply Finset.sum_le_sum
  intro i _
  apply hf
  change i.val ≤ n-r.val+i.val
  omega

theorem reflect_prefix_tail {n : Nat} (f : Fin n → Nat) (r : Fin (n+1)) :
    prefixSum (fun i => f i.rev) r = tailSum f r := by
  unfold prefixSum tailSum
  apply Fintype.sum_equiv Fin.revPerm
  intro s
  have h : s.castSucc < r ↔ r.rev ≤ s.rev.castSucc := by
    simp only [Fin.lt_def,Fin.le_def,Fin.val_rev,Fin.val_castSucc]
    have := r.isLt
    have := s.isLt
    omega
  change (if s.castSucc < r then f s.rev else 0) =
    (if r.rev ≤ s.rev.castSucc then f s.rev else 0)
  simp [h]

theorem reflect_tail_prefix {n : Nat} (f : Fin n → Nat) (r : Fin (n+1)) :
    tailSum (fun i => f i.rev) r = prefixSum f r := by
  simpa only [Fin.rev_rev] using (reflect_prefix_tail (fun i => f i.rev) r).symm

def lastDirection {n : Nat} (sig : Fin n → Bool) : Bool :=
  if h : 0<n then sig ⟨n-1,by omega⟩ else true

@[simp] theorem lastDirection_extend {n : Nat} (sig : Fin n → Bool) (up : Bool) :
    lastDirection (extendSig sig up) = up := by
  unfold lastDirection
  have hn : 0 < n+1 := by omega
  rw [dif_pos hn]
  have h : (⟨n+1-1,by omega⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by simp)
  rw [h]
  simp [extendSig]

noncomputable def orientedProfile {n : Nat} (sig : Fin n → Bool) (r : Fin (n+1)) : Nat :=
  if lastDirection sig then profile sig r else profile sig r.rev

theorem profile_as_prefix {n : Nat} (sig : Fin n → Bool) (r : Fin (n+2)) :
    profile (extendSig sig true) r = prefixSum (profile sig) r := by
  rw [profile_step]
  unfold prefixSum
  rw [sum_subtype_cond (rankCondition true r)]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.castSucc < r
  · have hh : rankCondition true r s := h
    rw [if_pos hh,if_pos h]
  · have hh : ¬ rankCondition true r s := h
    rw [if_neg hh,if_neg h]

theorem profile_as_suffix {n : Nat} (sig : Fin n → Bool) (r : Fin (n+2)) :
    profile (extendSig sig false) r.rev = tailSum (profile sig) r := by
  rw [profile_step]
  unfold tailSum
  rw [sum_subtype_cond (rankCondition false r.rev)]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : r.rev ≤ s.castSucc
  · have hh : rankCondition false r.rev s := h
    rw [if_pos hh,if_pos h]
  · have hh : ¬ rankCondition false r.rev s := h
    rw [if_neg hh,if_neg h]

theorem oriented_step {n : Nat} (sig : Fin n → Bool) (up : Bool) (r : Fin (n+2)) :
    orientedProfile (extendSig sig up) r =
      if up = lastDirection sig then prefixSum (orientedProfile sig) r
      else tailSum (orientedProfile sig) r := by
  have hF : orientedProfile sig =
      if lastDirection sig then profile sig else fun r => profile sig r.rev := by
    funext r
    unfold orientedProfile
    split <;> rfl
  rw [hF]
  cases h : lastDirection sig <;> cases up <;>
    simp [orientedProfile,profile_as_prefix,profile_as_suffix,reflect_tail_prefix,
      reflect_prefix_tail]

noncomputable def alternatingSignature : (n : Nat) → Fin n → Bool
  | 0 => fun i => Fin.elim0 i
  | n+1 => extendSig (alternatingSignature n) (!lastDirection (alternatingSignature n))

theorem oriented_mono {n : Nat} (sig : Fin n → Bool) : Monotone (orientedProfile sig) := by
  cases n with
  | zero =>
    intro a b _
    rw [show a = b from Fin.ext (by have := a.isLt; have := b.isLt; omega)]
  | succ n =>
    let old (i : Fin n) := sig i.castSucc
    let up := sig (Fin.last n)
    have hsig : sig = extendSig old up := by
      funext i
      induction i using Fin.lastCases <;> simp [extendSig,old,up]
    intro a b h
    rw [hsig,oriented_step,oriented_step]
    split <;> first | exact prefixSum_monotone _ h | exact tailSum_monotone _ h

theorem alternating_dominates {n : Nat} (sig : Fin n → Bool) (r : Fin (n+1)) :
    orientedProfile sig r ≤ orientedProfile (alternatingSignature n) r := by
  induction n with
  | zero =>
    have h : sig = alternatingSignature 0 := funext fun i => Fin.elim0 i
    rw [h]
  | succ n ih =>
    let old (i : Fin n) := sig i.castSucc
    let up := sig (Fin.last n)
    have hsig : sig = extendSig old up := by
      funext i
      induction i using Fin.lastCases <;> simp [extendSig,old,up]
    have hn : (!lastDirection (alternatingSignature n)) ≠ lastDirection (alternatingSignature n) := by
      cases lastDirection (alternatingSignature n) <;> decide
    rw [hsig,alternatingSignature,oriented_step,oriented_step,if_neg hn]
    split
    · exact (prefixSum_mono_f (ih old) r).trans (lower_le_upper
        (oriented_mono (alternatingSignature n)) r)
    · exact tailSum_mono_f (ih old) r

end REGS.EulerZigzag
#print axioms REGS.EulerZigzag.alternating_dominates

namespace REGS.EulerZigzag
open Finset
open scoped BigOperators

noncomputable def patternCount {n : Nat} (sig : Fin n → Bool) : Nat := by
  classical exact Fintype.card {p : PermRanks (n+1) // Fits sig p}

noncomputable def zigCount (n : Nat) : Nat := patternCount (alternatingSignature n)

theorem pattern_count_eq_profile_sum {n : Nat} (sig : Fin n → Bool) :
    patternCount sig = ∑ s, profile sig s := by
  classical
  let e : {p : PermRanks (n+1) // Fits sig p} ≃
      {p : PermRanks (n+1) // Fits sig p ∧ True} :=
    { toFun p := ⟨p.val,p.property,trivial⟩
      invFun p := ⟨p.val,p.property.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  unfold patternCount
  rw [Fintype.card_congr (e.trans (partitionRanks sig (fun _ => True))), Fintype.card_sigma]
  simpa only [profile,ite_true] using sum_subtype_cond (fun _ => True) (profile sig)

theorem oriented_sum_eq_count {n : Nat} (sig : Fin n → Bool) :
    (∑ s, orientedProfile sig s) = patternCount sig := by
  rw [pattern_count_eq_profile_sum]
  have hF : orientedProfile sig =
      if lastDirection sig then profile sig else fun r => profile sig r.rev := by
    funext r
    unfold orientedProfile
    split <;> rfl
  rw [hF]
  split
  · rfl
  · exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

theorem pattern_count_le_zig {n : Nat} (sig : Fin n → Bool) :
    patternCount sig ≤ zigCount n := by
  unfold zigCount
  rw [← oriented_sum_eq_count,← oriented_sum_eq_count]
  exact Finset.sum_le_sum (fun s _ => alternating_dominates sig s)

theorem tail_sum_weighted {n : Nat} (f : Fin n → Nat) :
    (∑ r : Fin (n+1), tailSum f r) = ∑ s : Fin n, (s.val+1)*f s := by
  unfold tailSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  let t : Fin (n+2) := ⟨s.val+1,by have := s.isLt; omega⟩
  have hrel (r : Fin (n+1)) : r.rev ≤ s.castSucc ↔ t.rev ≤ r.castSucc := by
    simp only [Fin.le_def,Fin.val_rev,Fin.val_castSucc,t]
    have := s.isLt
    have := r.isLt
    omega
  have hfun (r : Fin (n+1)) :
      (if r.rev ≤ s.castSucc then f s else 0) = if t.rev ≤ r.castSucc then f s else 0 := by
    simp [hrel r]
  simp only [hfun]
  rw [← sum_subtype_cond (fun r : Fin (n+1) => t.rev ≤ r.castSucc)]
  rw [← Fintype.sum_equiv (upperSlice t) (fun _ => f s) _ (fun _ => rfl)]
  simp [t]

theorem weighted_half {n : Nat} {f : Fin n → Nat} (hf : Monotone f) :
    (n+1)*(∑ s : Fin n, f s) ≤ 2*(∑ s : Fin n, (s.val+1)*f s) := by
  let w (s : Fin n) := s.val+1
  let T := ∑ s : Fin n, w s * f s
  let U := ∑ s : Fin n, w s * f s.rev
  have hw (s : Fin n) : w s + w s.rev = n+1 := by
    simp only [w,Fin.val_rev]
    have := s.isLt
    omega
  have hrevT : (∑ s : Fin n, w s.rev * f s.rev) = T :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  have hrevU : (∑ s : Fin n, w s.rev * f s) = U := by
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun s => by change _ = w s.rev * f s.rev.rev; rw [Fin.rev_rev])
  have hineq : U+U ≤ T+T := calc
    U+U = (∑ s : Fin n, w s * f s.rev) + (∑ s : Fin n, w s.rev * f s) := by
      rw [hrevU]
    _ ≤ (∑ s : Fin n, w s * f s) + (∑ s : Fin n, w s.rev * f s.rev) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      rcases le_total s s.rev with h | h
      · exact mul_add_mul_le_mul_add_mul (show w s ≤ w s.rev from Nat.add_le_add_right h 1) (hf h)
      · exact mul_add_mul_le_mul_add_mul' (show w s.rev ≤ w s from Nat.add_le_add_right h 1) (hf h)
    _ = T+T := by rw [hrevT]
  have hwhole : (n+1)*(∑ s : Fin n, f s) = T+U := by
    rw [← hrevU]
    unfold T
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [← add_mul,hw]
  rw [hwhole]
  change T+U ≤ 2*T
  omega

theorem zig_count_growth (n : Nat) : (n+2)*zigCount n ≤ 2*zigCount (n+1) := by
  unfold zigCount
  rw [← oriented_sum_eq_count,← oriented_sum_eq_count]
  have hn : (!lastDirection (alternatingSignature n)) ≠ lastDirection (alternatingSignature n) := by
    cases lastDirection (alternatingSignature n) <;> decide
  have hnew (r : Fin (n+2)) :
      orientedProfile (alternatingSignature (n+1)) r =
        tailSum (orientedProfile (alternatingSignature n)) r := by
    rw [alternatingSignature,oriented_step,if_neg hn]
  simp only [hnew,tail_sum_weighted]
  exact weighted_half (oriented_mono (alternatingSignature n))

end REGS.EulerZigzag
#print axioms REGS.EulerZigzag.pattern_count_le_zig
#print axioms REGS.EulerZigzag.zig_count_growth

namespace REGS.EulerZigzag

theorem zig_count_growth_iter (j d : Nat) :
    (j+d+1).factorial * zigCount j ≤ 2^d * (j+1).factorial * zigCount (j+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := zig_count_growth (j+d)
    have hd : j + (d+1) + 1 = (j+d+1)+1 := by omega
    have hz : j + (d+1) = j+d+1 := by omega
    change (j+(d+1)+1).factorial * zigCount j ≤
      2^(d+1) * (j+1).factorial * zigCount (j+(d+1))
    rw [hd,Nat.factorial_succ,hz,pow_succ]
    calc
      (j+d+1+1)*(j+d+1).factorial*zigCount j =
          (j+d+1+1)*((j+d+1).factorial*zigCount j) := Nat.mul_assoc _ _ _
      _ ≤
          (j+d+1+1)*(2^d*(j+1).factorial*zigCount (j+d)) := Nat.mul_le_mul_left _ ih
      _ = (2^d*(j+1).factorial)*((j+d+2)*zigCount (j+d)) := by ac_rfl
      _ ≤ (2^d*(j+1).factorial)*(2*zigCount (j+d+1)) := Nat.mul_le_mul_left _ hh
      _ = 2^d*2*(j+1).factorial*zigCount (j+d+1) := by ac_rfl

end REGS.EulerZigzag
#print axioms REGS.EulerZigzag.zig_count_growth_iter

namespace REGS.EulerZigzag

theorem lastDirection_of_nonempty {n : Nat} (sig : Fin (n+1) → Bool) :
    lastDirection sig = sig (Fin.last n) := by
  unfold lastDirection
  have hn : 0 < n+1 := by omega
  rw [dif_pos hn]
  congr 1

theorem alternatingSignature_parity (n : Nat) (i : Fin n) :
    alternatingSignature n i = decide (i.val % 2 = 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | cast i =>
      change extendSig (alternatingSignature n) _ i.castSucc = _
      simpa only [extendSig,Fin.lastCases_castSucc,Fin.val_castSucc] using ih i
    | last =>
      simp only [alternatingSignature,extendSig,Fin.lastCases_last,Fin.val_last]
      cases n with
      | zero => rfl
      | succ n =>
        rw [lastDirection_of_nonempty,ih (Fin.last n)]
        change (!decide (n%2=1)) = decide ((n+1)%2=1)
        by_cases h : n%2=1
        · have h' : ¬ ((n+1)%2=1) := by omega
          simp [h,h']
        · have h' : (n+1)%2=1 := by omega
          simp [h,h']

theorem euler_ratio_glue {j d EA EB : Nat}
    (path : (j+1).factorial * EA ≤ (j+d+1).factorial * zigCount j)
    (layers : 2^d ≤ EB) : EA ≤ zigCount (j+d) * EB := by
  have hl : (j+1).factorial * EA ≤ (j+1).factorial * (zigCount (j+d)*EB) := calc
    (j+1).factorial * EA ≤ (j+d+1).factorial * zigCount j := path
    _ ≤ 2^d*(j+1).factorial*zigCount (j+d) := zig_count_growth_iter j d
    _ = ((j+1).factorial*zigCount (j+d))*2^d := by ac_rfl
    _ ≤ ((j+1).factorial*zigCount (j+d))*EB := Nat.mul_le_mul_left _ layers
    _ = (j+1).factorial * (zigCount (j+d)*EB) := Nat.mul_assoc _ _ _
  exact Nat.le_of_mul_le_mul_left hl (Nat.factorial_pos _)

end REGS.EulerZigzag
#print axioms REGS.EulerZigzag.alternatingSignature_parity
#print axioms REGS.EulerZigzag.euler_ratio_glue

namespace REGS.ExtensionRatio

noncomputable def EulerFactor (n : Nat) : Nat :=
  if n = 0 then 1 else REGS.EulerZigzag.zigCount (n-1)

theorem zero_extCount (A : ArcRel (Fin 0)) : extCount 0 A = 1 := by
  classical
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨Equiv.refl _, fun {x _} _ => Fin.elim0 x⟩, ?_⟩
  intro p
  apply Subtype.ext
  exact Equiv.ext fun i => Fin.elim0 i

theorem euler_upper_of_companion_bounds {n j : Nat} {A B : ArcRel (Fin n)}
    (hj : j+1 ≤ n)
    (path_cap : (j+1).factorial * extCount n A ≤ n.factorial * REGS.EulerZigzag.zigCount j)
    (layer_floor : 2^(n-(j+1)) ≤ extCount n B) :
    extCount n A ≤ EulerFactor n * extCount n B := by
  let d := n-(j+1)
  have hd : j+d+1 = n := by dsimp [d]; omega
  have hd' : j+d = n-1 := by omega
  have h0 : n ≠ 0 := by omega
  have hp : (j+1).factorial * extCount n A ≤
      (j+d+1).factorial * REGS.EulerZigzag.zigCount j := by rwa [hd]
  have h := REGS.EulerZigzag.euler_ratio_glue hp layer_floor
  simpa [EulerFactor,h0,hd'] using h

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.euler_upper_of_companion_bounds

namespace REGS.ExtensionRatio

theorem arcLength_has_path {n m : Nat} {B : ArcRel (Fin n)}
    {p : Equiv.Perm (Fin n)} (hp : TopOrder B p) {x : Fin n} (h : ArcLength B m x) :
    ∃ u : Fin (m+1) ↪ Fin n, u (Fin.last m) = x ∧
      (∀ i : Fin m, B (u i.castSucc) (u i.succ)) ∧
      ∀ i : Fin (m+1), p (u i) ≤ p x := by
  induction h with
  | zero v =>
    let u : Fin (0+1) ↪ Fin n := ⟨fun _ => v,fun a b _ => Fin.ext (by
      have := a.isLt
      have := b.isLt
      omega)⟩
    exact ⟨u,rfl,(fun i => Fin.elim0 i),fun _ => le_rfl⟩
  | @step m x y hxy hB ih =>
    obtain ⟨u,hu,hprev,hbound⟩ := ih
    have hy := hp hB
    let f : Fin (m+1+1) → Fin n := Fin.lastCases y u
    have hyNe (i : Fin (m+1)) : y ≠ u i := by
      intro h
      have hb := hbound i
      rw [← h] at hb
      exact hy.not_ge hb
    have hf : Function.Injective f := by
      intro a b h
      induction a using Fin.lastCases <;> induction b using Fin.lastCases
      · rfl
      · simp only [f,Fin.lastCases_last,Fin.lastCases_castSucc] at h
        exact (hyNe _ h).elim
      · simp only [f,Fin.lastCases_last,Fin.lastCases_castSucc] at h
        exact (hyNe _ h.symm).elim
      · simp only [f,Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (u.injective h)
    let u' : Fin (m+1+1) ↪ Fin n := ⟨f,hf⟩
    refine ⟨u',by simp [u',f],?_,?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        have hl : (Fin.last m).succ = Fin.last (m+1) := Fin.ext rfl
        simpa only [hl,u',Function.Embedding.coeFn_mk,f,Fin.lastCases_castSucc,
          Fin.lastCases_last,hu] using hB
      | cast i =>
        have hi : (i.castSucc : Fin (m+1)).succ = i.succ.castSucc := Fin.ext rfl
        simpa only [hi,u',Function.Embedding.coeFn_mk,f,Fin.lastCases_castSucc] using hprev i
    · intro i
      induction i using Fin.lastCases with
      | last => simp [u',f]
      | cast i =>
        simpa only [u',Function.Embedding.coeFn_mk,f,Fin.lastCases_castSucc] using
          (hbound i).trans hy.le

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.arcLength_has_path

namespace REGS.ExtensionRatio

theorem euler_path_cap {n j : Nat} {D A : ArcRel (Fin n)}
    (hD : Oriented D) (hA : MaxAcyclic D A) (u : Fin (j+1) ↪ Fin n)
    (path_edges : ∀ i : Fin j, D (u i.castSucc) (u i.succ)) :
    (j+1).factorial * extCount n A ≤ n.factorial * REGS.EulerZigzag.zigCount j := by
  classical
  let sig (i : Fin j) := decide (Relation.TransGen A (u i.castSucc) (u i.succ))
  have hFits (p : Equiv.Perm (Fin n)) (hp : TopOrder A p) :
      REGS.EulerZigzag.Fits sig (pathOrderType u p) := by
    intro i
    by_cases h : Relation.TransGen A (u i.castSucc) (u i.succ)
    · have hlt := (pathOrderType_lt u p i.castSucc i.succ).mpr (topOrder_mono_on_path hp h)
      simpa [sig,h] using hlt
    · have hr := (maximal_comparable hD hA (path_edges i)).resolve_left h
      have hlt := (pathOrderType_lt u p i.succ i.castSucc).mpr (topOrder_mono_on_path hp hr)
      simpa [sig,h] using hlt
  have h₁ := path_pattern_restriction u (REGS.EulerZigzag.Fits sig) hFits
  change (j+1).factorial * extCount n A ≤ n.factorial * REGS.EulerZigzag.patternCount sig at h₁
  exact h₁.trans (Nat.mul_le_mul_left _ (REGS.EulerZigzag.pattern_count_le_zig sig))

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.euler_path_cap

namespace REGS.ExtensionRatio

theorem euler_upper {n : Nat} {D A B : ArcRel (Fin n)}
    (hD : Oriented D) (hA : MaxAcyclic D A) (hB : MaxAcyclic D B) :
    extCount n A ≤ EulerFactor n * extCount n B := by
  by_cases hn : n = 0
  · subst n
    simp [EulerFactor,zero_extCount]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨k,hk,_,⟨x,hx⟩,hlower⟩ := acyclic_has_longest_arcLength hn' B hB.1
  obtain ⟨p,hp⟩ := finite_acyclic_has_topOrder hB.1
  let j := k-1
  have hj : j+1 = k := by dsimp [j]; omega
  obtain ⟨u,_,hpath,_⟩ := arcLength_has_path hp hx
  have hsize : j+1 ≤ n := by
    have h := Fintype.card_le_of_injective u u.injective
    simpa only [Fintype.card_fin,j] using h
  have hcap := euler_path_cap hD hA u (fun i => hB.2.1 (hpath i))
  exact euler_upper_of_companion_bounds hsize hcap (by simpa only [hj] using hlower)

end REGS.ExtensionRatio
#print axioms REGS.ExtensionRatio.euler_upper
