import ParityFiveState
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option warningAsError true
set_option maxHeartbeats 0
open scoped BigOperators
namespace ParityFiveState
open St

variable {ι : Type*} [DecidableEq ι]

/-- Residual degree of a surviving member of a twin class. -/
def degree (clique : Bool) (N : Finset ι) (r : ι→ℕ) (i : ι) : ℕ :=
  (if clique then r i-1 else 0) + ∑ j∈N, r j

def degreeBit (clique : Bool) (N : Finset ι) (n : ι→ℕ) (s : ι→St) (i : ι) : ℕ :=
  ((if clique then (bit (n i) (s i)+1)%2 else 0) + ∑ j∈N, bit (n j) (s j))%2

def zeroDegree (clique : Bool) (N : Finset ι) (n : ι→ℕ) (s : ι→St) (i : ι) : Prop :=
  (∀ j∈N, s j=exhausted) ∧ (clique=false ∨ oneCount (n i) (s i))

def noRemovedNeighbor (clique : Bool) (N : Finset ι) (s : ι→St) (i : ι) : Prop :=
  (∀ j∈N, s j=untouched) ∧ (clique=false ∨ s i=untouched)

theorem sum_parity (N : Finset ι) (r : ι→ℕ) :
    (∑ j∈N, r j)%2 = (∑ j∈N, (r j)%2)%2 := by
  induction N using Finset.induction_on with
  | empty => simp
  | insert a N ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Nat.add_mod,ih]
    omega

theorem symbolic_degree_bit (clique : Bool) (N : Finset ι) (n r : ι→ℕ) (i : ι)
    (hi : 0<r i) :
    degree clique N r i %2 = degreeBit clique N n (fun j=>encode (n j) (r j)) i := by
  unfold degree degreeBit
  simp only [encode_bit]
  have he := sum_parity N r
  cases clique <;> simp only [Bool.false_eq_true, if_false, if_true, zero_add] at *
  · exact he
  · rw [Nat.add_mod,he]
    omega

omit [DecidableEq ι] in
theorem symbolic_degree_zero (clique : Bool) (N : Finset ι) (n r : ι→ℕ) (i : ι)
    (hn : ∀ j, 0<n j) (hi : 0<r i) :
    degree clique N r i = 0 ↔ zeroDegree clique N n (fun j=>encode (n j) (r j)) i := by
  have hZ (j : ι) : encode (n j) (r j)=exhausted ↔ r j=0 := by
    have h := encode_positive (n:=n j) (r:=r j) (hn j)
    unfold positive at h
    constructor
    · intro hz
      by_contra hne
      exact (h.mpr (Nat.pos_of_ne_zero hne)) hz
    · intro hz
      by_contra hne
      have hp := h.mp hne
      omega
  unfold degree zeroDegree
  rw [Nat.add_eq_zero_iff,Finset.sum_eq_zero_iff]
  simp only [encode_one (hn i),hZ]
  constructor
  · rintro ⟨hOwn,hN⟩
    refine ⟨hN,?_⟩
    cases clique
    · exact Or.inl rfl
    · right
      simp at hOwn
      omega
  · rintro ⟨hN,hC⟩
    refine ⟨?_,hN⟩
    rcases hC with rfl|he
    · rfl
    · simp [he]

omit [DecidableEq ι] in
theorem degree_eq_orig (clique : Bool) (N : Finset ι) (n r : ι→ℕ) (i : ι)
    (hle : ∀ j,r j≤n j) (hi : 0<r i) :
    degree clique N r i = degree clique N n i ↔
      (∀ j∈N,r j=n j) ∧ (clique=false ∨ r i=n i) := by
  have hs : (∑ j∈N,r j)≤(∑ j∈N,n j) := Finset.sum_le_sum (fun j _=>hle j)
  have hcongr (h : ∀ j∈N,r j=n j) : (∑ j∈N,r j)=(∑ j∈N,n j) :=
    Finset.sum_congr rfl h
  unfold degree
  constructor
  · intro h
    have hown : (if clique then r i-1 else 0) ≤ (if clique then n i-1 else 0) := by
      cases clique
      · simp
      · simpa using Nat.sub_le_sub_right (hle i) 1
    refine ⟨?_,?_⟩
    · intro j hj
      by_contra! hne
      have hlt := Finset.sum_lt_sum (fun a (_ : a∈N) => hle a)
        ⟨j,hj,show r j<n j by have := hle j; omega⟩
      omega
    · cases clique
      · exact Or.inl rfl
      · right
        simp at h
        have hn := hle i
        omega
  · rintro ⟨hN,hC⟩
    rw [hcongr hN]
    rcases hC with rfl|hc
    · rfl
    · rw [hc]

omit [DecidableEq ι] in
theorem symbolic_no_removed_neighbor (clique : Bool) (N : Finset ι) (n r : ι→ℕ)
    (i : ι) (hle : ∀ j,r j≤n j) (hi : 0<r i) :
    degree clique N r i = degree clique N n i ↔
      noRemovedNeighbor clique N (fun j=>encode (n j) (r j)) i := by
  rw [degree_eq_orig clique N n r i hle hi]
  simp [noRemovedNeighbor, encode_untouched]

def legalA (clique : Bool) (N : Finset ι) (r : ι→ℕ) (i : ι) : Prop :=
  degree clique N r i=0 ∨ degree clique N r i%2=1

def symbolicA (clique : Bool) (N : Finset ι) (n : ι→ℕ) (s : ι→St) (i : ι) : Prop :=
  zeroDegree clique N n s i ∨ degreeBit clique N n s i=1

theorem actual_symbolic_A (clique : Bool) (N : Finset ι) (n r : ι→ℕ) (i : ι)
    (hn : ∀ j, 0<n j) (hi : 0<r i) :
    legalA clique N r i ↔ symbolicA clique N n (fun j=>encode (n j) (r j)) i := by
  simp only [legalA,symbolicA,symbolic_degree_zero clique N n r i hn hi,
    symbolic_degree_bit clique N n r i hi]

theorem actual_symbolic_B (clique : Bool) (N : Finset ι) (n r : ι→ℕ) (i : ι)
    (hn : ∀ j, 0<n j) (hi : 0<r i) (hle : ∀ j,r j≤n j) :
    (legalA clique N r i ∨ degree clique N r i=degree clique N n i) ↔
      (symbolicA clique N n (fun j=>encode (n j) (r j)) i ∨
        noRemovedNeighbor clique N (fun j=>encode (n j) (r j)) i) := by
  rw [actual_symbolic_A clique N n r i hn hi,
    symbolic_no_removed_neighbor clique N n r i hle hi]

#print axioms sum_parity
#print axioms symbolic_degree_bit
#print axioms symbolic_degree_zero
#print axioms degree_eq_orig
#print axioms symbolic_no_removed_neighbor
#print axioms actual_symbolic_A
#print axioms actual_symbolic_B
end ParityFiveState
