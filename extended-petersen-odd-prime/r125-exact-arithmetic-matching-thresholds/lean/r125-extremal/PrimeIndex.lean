/- SPDX-License-Identifier: MIT -/
import SupportFamily
import PrimeSupportCounts
import TypeGraph
namespace PrimeIndex
open Finset BooleanMeasure
variable (P : Finset ℕ)
def idx : Fin P.card ↪o ℕ := P.orderEmbOfFin rfl
def decode (S : Cube P.card) : Finset ℕ := S.map (idx P).toEmbedding
def encode (A : Finset ℕ) : Cube P.card := univ.filter fun i => idx P i∈A
def familyEncode (T : Finset (Finset ℕ)) : Family P.card := T.image (encode P)
def bias (i : Fin P.card) : ℚ := 1 / (idx P i : ℚ)

theorem idx_univ : decode P univ=P:=map_orderEmbOfFin_univ P rfl

theorem idx_mem (i : Fin P.card) : idx P i∈P := by
  have h : idx P i ∈ decode P univ := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  simpa only [idx_univ] using h

theorem decode_subset (S : Cube P.card) : decode P S⊆P:=by
  have h : decode P S ⊆ decode P univ := map_subset_map.mpr (subset_univ _)
  simpa only [idx_univ] using h

theorem encode_mem {A : Finset ℕ} {i : Fin P.card} : i∈encode P A ↔ idx P i∈A := by simp [encode]

theorem decode_encode {A : Finset ℕ} (hA:A⊆P) : decode P (encode P A)=A := by
  ext a
  simp only [decode,mem_map,encode_mem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hi
  · intro ha
    have h : a∈decode P univ := by simpa only [idx_univ] using hA ha
    obtain ⟨i,_,hi⟩:=mem_map.mp h
    exact ⟨i,hi.symm ▸ ha,hi⟩

theorem encode_decode (S : Cube P.card) : encode P (decode P S)=S := by
  ext i
  simp [encode,decode]

theorem encode_inj {A B : Finset ℕ} (hA:A⊆P) (hB:B⊆P) (he:encode P A=encode P B):A=B:=by
  rw [←decode_encode P hA,←decode_encode P hB,he]

theorem encode_nonempty {A : Finset ℕ} (hA:A⊆P) (hn:A.Nonempty) : (encode P A).Nonempty := by
  by_contra h
  have he:=not_nonempty_iff_eq_empty.mp h
  have hd:=decode_encode P hA
  rw [he] at hd
  exact hn.ne_empty (hd.symm.trans (by simp [decode]))

theorem disjoint_encode {A B : Finset ℕ} (hA:A⊆P) (_hB:B⊆P) :
    Disjoint (encode P A) (encode P B) ↔ Disjoint A B := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro h x hx hy
    have hxp : x∈decode P univ := by simpa only [idx_univ] using hA hx
    obtain ⟨i,_,rfl⟩:=mem_map.mp hxp
    exact h (encode_mem P |>.mpr hx) (encode_mem P |>.mpr hy)
  · intro h i hi hj
    exact h (encode_mem P |>.mp hi) (encode_mem P |>.mp hj)

theorem bias_bound (hp : ∀ p∈P, 3≤p) (i : Fin P.card) :
    0 < bias P i ∧ bias P i < 1/2 := by
  have hi : (3:ℚ)≤ idx P i:=by exact_mod_cast hp _ (idx_mem P i)
  unfold bias
  constructor
  · exact one_div_pos.mpr (by linarith)
  · apply (div_lt_iff₀ (by linarith : 0 < (idx P i:ℚ))).2
    linarith

theorem bias_anti (hp : ∀ p∈P, 3≤p) : StrictAnti (bias P) := by
  intro i j hij
  have h1 : (0:ℚ)< idx P i := by exact_mod_cast (show 0 < idx P i from (lt_of_lt_of_le (by decide : 0 < 3) (hp _ (idx_mem P i))))
  have h2 : (idx P i:ℚ)< idx P j:=by exact_mod_cast (idx P).strictMono hij
  exact one_div_lt_one_div_of_lt h1 h2

#print axioms idx_univ
#print axioms idx_mem
#print axioms decode_subset
#print axioms decode_encode
#print axioms encode_decode
#print axioms encode_inj
#print axioms encode_nonempty
#print axioms disjoint_encode
#print axioms bias_bound
#print axioms bias_anti
end PrimeIndex
