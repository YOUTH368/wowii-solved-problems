/- SPDX-License-Identifier: MIT -/
import CompositeRadicalRanks

namespace CompositeIsolatedReserve
open Finset

def pairRanks : List ℕ → List (ℕ×ℕ)
  | a::b::xs => (a,b)::pairRanks xs
  | _ => []

theorem pairs_flatten_even (xs : List ℕ) (h : xs.length%2=0) :
    (pairRanks xs).flatMap (fun e=>[e.1,e.2])=xs := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => simp at h
  | cons_cons a b xs ih =>
    simp only [List.length_cons] at h
    simp only [pairRanks,List.flatMap_cons,List.cons_append,List.nil_append]
    rw [ih (by omega)]

theorem pairRanks_adjacent (xs : List ℕ) (e : ℕ×ℕ) (he:e∈pairRanks xs) :
    ∃ pre post, xs=pre++e.1::e.2::post := by
  induction xs using List.twoStepInduction with
  | nil => simp [pairRanks] at he
  | singleton a => simp [pairRanks] at he
  | cons_cons a b xs ih =>
    simp only [pairRanks,List.mem_cons] at he
    rcases he with h|h
    · subst e
      exact ⟨[],xs,rfl⟩
    · obtain ⟨pre,post,he⟩ := ih h
      exact ⟨a::b::pre,post,by rw [he]; rfl⟩

theorem adjacent_gap (k : ℕ) (U : Finset ℕ) (xs : List ℕ) (a b : ℕ)
    (hiso:∀ i∈U,i+1∉U)
    (hmem:∀ i, i∈xs ↔ i∈Finset.Icc 1 k ∧ i∉U)
    (hs:xs.Pairwise (· < ·)) (pre post : List ℕ)
    (hxs:xs=pre++a::b::post) : a<b ∧ b≤a+2 := by
  have ha : a∈xs := by rw [hxs]; simp
  have hb : b∈xs := by rw [hxs]; simp
  have ha' := mem_Icc.mp ((hmem a).mp ha).1
  have hb' := mem_Icc.mp ((hmem b).mp hb).1
  rw [hxs,List.pairwise_append] at hs
  have htail := List.pairwise_cons.mp hs.2.1
  have hab := htail.1 b (by simp)
  refine ⟨hab,?_⟩
  by_contra! hgap
  have hbetween (x : ℕ) (hax : a<x) (hxb : x<b) : x∉xs := by
    rw [hxs]
    intro hx
    rw [List.mem_append,List.mem_cons,List.mem_cons] at hx
    rcases hx with hpre|rfl|rfl|hpost
    · have := hs.2.2 x hpre a (by simp)
      omega
    · omega
    · omega
    · have := (List.pairwise_cons.mp htail.2).1 x hpost
      omega
  have hz1 : a+1∈U := by
    by_contra hnot
    exact hbetween (a+1) (by omega) (by omega)
      ((hmem _).mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hnot⟩)
  have hz2 : a+2∈U := by
    by_contra hnot
    exact hbetween (a+2) (by omega) (by omega)
      ((hmem _).mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hnot⟩)
  exact hiso (a+1) hz1 (by simpa only [Nat.add_assoc] using hz2)

theorem isolated_rank_pairing (k : ℕ) (U : Finset ℕ)
    (hU:U⊆Finset.Icc 1 k) (hiso:∀ i∈U,i+1∉U)
    (heven:(k-U.card)%2=0) :
    ∃ P : List (ℕ×ℕ), (P.flatMap (fun e=>[e.1,e.2])).Nodup ∧
      (∀ i, i∈P.flatMap (fun e=>[e.1,e.2]) ↔ i∈Finset.Icc 1 k ∧ i∉U) ∧
      ∀ e∈P, e.1<e.2 ∧ e.2≤e.1+2 := by
  classical
  let V := Finset.Icc 1 k \ U
  let xs := V.sort
  have hc : xs.length = k-U.card := by
    simp [xs,V,Finset.length_sort,Finset.card_sdiff_of_subset hU]
  have hf := pairs_flatten_even xs (by rwa [hc])
  have hm : ∀ i, i∈xs ↔ i∈Finset.Icc 1 k ∧ i∉U := by
    intro i
    simp [xs,V,Finset.mem_sort]
  have hl : xs.Pairwise (· < ·) := V.sortedLT_sort.pairwise
  refine ⟨pairRanks xs,?_,?_,?_⟩
  · rw [hf]
    exact V.sort_nodup _
  · rw [hf]
    exact hm
  · intro e he
    obtain ⟨pre,post,he⟩ := pairRanks_adjacent xs e he
    exact adjacent_gap k U xs e.1 e.2 hiso hm hl pre post he

theorem pair_folded_coprime (k i j b : ℕ) (hi : 0 < i) (hij : i < j) (hgap : j ≤ i+2) (hb : b ≤ 1) :
    Nat.gcd (4*k+1) (Nat.gcd (2*i-b) (2*j-b))=1 := by
  apply Nat.Coprime.gcd_eq_one
  by_contra h
  obtain ⟨p,hp,hpn,hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have ha := hpg.trans (Nat.gcd_dvd_left (2*i-b) (2*j-b))
  have hb' := hpg.trans (Nat.gcd_dvd_right (2*i-b) (2*j-b))
  have hd := Nat.dvd_sub hb' ha
  have he : (2*j-b)-(2*i-b)=2*(j-i) := by omega
  rw [he,hp.dvd_mul] at hd
  have h2 : p∣2 := by
    rcases hd with hp2|hpj
    · exact hp2
    · have h1 : j-i=1 ∨ j-i=2 := by omega
      rcases h1 with h1|h1
      · rw [h1] at hpj
        exact False.elim (hp.not_dvd_one hpj)
      · rwa [h1] at hpj
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1|h2
  · exact hp.ne_one h1
  · rw [h2] at hpn
    omega

#print axioms pairs_flatten_even
#print axioms pairRanks_adjacent
#print axioms adjacent_gap
#print axioms isolated_rank_pairing
#print axioms pair_folded_coprime
end CompositeIsolatedReserve
