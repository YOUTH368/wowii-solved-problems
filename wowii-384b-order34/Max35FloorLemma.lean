import Max35Numeric
namespace Wowii384b.Marking

private theorem foldl_min_le_mem (l : List ℤ) (x a : ℤ) (h : x∈l) :
    l.foldl min a≤x := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with he | hm
    · subst b
      have hInitial : ∀ (l' : List ℤ) (y : ℤ), l'.foldl min y≤y := by
        intro l'
        induction l' with
        | nil => simp
        | cons c l' ih' =>
          intro y
          exact (ih' (min y c)).trans (min_le_left _ _)
      exact (hInitial l (min a x)).trans (min_le_right _ _)
    · exact ih (min a b) hm

theorem max35_floor_le (r : Max35Case) (m : Caps39) (n : NearMask) (i : ℕ)
    (u v : Fin 3) (x z : Bool) (hu : max35RankStatus r.a i u=true)
    (hv : max35RankStatus r.b i v=true) :
    max35Floor r m n i + max35Price r u v x z ≤
      (max35Score (max35P r) r.k (max35Eff r i (max35Nom m n i) u v x z)
        (max35Known u v x z) (decide (u=2 ∨ v=2)) : ℤ) := by
  apply (le_sub_iff_add_le).mp
  apply foldl_min_le_mem
  apply List.mem_map.mpr
  refine ⟨(u,v,x,z),?_,rfl⟩
  apply List.mem_filter.mpr
  refine ⟨?_,by simp only [hu,hv,Bool.and_self]⟩
  unfold allMax35Tags
  refine List.mem_flatMap.mpr ⟨u,by simp,?_⟩
  refine List.mem_flatMap.mpr ⟨v,by simp,?_⟩
  refine List.mem_flatMap.mpr ⟨x,by cases x <;> simp,?_⟩
  exact List.mem_map.mpr ⟨z,by cases z <;> simp,rfl⟩

#print axioms max35_floor_le
end Wowii384b.Marking

