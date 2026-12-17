import H32NumericLemmas

namespace Wowii384b.Marking

private theorem h32_foldl_min_le_mem (l : List ℤ) (x a : ℤ) (h : x∈l) :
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

theorem h32_floor_le (r : H31Case) (m : Caps39) (n : H32Near) (pair : Bool) (i : ℕ)
    (u v x : Fin 3) (y z : Bool) (h : h32ValidTag r pair i (u,v,x,y,z)=true) :
    h32Floor r m n pair i + h32Price r u v x y z ≤
      (h32Score (h32P r) r.k (h32Eff r i (h32Nom m n i) u v x y z)
        (h32Known u v x y z) (decide (u=2 ∨ v=2)) : ℤ) := by
  apply (le_sub_iff_add_le).mp
  apply h32_foldl_min_le_mem
  apply List.mem_map.mpr
  refine ⟨(u,v,x,y,z),?_,rfl⟩
  apply List.mem_filter.mpr
  refine ⟨?_,h⟩
  unfold h32Tags
  refine List.mem_flatMap.mpr ⟨u,by simp,?_⟩
  refine List.mem_flatMap.mpr ⟨v,by simp,?_⟩
  refine List.mem_flatMap.mpr ⟨x,by simp,?_⟩
  refine List.mem_flatMap.mpr ⟨y,by cases y <;> simp,?_⟩
  exact List.mem_map.mpr ⟨z,by cases z <;> simp,rfl⟩

#print axioms h32_floor_le
end Wowii384b.Marking

