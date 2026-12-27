/- SPDX-License-Identifier: MIT -/
import DirectedEuler
namespace AssignmentPrices
open DirectedEuler
variable {V E : Type}

def walkWeight (w : E→Int) (xs : List E) : Int := (xs.map w).sum

theorem walkWeight_append (w : E→Int) (xs ys : List E) :
    walkWeight w (xs++ys)=walkWeight w xs+walkWeight w ys := by
  simp [walkWeight,List.sum_append]

theorem target_visited {src dst : E→V} {s t : V} {xs : List E}
    (h : Walk src dst s t xs) : t∈visited dst s xs := by
  induction h with
  | nil v => simp [visited]
  | cons e ht ih=> exact List.mem_cons_of_mem _ ih

theorem visited_append (dst : E→V) (s : V) (xs ys : List E) :
    visited dst s (xs++ys)=visited dst s xs++ys.map dst := by
  simp [visited]

theorem visited_suffix_nodup {src dst : E→V} {s t : V} {xs ys : List E}
    (h : Walk src dst s t xs) (hn : (visited dst s (xs++ys)).Nodup) :
    (visited dst t ys).Nodup := by
  rw [visited_append] at hn
  obtain ⟨_,hy,hxy⟩ := List.nodup_append.mp hn
  apply List.nodup_cons.mpr
  refine ⟨fun he=>hxy t (target_visited h) t he rfl,hy⟩

/-- Any permitted walk can be reduced to one visiting distinct vertices,
without increasing cost, if all permitted closed walks are nonnegative.
The remaining edge list is an actual sublist of the original. -/
theorem reduce_walk {src dst : E→V} (w : E→Int) (allowed : List E)
    (hnc : ∀ x es, Walk src dst x x es → es⊆allowed → 0≤walkWeight w es)
    {s t : V} {es : List E} (hw : Walk src dst s t es) (ha : es⊆allowed) :
    ∃ ys, Walk src dst s t ys ∧ ys.Sublist es ∧
      (visited dst s ys).Nodup ∧ walkWeight w ys≤walkWeight w es := by
  classical
  induction hw with
  | nil s => exact ⟨[],.nil _,List.Sublist.refl _,by simp [visited],Int.le_refl _⟩
  | cons e hp ih =>
    obtain ⟨ys,hy,hsub,hnod,hcost⟩ := ih (fun _ h=>ha (List.mem_cons_of_mem _ h))
    by_cases hm : src e∈visited dst (dst e) ys
    · obtain ⟨pre,post,he,hpre,hpost⟩ := hy.split hm
      have hcycle : Walk src dst (src e) (src e) (e::pre) := .cons e hpre
      have hcsub : e::pre⊆allowed := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact ha List.mem_cons_self
        · exact ha (List.mem_cons_of_mem _ (hsub.subset (he ▸ List.mem_append_left post hf)))
      have hc := hnc _ _ hcycle hcsub
      have hpostsub : post.Sublist ys := by rw [he]; exact List.sublist_append_right _ _
      have hnd' : (visited dst (src e) post).Nodup := by
        rw [he] at hnod
        exact visited_suffix_nodup hpre hnod
      refine ⟨post,hpost,hpostsub.trans (hsub.trans (List.sublist_cons_self ..)),hnd',?_⟩
      rw [he,walkWeight_append] at hcost
      simp only [walkWeight,List.map_cons,List.sum_cons] at hc ⊢ hcost
      omega
    · refine ⟨e::ys,.cons e hy,.cons_cons _ hsub,?_,?_⟩
      · exact List.nodup_cons.mpr ⟨hm,hnod⟩
      · simp only [walkWeight,List.map_cons,List.sum_cons] at hcost ⊢
        omega

#print axioms walkWeight_append
#print axioms target_visited
#print axioms visited_suffix_nodup
#print axioms reduce_walk
end AssignmentPrices
