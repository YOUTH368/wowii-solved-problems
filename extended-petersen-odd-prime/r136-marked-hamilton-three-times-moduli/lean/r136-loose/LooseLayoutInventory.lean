/- SPDX-License-Identifier: MIT -/
import LooseFullResidues
namespace LooseLayoutInventory
open LooseResidueChain LooseResidueLayout LooseFullResidues
variable {R Q:Type*}

theorem chain_len (e:ℕ→Q) (b:R) (a t:ℕ) : (chain e b a t).length=t := by
  induction t <;> simp [chain, *]

theorem chain_steps (e:ℕ→Q) (b:R) (a t:ℕ) : (chain e b a t).map Prod.snd=List.replicate t b := by
  induction t <;> simp [chain, List.replicate_succ, *]

theorem layout_steps (e:ℕ→Q) (b c:R) (g v:ℕ) (hg:g%2=1) (hv:0<v) (hb:2*v<g) :
    (layout e b c g v).map Prod.snd=List.replicate ((g-3)/2) b++[c] := by
  have ht:(g-1-2*v)/2+((v-1)/2)+((v-1)/2)+(if v%2=0 then 1 else 0)=(g-3)/2:=by
    split <;> omega
  by_cases hp:v%2=0
  · simp only [layout,List.map_append,chain_steps,seed,hp,if_true,List.map_cons,List.map_nil]
    have he : [b,c]=List.replicate 1 b++[c]:=rfl
    rw [he,←List.append_assoc,←List.replicate_add,←List.append_assoc,←List.replicate_add,←List.append_assoc,←List.replicate_add]
    congr 2
    simp only [hp,if_true] at ht
    omega
  · simp only [layout,List.map_append,chain_steps,seed,hp,if_false,List.map_cons,List.map_nil]
    rw [←List.append_assoc,←List.replicate_add,←List.append_assoc,←List.replicate_add]
    congr 2
    simp only [hp,if_false,add_zero] at ht
    omega

#print axioms layout_steps
end LooseLayoutInventory
