/- SPDX-License-Identifier: MIT -/
import LooseLiftAssembly
import LooseTreeConnectivity
namespace LooseLiftBridge
open Finset LooseGadgetLift LooseLiftFamily LooseLiftAssembly
variable {R Q:Type*} [DecidableEq R] [DecidableEq Q]

theorem rows_map (rho:R→Q) (T:G R) :
    rows (rho∘T)=LooseTreeConnectivity.residues rho T := by
  simp [rows,LooseTreeConnectivity.residues,LooseTreeConnectivity.starts,image_image,Function.comp_def]

theorem growth_transfer (rho:R→Q) (q:Q) (P:Finset Q) (L:List (G R))
    (h:Growth q P (L.map fun T=>rho∘T)) :
    LooseTreeConnectivity.Growth rho q P L := by
  induction L generalizing P with
  | nil =>
    change Growth q P [] at h
    cases h
    exact .nil
  | cons T L ih =>
    change Growth q P ((rho∘T)::L.map (fun T=>rho∘T)) at h
    obtain ⟨P0,j,h0,ho,hn,hi,hP⟩:=growth_cons_inv h
    rw [hP,rows_map]
    exact .cons T j (ih P0 h0) ho hn hi

#print axioms growth_transfer
end LooseLiftBridge
