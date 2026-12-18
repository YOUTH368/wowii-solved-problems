import HyperMain
import HyperPaths
import HyperTrades
noncomputable section
namespace PaperExamples
open HyperCycles HyperPadding
abbrev pair : Cycles := ⟨2,fun j => j.val+1⟩

theorem components (b : ℕ) :
    Nat.card (Quotient (connectedSetoid pair b)) = if b < 4 then 4 else if b < 5 then 2 else 1 := by
  rw [count_components]
  simp only [Heavy,pair,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_two]
  norm_num
  split_ifs <;> norm_num; omega

theorem opposite : (graph (n:=pair) (fun _ => false) \ graph (n:=pair) (fun _ => true)).card = 9 := by
  rw [exact_cost]
  unfold cost
  change (∑ j : Fin 2, if false = true then 0 else j.val+1+3) = 9
  norm_num [Fin.sum_univ_two]

theorem distinct_orders (u : ℕ) (x : Bits pair) {t : ℕ} (ht : 0 < t) :
    paddedTrade u x true t ↔ t = 4 ∨ t = 5 ∨ t = 9 := by
  rw [all_cancellation_orders]
  simp only [pair,Fin.sum_univ_two,Fin.forall_fin_two]
  constructor
  · rintro ⟨m,h,he⟩
    obtain ⟨ha,hb⟩ := h trivial
    norm_num at he
    interval_cases m 0 <;> interval_cases m 1 <;> omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨![1,0], by decide⟩
    · exact ⟨![0,1], by decide⟩
    · exact ⟨![1,1], by decide⟩

theorem repeated (u : ℕ) (x : Bits pair) : paddedTrade u x false 8 := by
  rw [all_cancellation_orders]
  simp only [pair,Fin.sum_univ_two]
  exact ⟨![2,0], by norm_num⟩
end PaperExamples

namespace RegsHyperSwitch
theorem table_sum : (∑ v : V, degree pos v) = 321 := by decide +kernel
theorem second_column (v : V) :
    degree Gblue v = [35,30,23,27,37,39,41,46,10,12,14,19][v.val]! :=
  (red_blue_same_degree v).symm.trans (degree_table.2 v)
end RegsHyperSwitch
