import RegsHyperSwitch
namespace RegsHyperSwitch
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem positive_counts : pos.card = 107 ∧ ∀ v : V,
    degree pos v = [34,29,22,26,36,38,40,45,9,11,13,18][v.val]! := by decide +kernel

theorem degree_table : Gred.card = 111 ∧ ∀ v : V,
    degree Gred v = [35,30,23,27,37,39,41,46,10,12,14,19][v.val]! := by decide +kernel
theorem small_costs :
    (4+5 : ℕ) = 9 ∧ 2^2 = (4 : ℕ) ∧ 2^1 = (2 : ℕ) ∧ 2^0 = (1 : ℕ) := by decide
end RegsHyperSwitch
