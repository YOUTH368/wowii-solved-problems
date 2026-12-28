/- SPDX-License-Identifier: MIT -/
import FiniteKeyRepresentatives33
import Mathlib.Data.Finset.Fold
import Mathlib.Data.List.Sort

namespace FiniteKeyLocalOrbitCodes33
open FiniteKeyBase33 FiniteKeyRepresentatives33 Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def units : List ℕ := [1,2,4,5,7,8,10,13,14,16]
def choices : List (ℕ × Bool) := units.flatMap (fun u=>[(u,false),(u,true)])
def selected (r : Rep) (p : ℕ×Bool) : List ℕ := (if p.2 then r.right else r.left).map (foldMul p.1)
def listCode (L : List ℕ) : ℕ := L.foldr (fun d a=>(1 <<< (d-1)) ||| a) 0
def setCode (S : Finset ℕ) : ℕ := S.fold (· ||| ·) 0 (fun d=>1 <<< (d-1))

theorem code_eq (L : List ℕ) : listCode L=setCode L.toFinset := by
  induction L with
  | nil => simp [listCode,setCode]
  | cons x L ih =>
    change (1 <<< (x-1)) ||| listCode L = setCode ((x::L).toFinset)
    rw [ih,List.toFinset_cons]
    simp [setCode]

def repCode (r : Rep) : Nat := listCode r.left
def localCodes (r : Rep) : List Nat := choices.map (fun p=>listCode (selected r p))
def localCard (r : Rep) : Nat := (localCodes r).toFinset.card
def minimal (r : Rep) : Bool := (localCodes r).all (fun m=>repCode r≤m)

theorem stats0 : reps0.all minimal=true ∧ (reps0.map localCard).sum=640 := by decide
#print axioms stats0

theorem stats1 : reps1.all minimal=true ∧ (reps1.map localCard).sum=640 := by decide
#print axioms stats1

theorem stats2 : reps2.all minimal=true ∧ (reps2.map localCard).sum=640 := by decide
#print axioms stats2

theorem stats3 : reps3.all minimal=true ∧ (reps3.map localCard).sum=630 := by decide
#print axioms stats3

theorem stats4 : reps4.all minimal=true ∧ (reps4.map localCard).sum=640 := by decide
#print axioms stats4

theorem stats5 : reps5.all minimal=true ∧ (reps5.map localCard).sum=640 := by decide
#print axioms stats5

theorem stats6 : reps6.all minimal=true ∧ (reps6.map localCard).sum=630 := by decide
#print axioms stats6

theorem stats7 : reps7.all minimal=true ∧ (reps7.map localCard).sum=640 := by decide
#print axioms stats7

theorem stats8 : reps8.all minimal=true ∧ (reps8.map localCard).sum=640 := by decide
#print axioms stats8

theorem stats9 : reps9.all minimal=true ∧ (reps9.map localCard).sum=630 := by decide
#print axioms stats9

theorem stats10 : reps10.all minimal=true ∧ (reps10.map localCard).sum=640 := by decide
#print axioms stats10

theorem stats11 : reps11.all minimal=true ∧ (reps11.map localCard).sum=620 := by decide
#print axioms stats11

theorem stats12 : reps12.all minimal=true ∧ (reps12.map localCard).sum=630 := by decide
#print axioms stats12

theorem stats13 : reps13.all minimal=true ∧ (reps13.map localCard).sum=620 := by decide
#print axioms stats13

theorem stats14 : reps14.all minimal=true ∧ (reps14.map localCard).sum=630 := by decide
#print axioms stats14

theorem stats15 : reps15.all minimal=true ∧ (reps15.map localCard).sum=610 := by decide
#print axioms stats15

theorem stats16 : reps16.all minimal=true ∧ (reps16.map localCard).sum=600 := by decide
#print axioms stats16

theorem stats17 : reps17.all minimal=true ∧ (reps17.map localCard).sum=630 := by decide
#print axioms stats17

theorem stats18 : reps18.all minimal=true ∧ (reps18.map localCard).sum=600 := by decide
#print axioms stats18

theorem stats19 : reps19.all minimal=true ∧ (reps19.map localCard).sum=590 := by decide
#print axioms stats19

theorem stats20 : reps20.all minimal=true ∧ (reps20.map localCard).sum=330 := by decide
#print axioms stats20

theorem all_minimal : reps.all minimal=true := by
  simp only [reps,List.all_append,stats0.1,stats1.1,stats2.1,stats3.1,stats4.1,stats5.1,stats6.1,stats7.1,stats8.1,stats9.1,stats10.1,stats11.1,stats12.1,stats13.1,stats14.1,stats15.1,stats16.1,stats17.1,stats18.1,stats19.1,stats20.1]
  decide

theorem total_local_card : (reps.map localCard).sum=12870 := by
  simp only [reps,List.map_append,List.sum_append,stats0.2,stats1.2,stats2.2,stats3.2,stats4.2,stats5.2,stats6.2,stats7.2,stats8.2,stats9.2,stats10.2,stats11.2,stats12.2,stats13.2,stats14.2,stats15.2,stats16.2,stats17.2,stats18.2,stats19.2,stats20.2]

def masks0 : List Nat := [255, 383, 447, 479, 495, 503, 507, 509, 510, 639, 703, 735, 751, 759, 763, 765, 766, 831, 863, 879, 887, 891, 893, 894, 927, 943, 951, 955, 957, 958, 975, 983]
theorem masks_ok0 : reps0.map repCode=masks0 := by decide
def masks1 : List Nat := [987, 989, 990, 999, 1003, 1005, 1006, 1011, 1013, 1014, 1017, 1018, 1020, 1151, 1215, 1247, 1263, 1271, 1275, 1277, 1278, 1343, 1391, 1403, 1406, 1439, 1455, 1463, 1467, 1469, 1470, 1487]
theorem masks_ok1 : reps1.map repCode=masks1 := by decide
def masks2 : List Nat := [1499, 1502, 1511, 1515, 1517, 1518, 1523, 1526, 1529, 1530, 1532, 1599, 1631, 1647, 1655, 1659, 1661, 1662, 1695, 1711, 1719, 1723, 1725, 1726, 1743, 1751, 1755, 1757, 1758, 1767, 1771, 1773]
theorem masks_ok2 : reps2.map repCode=masks2 := by decide
def masks3 : List Nat := [1774, 1779, 1781, 1782, 1785, 1786, 1788, 1823, 1839, 1847, 1851, 1853, 1854, 1871, 1883, 1886, 1895, 1899, 1901, 1902, 1907, 1910, 1913, 1914, 1916, 1935, 1943, 1947, 1949, 1950, 1959, 1963]
theorem masks_ok3 : reps3.map repCode=masks3 := by decide
def masks4 : List Nat := [1965, 1966, 1971, 1973, 1974, 1978, 1980, 1991, 1995, 1997, 1998, 2003, 2006, 2009, 2010, 2012, 2175, 2239, 2271, 2287, 2295, 2299, 2301, 2302, 2367, 2415, 2427, 2430, 2463, 2479, 2487, 2491]
theorem masks_ok4 : reps4.map repCode=masks4 := by decide
def masks5 : List Nat := [2493, 2494, 2511, 2523, 2526, 2535, 2539, 2541, 2542, 2547, 2550, 2553, 2554, 2556, 2623, 2655, 2671, 2679, 2683, 2685, 2686, 2719, 2735, 2743, 2747, 2749, 2750, 2767, 2775, 2779, 2781, 2782]
theorem masks_ok5 : reps5.map repCode=masks5 := by decide
def masks6 : List Nat := [2791, 2795, 2797, 2798, 2803, 2805, 2809, 2810, 2812, 2847, 2863, 2871, 2875, 2877, 2878, 2895, 2907, 2919, 2923, 2925, 2926, 2931, 2934, 2937, 2938, 2940, 2959, 2967, 2971, 2973, 2974, 2983]
theorem masks_ok6 : reps6.map repCode=masks6 := by decide
def masks7 : List Nat := [2987, 2989, 2990, 2995, 2997, 2998, 3001, 3002, 3004, 3015, 3019, 3021, 3022, 3027, 3030, 3033, 3034, 3036, 3135, 3183, 3195, 3198, 3231, 3247, 3255, 3259, 3261, 3262, 3279, 3291, 3294, 3303]
theorem masks_ok7 : reps7.map repCode=masks7 := by decide
def masks8 : List Nat := [3307, 3309, 3310, 3318, 3321, 3322, 3324, 3359, 3375, 3383, 3387, 3389, 3390, 3407, 3419, 3431, 3435, 3437, 3438, 3443, 3446, 3449, 3450, 3452, 3471, 3479, 3483, 3486, 3495, 3499, 3501, 3502]
theorem masks_ok8 : reps8.map repCode=masks8 := by decide
def masks9 : List Nat := [3507, 3509, 3510, 3513, 3514, 3516, 3527, 3531, 3534, 3539, 3542, 3546, 3555, 3557, 3558, 3561, 3562, 3564, 3570, 3572, 3576, 3615, 3631, 3639, 3643, 3645, 3646, 3663, 3675, 3687, 3691, 3693]
theorem masks_ok9 : reps9.map repCode=masks9 := by decide
def masks10 : List Nat := [3694, 3699, 3705, 3706, 3708, 3727, 3735, 3739, 3741, 3742, 3751, 3755, 3757, 3758, 3763, 3765, 3769, 3770, 3772, 3783, 3787, 3789, 3790, 3795, 3801, 3802, 3804, 3811, 3813, 3817, 3818, 3820]
theorem masks_ok10 : reps10.map repCode=masks10 := by decide
def masks11 : List Nat := [3825, 3832, 3855, 3863, 3867, 3869, 3879, 3883, 3885, 3886, 3891, 3893, 3894, 3897, 3898, 3900, 3911, 3915, 3917, 3923, 3929, 3939, 3942, 3945, 3946, 3953, 3954, 3956, 3960, 3975, 3979, 3981]
theorem masks_ok11 : reps11.map repCode=masks11 := by decide
def masks12 : List Nat := [3982, 3987, 3989, 3990, 3993, 3994, 3996, 4003, 4005, 4006, 4009, 4012, 4017, 4018, 4020, 4024, 4350, 4415, 4463, 4475, 4478, 4511, 4542, 4559, 4571, 4574, 4590, 4598, 4602, 4604, 4671, 4719]
theorem masks_ok12 : reps12.map repCode=masks12 := by decide
def masks13 : List Nat := [4731, 4734, 4767, 4798, 4815, 4827, 4830, 4846, 4858, 4860, 4895, 4911, 4919, 4923, 4926, 4943, 4955, 4958, 4971, 4979, 4982, 4985, 4986, 4988, 5007, 5015, 5019, 5022, 5038, 5046, 5050, 5231]
theorem masks_ok13 : reps13.map repCode=masks13 := by decide
def masks14 : List Nat := [5243, 5246, 5279, 5310, 5327, 5339, 5342, 5358, 5370, 5372, 5423, 5435, 5438, 5455, 5467, 5470, 5479, 5483, 5486, 5494, 5497, 5498, 5500, 5519, 5531, 5534, 5550, 5558, 5562, 5575, 5579, 5582]
theorem masks_ok14 : reps14.map repCode=masks14 := by decide
def masks15 : List Nat := [5590, 5594, 5663, 5679, 5687, 5691, 5694, 5711, 5723, 5726, 5739, 5747, 5753, 5754, 5756, 5775, 5787, 5790, 5806, 5818, 5835, 5837, 5838, 5849, 5850, 5852, 5868, 5880, 5903, 5915, 5918, 5927]
theorem masks_ok15 : reps15.map repCode=masks15 := by decide
def masks16 : List Nat := [5931, 5939, 5942, 5946, 5963, 5971, 5974, 5977, 5978, 5980, 6001, 6002, 6004, 6008, 6023, 6027, 6030, 6035, 6038, 6042, 6054, 6066, 6507, 6582, 6603, 6763, 6859, 6951, 6955, 6963, 6966, 6987]
theorem masks_ok16 : reps16.map repCode=masks16 := by decide
def masks17 : List Nat := [6995, 7025, 7026, 7028, 7047, 7051, 7059, 7062, 7078, 7090, 7092, 7478, 7540, 7559, 7574, 7590, 7604, 7943, 7955, 7958, 7988, 8017, 8020, 8048, 8067, 8069, 8070, 8081, 8082, 8084, 8100, 8112]
theorem masks_ok17 : reps17.map repCode=masks17 := by decide
def masks18 : List Nat := [8431, 8446, 8911, 8923, 8941, 8953, 8956, 9342, 9391, 9406, 9423, 9453, 9454, 9468, 9819, 9849, 9852, 9871, 9931, 9933, 9945, 9961, 9976, 10415, 10477, 10678, 10873, 10895, 10907, 10925, 10937, 10957]
theorem masks_ok18 : reps18.map repCode=masks18 := by decide
def masks19 : List Nat := [10969, 10985, 10993, 10996, 11000, 11124, 11143, 11155, 11407, 11437, 11500, 11508, 11636, 11700, 11889, 11892, 11911, 11915, 11923, 11941, 11945, 11953, 11956, 11977, 11985, 12016, 12084, 12144, 12510, 12891, 13003, 13011]
theorem masks_ok19 : reps19.map repCode=masks19 := by decide
def masks20 : List Nat := [13014, 13142, 13172, 13518, 13526, 13654, 13907, 13910, 13913, 13940, 14036, 14742, 14983, 14995, 14998, 15510, 16003, 18281, 21323]
theorem masks_ok20 : reps20.map repCode=masks20 := by decide

def masks : List Nat := masks0 ++ masks1 ++ masks2 ++ masks3 ++ masks4 ++ masks5 ++ masks6 ++ masks7 ++ masks8 ++ masks9 ++ masks10 ++ masks11 ++ masks12 ++ masks13 ++ masks14 ++ masks15 ++ masks16 ++ masks17 ++ masks18 ++ masks19 ++ masks20

theorem masks_exact : reps.map repCode=masks := by
  simp only [reps,masks,List.map_append,masks_ok0,masks_ok1,masks_ok2,masks_ok3,masks_ok4,masks_ok5,masks_ok6,masks_ok7,masks_ok8,masks_ok9,masks_ok10,masks_ok11,masks_ok12,masks_ok13,masks_ok14,masks_ok15,masks_ok16,masks_ok17,masks_ok18,masks_ok19,masks_ok20]

theorem masks_sorted : masks.IsChain (·<·) := by decide

theorem rep_codes_nodup : (reps.map repCode).Nodup := by
  rw [masks_exact]
  exact (List.isChain_iff_pairwise.mp masks_sorted).imp (fun h=>ne_of_lt h)

#print axioms code_eq
#print axioms all_minimal
#print axioms total_local_card
#print axioms rep_codes_nodup
end FiniteKeyLocalOrbitCodes33
