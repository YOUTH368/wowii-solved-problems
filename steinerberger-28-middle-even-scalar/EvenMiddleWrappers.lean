import EvenMiddleMath
import EvenMiddleData
namespace MiddleZ
theorem fast_of_radix_exists (p : List Int) (a b d : Int)
    (h : ∃ cert, radixCheck p cert a b d = true) : checkFast p a b d = true := by
  obtain ⟨cert,hc⟩ := h
  exact radix_implies_checkFast p cert a b d hc
theorem conditional_station_root10 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (700/1000:ℝ) (728/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (860/1000:ℝ), |F t-qev (fTrunc 10) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (700/1000:ℝ) (728/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 10)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (860/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (860/1000:ℝ), F t=0 → t ∈ Set.Ioo (700/1000:ℝ) (728/1000:ℝ)) := by
  exact rootFromExactRationalRow 10 F p10 k10 700 728 860
      (by decide +kernel) (by decide) (by decide) (by decide) poly10
      (fast_of_radix_exists _ _ _ _ left10)
      (fast_of_radix_exists _ _ _ _ mid10)
      (fast_of_radix_exists _ _ _ _ right10) hcont hF hD
#print axioms conditional_station_root10

theorem conditional_station_root12 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (753/1000:ℝ) (781/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (895/1000:ℝ), |F t-qev (fTrunc 12) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (753/1000:ℝ) (781/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 12)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (895/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (895/1000:ℝ), F t=0 → t ∈ Set.Ioo (753/1000:ℝ) (781/1000:ℝ)) := by
  exact rootFromExactRationalRow 12 F p12 k12 753 781 895
      (by decide +kernel) (by decide) (by decide) (by decide) poly12
      (fast_of_radix_exists _ _ _ _ left12)
      (fast_of_radix_exists _ _ _ _ mid12)
      (fast_of_radix_exists _ _ _ _ right12) hcont hF hD
#print axioms conditional_station_root12

theorem conditional_station_root14 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (789/1000:ℝ) (818/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (915/1000:ℝ), |F t-qev (fTrunc 14) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (789/1000:ℝ) (818/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 14)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (915/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (915/1000:ℝ), F t=0 → t ∈ Set.Ioo (789/1000:ℝ) (818/1000:ℝ)) := by
  exact rootFromExactRationalRow 14 F p14 k14 789 818 915
      (by decide +kernel) (by decide) (by decide) (by decide) poly14
      (fast_of_radix_exists _ _ _ _ left14)
      (fast_of_radix_exists _ _ _ _ mid14)
      (fast_of_radix_exists _ _ _ _ right14) hcont hF hD
#print axioms conditional_station_root14

theorem conditional_station_root16 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (815/1000:ℝ) (844/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (930/1000:ℝ), |F t-qev (fTrunc 16) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (815/1000:ℝ) (844/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 16)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (930/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (930/1000:ℝ), F t=0 → t ∈ Set.Ioo (815/1000:ℝ) (844/1000:ℝ)) := by
  exact rootFromExactRationalRow 16 F p16 k16 815 844 930
      (by decide +kernel) (by decide) (by decide) (by decide) poly16
      (fast_of_radix_exists _ _ _ _ left16)
      (fast_of_radix_exists _ _ _ _ mid16)
      (fast_of_radix_exists _ _ _ _ right16) hcont hF hD
#print axioms conditional_station_root16

theorem conditional_station_root18 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (835/1000:ℝ) (864/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (940/1000:ℝ), |F t-qev (fTrunc 18) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (835/1000:ℝ) (864/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 18)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (940/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (940/1000:ℝ), F t=0 → t ∈ Set.Ioo (835/1000:ℝ) (864/1000:ℝ)) := by
  exact rootFromExactRationalRow 18 F p18 k18 835 864 940
      (by decide +kernel) (by decide) (by decide) (by decide) poly18
      (fast_of_radix_exists _ _ _ _ left18)
      (fast_of_radix_exists _ _ _ _ mid18)
      (fast_of_radix_exists _ _ _ _ right18) hcont hF hD
#print axioms conditional_station_root18

theorem conditional_station_root20 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (851/1000:ℝ) (880/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (950/1000:ℝ), |F t-qev (fTrunc 20) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (851/1000:ℝ) (880/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 20)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (950/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (950/1000:ℝ), F t=0 → t ∈ Set.Ioo (851/1000:ℝ) (880/1000:ℝ)) := by
  exact rootFromExactRationalRow 20 F p20 k20 851 880 950
      (by decide +kernel) (by decide) (by decide) (by decide) poly20
      (fast_of_radix_exists _ _ _ _ left20)
      (fast_of_radix_exists _ _ _ _ mid20)
      (fast_of_radix_exists _ _ _ _ right20) hcont hF hD
#print axioms conditional_station_root20

theorem conditional_station_root22 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (864/1000:ℝ) (893/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (960/1000:ℝ), |F t-qev (fTrunc 22) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (864/1000:ℝ) (893/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 22)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (960/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (960/1000:ℝ), F t=0 → t ∈ Set.Ioo (864/1000:ℝ) (893/1000:ℝ)) := by
  exact rootFromExactRationalRow 22 F p22 k22 864 893 960
      (by decide +kernel) (by decide) (by decide) (by decide) poly22
      (fast_of_radix_exists _ _ _ _ left22)
      (fast_of_radix_exists _ _ _ _ mid22)
      (fast_of_radix_exists _ _ _ _ right22) hcont hF hD
#print axioms conditional_station_root22

theorem conditional_station_root24 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (874/1000:ℝ) (903/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (965/1000:ℝ), |F t-qev (fTrunc 24) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (874/1000:ℝ) (903/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 24)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (965/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (965/1000:ℝ), F t=0 → t ∈ Set.Ioo (874/1000:ℝ) (903/1000:ℝ)) := by
  exact rootFromExactRationalRow 24 F p24 k24 874 903 965
      (by decide +kernel) (by decide) (by decide) (by decide) poly24
      (fast_of_radix_exists _ _ _ _ left24)
      (fast_of_radix_exists _ _ _ _ mid24)
      (fast_of_radix_exists _ _ _ _ right24) hcont hF hD
#print axioms conditional_station_root24

theorem conditional_station_root26 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (883/1000:ℝ) (912/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (970/1000:ℝ), |F t-qev (fTrunc 26) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (883/1000:ℝ) (912/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 26)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (970/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (970/1000:ℝ), F t=0 → t ∈ Set.Ioo (883/1000:ℝ) (912/1000:ℝ)) := by
  exact rootFromExactRationalRow 26 F p26 k26 883 912 970
      (by decide +kernel) (by decide) (by decide) (by decide) poly26
      (fast_of_radix_exists _ _ _ _ left26)
      (fast_of_radix_exists _ _ _ _ mid26)
      (fast_of_radix_exists _ _ _ _ right26) hcont hF hD
#print axioms conditional_station_root26

theorem conditional_station_root28 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (891/1000:ℝ) (920/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (975/1000:ℝ), |F t-qev (fTrunc 28) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (891/1000:ℝ) (920/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 28)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (975/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (975/1000:ℝ), F t=0 → t ∈ Set.Ioo (891/1000:ℝ) (920/1000:ℝ)) := by
  exact rootFromExactRationalRow 28 F p28 k28 891 920 975
      (by decide +kernel) (by decide) (by decide) (by decide) poly28
      (fast_of_radix_exists _ _ _ _ left28)
      (fast_of_radix_exists _ _ _ _ mid28)
      (fast_of_radix_exists _ _ _ _ right28) hcont hF hD
#print axioms conditional_station_root28

theorem conditional_station_root30 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (897/1000:ℝ) (926/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (975/1000:ℝ), |F t-qev (fTrunc 30) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (897/1000:ℝ) (926/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 30)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (975/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (975/1000:ℝ), F t=0 → t ∈ Set.Ioo (897/1000:ℝ) (926/1000:ℝ)) := by
  exact rootFromExactRationalRow 30 F p30 k30 897 926 975
      (by decide +kernel) (by decide) (by decide) (by decide) poly30
      (fast_of_radix_exists _ _ _ _ left30)
      (fast_of_radix_exists _ _ _ _ mid30)
      (fast_of_radix_exists _ _ _ _ right30) hcont hF hD
#print axioms conditional_station_root30

theorem conditional_station_root32 (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (903/1000:ℝ) (932/1000:ℝ)))
    (hF : ∀ t ∈ Set.Icc 0 (980/1000:ℝ), |F t-qev (fTrunc 32) t| ≤ 1/1000)
    (hD : ∀ t ∈ Set.Ioo (903/1000:ℝ) (932/1000:ℝ),
        |deriv F t-deriv (qev (fTrunc 32)) t| ≤ 1/1000) :
    (∃! t : ℝ, t ∈ Set.Icc 0 (980/1000:ℝ) ∧ F t=0) ∧
      (∀ t ∈ Set.Icc 0 (980/1000:ℝ), F t=0 → t ∈ Set.Ioo (903/1000:ℝ) (932/1000:ℝ)) := by
  exact rootFromExactRationalRow 32 F p32 k32 903 932 980
      (by decide +kernel) (by decide) (by decide) (by decide) poly32
      (fast_of_radix_exists _ _ _ _ left32)
      (fast_of_radix_exists _ _ _ _ mid32)
      (fast_of_radix_exists _ _ _ _ right32) hcont hF hD
#print axioms conditional_station_root32
end MiddleZ
