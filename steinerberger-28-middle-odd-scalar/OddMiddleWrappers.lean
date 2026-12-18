import OddMiddleData
import OddMiddleMath
namespace MiddleZ.Odd
open Set
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem scalar_root13 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 13) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 13) t = 0 →
      t ∈ Ioo (78659715/100000000) (78659716/100000000) := by
  exact exactScalar_root 13 p13 z13 15211755050625 (78659715:Int) (78659716:Int) 40
    (by decide) (by decide) (by decide) (by decide)
    factor13 norm13 (signRadix_sound _ _ cert13).1 (signRadix_sound _ _ cert13).2 endpoints13.1 endpoints13.2
#print axioms scalar_root13

theorem scalar_root15 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 15) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 15) t = 0 →
      t ∈ Ioo (81731501/100000000) (81731502/100000000) := by
  exact exactScalar_root 15 p15 z15 46043505885152 (81731501:Int) (81731502:Int) 48
    (by decide) (by decide) (by decide) (by decide)
    factor15 norm15 (signRadix_sound _ _ cert15).1 (signRadix_sound _ _ cert15).2 endpoints15.1 endpoints15.2
#print axioms scalar_root15

theorem scalar_root17 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 17) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 17) t = 0 →
      t ∈ Ioo (84021818/100000000) (84021819/100000000) := by
  exact exactScalar_root 17 p17 z17 19690096038305175 (84021818:Int) (84021819:Int) 56
    (by decide) (by decide) (by decide) (by decide)
    factor17 norm17 (signRadix_sound _ _ cert17).1 (signRadix_sound _ _ cert17).2 endpoints17.1 endpoints17.2
#print axioms scalar_root17

theorem scalar_root19 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 19) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 19) t = 0 →
      t ∈ Ioo (85797683/100000000) (85797684/100000000) := by
  exact exactScalar_root 19 p19 z19 967939829358153750 (85797683:Int) (85797684:Int) 64
    (by decide) (by decide) (by decide) (by decide)
    factor19 norm19 (signRadix_sound _ _ cert19).1 (signRadix_sound _ _ cert19).2 endpoints19.1 endpoints19.2
#print axioms scalar_root19

theorem scalar_root21 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 21) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 21) t = 0 →
      t ∈ Ioo (87216046/100000000) (87216047/100000000) := by
  exact exactScalar_root 21 p21 z21 127979394662810986075 (87216046:Int) (87216047:Int) 72
    (by decide) (by decide) (by decide) (by decide)
    factor21 norm21 (signRadix_sound _ _ cert21).1 (signRadix_sound _ _ cert21).2 endpoints21.1 endpoints21.2
#print axioms scalar_root21

theorem scalar_root23 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 23) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 23) t = 0 →
      t ∈ Ioo (88375542/100000000) (88375543/100000000) := by
  exact exactScalar_root 23 p23 z23 589145882520493652715000 (88375542:Int) (88375543:Int) 80
    (by decide) (by decide) (by decide) (by decide)
    factor23 norm23 (signRadix_sound _ _ cert23).1 (signRadix_sound _ _ cert23).2 endpoints23.1 endpoints23.2
#print axioms scalar_root23

theorem scalar_root25 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 25) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 25) t = 0 →
      t ∈ Ioo (89341412/100000000) (89341413/100000000) := by
  exact exactScalar_root 25 p25 z25 15286646766543584872816467 (89341412:Int) (89341413:Int) 88
    (by decide) (by decide) (by decide) (by decide)
    factor25 norm25 (signRadix_sound _ _ cert25).1 (signRadix_sound _ _ cert25).2 endpoints25.1 endpoints25.2
#print axioms scalar_root25

theorem scalar_root27 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 27) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 27) t = 0 →
      t ∈ Ioo (90158587/100000000) (90158588/100000000) := by
  exact exactScalar_root 27 p27 z27 1127170858525438002302220502 (90158587:Int) (90158588:Int) 96
    (by decide) (by decide) (by decide) (by decide)
    factor27 norm27 (signRadix_sound _ _ cert27).1 (signRadix_sound _ _ cert27).2 endpoints27.1 endpoints27.2
#print axioms scalar_root27

theorem scalar_root29 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 29) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 29) t = 0 →
      t ∈ Ioo (90859051/100000000) (90859052/100000000) := by
  exact exactScalar_root 29 p29 z29 1997077393484154969620492475 (90859051:Int) (90859052:Int) 104
    (by decide) (by decide) (by decide) (by decide)
    factor29 norm29 (signRadix_sound _ _ cert29).1 (signRadix_sound _ _ cert29).2 endpoints29.1 endpoints29.2
#print axioms scalar_root29

theorem scalar_root31 :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact 31) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact 31) t = 0 →
      t ∈ Ioo (91466202/100000000) (91466203/100000000) := by
  exact exactScalar_root 31 p31 z31 5450419576881770884446200687232 (91466202:Int) (91466203:Int) 112
    (by decide) (by decide) (by decide) (by decide)
    factor31 norm31 (signRadix_sound _ _ cert31).1 (signRadix_sound _ _ cert31).2 endpoints31.1 endpoints31.2
#print axioms scalar_root31
end MiddleZ.Odd
