import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
namespace Stein28Even

def hornerEval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c::cs, t => (c:ℝ) + t*hornerEval cs t

def lowerStep (a b l c : ℚ) : ℚ :=
  c + (if 0 ≤ l then a*l else b*l)

def hornerLower (a b : ℚ) (cs : List ℚ) : ℚ :=
  cs.reverse.foldl (lowerStep a b) 0

theorem lower_sound (a b : ℚ) (ha : 0 ≤ a) (t : ℝ)
    (ht : t ∈ Set.Icc (a:ℝ) (b:ℝ)) (cs : List ℚ) :
    (hornerLower a b cs : ℝ) ≤ hornerEval cs t := by
  induction cs with
  | nil => simp [hornerLower,hornerEval]
  | cons c cs ih =>
    let l : ℚ := hornerLower a b cs
    let v : ℝ := hornerEval cs t
    have hL : (l:ℝ) ≤ v := ih
    have hat : 0 ≤ t := (by exact_mod_cast ha : (0:ℝ) ≤ a).trans ht.1
    have he : hornerLower a b (c::cs) = lowerStep a b l c := by
      simp [hornerLower,l]
    rw [he,hornerEval,lowerStep]
    by_cases hl : 0 ≤ l
    · rw [if_pos hl]
      push_cast
      exact add_le_add_right ((mul_le_mul_of_nonneg_right ht.1 (by exact_mod_cast hl)).trans
        (mul_le_mul_of_nonneg_left hL hat)) _
    · rw [if_neg hl]
      push_cast
      exact add_le_add_right ((mul_le_mul_of_nonpos_right ht.2 (by exact_mod_cast le_of_not_ge hl)).trans
        (mul_le_mul_of_nonneg_left hL hat)) _

def meshCert (cs : List ℚ) (lo hi margin : ℚ) : ℕ → Bool
  | 0 => decide (margin < hornerLower lo hi cs)
  | d+1 =>
    if margin < hornerLower lo hi cs then true else
      meshCert cs lo ((lo+hi)/2) margin d && meshCert cs ((lo+hi)/2) hi margin d

theorem meshCert_sound (d : ℕ) (cs : List ℚ) (a b e : ℚ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : meshCert cs a b e d = true)
    (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) (b:ℝ)) :
    (e:ℝ) < hornerEval cs t := by
  induction d generalizing a b with
  | zero =>
    have hh : e < hornerLower a b cs := of_decide_eq_true hc
    exact (show (e:ℝ) < (hornerLower a b cs : ℝ) by exact_mod_cast hh).trans_le
      (lower_sound a b ha t ht cs)
  | succ d ih =>
    by_cases hh : e < hornerLower a b cs
    · exact (show (e:ℝ) < (hornerLower a b cs : ℝ) by exact_mod_cast hh).trans_le
        (lower_sound a b ha t ht cs)
    · rw [meshCert, if_neg hh, Bool.and_eq_true] at hc
      have hL : a ≤ (a+b)/2 := by linarith
      have hR : (a+b)/2 ≤ b := by linarith
      by_cases h : t ≤ (↑((a+b)/2:ℚ):ℝ)
      · exact ih a ((a+b)/2) ha hL hc.1 ⟨ht.1,h⟩
      · exact ih ((a+b)/2) b (ha.trans hL) hR hc.2 ⟨(le_of_not_ge h),ht.2⟩

def sixF : List ℚ := [((-3267979793345022262985117715521666532243373461):ℚ)/8741892117824004271482001562878157710344323072, ((0):ℚ)/1, ((75707093110696575695961):ℚ)/33056565380087516495872, ((0):ℚ)/1, ((-2361929388358733868232125):ℚ)/1057810092162800527867904, ((0):ℚ)/1, ((317751316063307624279287629):ℚ)/29618682580558414780301312, ((-161162745964162406598876469160773526223245398125):ℚ)/4370946058912002135741000781439078855172161536, ((4351146319234459532057220675):ℚ)/135399691796838467567091712, ((0):ℚ)/1, ((-4024388757115225745521675353):ℚ)/541598767187353870268366848, ((0):ℚ)/1, ((-102052654756567105395678244641):ℚ)/34662321099990647697175478272, ((177915697960908241577044551245993454701247606675):ℚ)/4370946058912002135741000781439078855172161536, ((-65379396545954988583243532857119):ℚ)/970544990799738135520913391616, ((708578816714443918343475):ℚ)/18889465931478580854784, ((-20799047849959130241834447592887):ℚ)/8873554201597605810476922437632, ((-5432437594810736707299975):ℚ)/1057810092162800527867904, ((-56796204862431706430472252703005):ℚ)/5070602400912917605986812821504, ((247766392911150556780768425):ℚ)/8462480737302404222943232, ((-7811019792111215336526245261424858100407382035):ℚ)/312210432779428723981500055817077061083725824, ((8433268883596406701484591625):ℚ)/947797842577869272969641984, ((55745684683968770181817528276017):ℚ)/4543259751217974174964184288067584, ((-2909188428490601914078860525):ℚ)/4332790137498830962146934784, ((-7760214261849342848204271768471):ℚ)/20769187434139310514121985316880384, ((960124296648071509355408625):ℚ)/34662321099990647697175478272, ((274589747248883604613572505653):ℚ)/83076749736557242056487941267521536, ((333268236794693456260881075):ℚ)/277298568799925181577403826176, ((-396143305889532407515553008943007):ℚ)/521057374347687022178292367629895073792, ((1343701629429490483818676425):ℚ)/8873554201597605810476922437632, ((-184542462175421636205330463424433):ℚ)/297747071055821155530452781502797185024, ((4269187370704524608019436875):ℚ)/141976867225561692967630759002112, ((-12687057006529060416699037991429523):ℚ)/38111625095145107907897956032358039683072, ((8919353951862515229468215475):ℚ)/1135814937804493543741046072016896, ((-181275680285967604965629256189482913):ℚ)/1067125502664063021421142768906025111126016, ((157421885201242242748057019025):ℚ)/63605636517051638449498580032946176, ((-427843331624371995590172686418653793):ℚ)/4878288012178573812210938372141829079433216, ((130284733678712469563338613475):ℚ)/145384312038975173598853897218162688, ((-908743189345752884709074811258237561):ℚ)/19513152048714295248843753488567316317732864, ((480199376421539451983223498825):ℚ)/1329227995784915872903807060280344576, ((-2277462301381753013524325305564563363):ℚ)/89202980794122492566142873090593446023921664, ((82696035923446240409646905238375):ℚ)/521057374347687022178292367629895073792, ((-54005627544917155836725792452185909):ℚ)/4268502010656252085684571075624100444504064, ((44555148548197586426021499996975):ℚ)/595494142111642311060905563005594370048, ((-40152808016689051662561908974971963):ℚ)/5575186299632655785383929568162090376495104, ((1426119274655953053215021035719525):ℚ)/38111625095145107907897956032358039683072, ((-1312194768209514591958865155420412001):ℚ)/312210432779428723981500055817077061083725824, ((11999941602720516417722886613940625):ℚ)/609786001522321726526367296517728634929152, ((-11543002012060389):ℚ)/1851167661284900923768832, ((369047043276114268051201829631292875):ℚ)/34148016085250016685476568604992803556032512, ((-5707652868843003):ℚ)/1057810092162800527867904, ((34362401198084076237801130577221875):ℚ)/5575186299632655785383929568162090376495104, ((-58262748940588077):ℚ)/16924961474604808445886464, ((2268980283633244457102762907247734375):ℚ)/624420865558857447963000111634154122167451648, ((-234508735742282739):ℚ)/270799383593676935134183424, ((153182472778897113410495287878954375):ℚ)/34148016085250016685476568604992803556032512, ((3417557941964802681):ℚ)/30329530962491816735028543488, ((113604226223583983629793156082478125):ℚ)/39026304097428590497687506977134632635465728, ((-147293043637757337):ℚ)/8665580274997661924293869568, ((1206180523643443860973716900667006875):ℚ)/624420865558857447963000111634154122167451648, ((1057658113581550911):ℚ)/1109194275199700726309615304704, ((0):ℚ)/1, ((3286088021052907191):ℚ)/62114879411183240673338457063424, ((0):ℚ)/1, ((4734186964446996639):ℚ)/567907468902246771870523036008448, ((0):ℚ)/1, ((4603961244849923025):ℚ)/2271629875608987087482092144033792, ((0):ℚ)/1, ((3275403814814752125):ℚ)/5192296858534827628530496329220096, ((0):ℚ)/1, ((3739261224373462490445):ℚ)/16283042948365219443071636488434221056, ((0):ℚ)/1, ((3457835262850721789025):ℚ)/37218383881977644441306597687849648128, ((0):ℚ)/1, ((6027258162279096583425):ℚ)/148873535527910577765226390751398592512, ((0):ℚ)/1, ((620901870916074835039875):ℚ)/33347671958251969419410711528313284722688, ((0):ℚ)/1, ((339571445824352789475525):ℚ)/38111625095145107907897956032358039683072, ((0):ℚ)/1, ((2677114180740646584955125):ℚ)/609786001522321726526367296517728634929152, ((0):ℚ)/1, ((84172268073640931677125):ℚ)/38111625095145107907897956032358039683072, ((0):ℚ)/1, ((307516767417113408417878875):ℚ)/273184128682000133483812548839942428448260096, ((0):ℚ)/1, ((360134466173947352944569375):ℚ)/624420865558857447963000111634154122167451648, ((0):ℚ)/1, ((44865894714269669139375):ℚ)/152446500380580431631591824129432158732288, ((0):ℚ)/1, ((21609258025142003315625):ℚ)/174224571863520493293247799005065324265472, ((0):ℚ)/1, ((7112452395736086673910625):ℚ)/178405961588244985132285746181186892047843328]

def derivCoeffs (p : List ℚ) : List ℚ :=
  (p.drop 1).zipIdx |>.map fun (c,i) => c*((i:ℚ)+1)

def pAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::pAdd p q

def pScale (p : List ℚ) (c : ℚ) := p.map fun x => c*x

def pMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c::p, q => pAdd (pScale q c) (0::pMul p q)

def mono6 (n : ℕ) (x : ℚ) : List ℚ := List.replicate n 0 ++ [x]

def coeff6 : ℕ → ℚ
  | 0 => 1
  | j+1 => coeff6 j * ((2*(j:ℚ)-1)*(2*(j:ℚ)-5)/((12+4*(j:ℚ))*((j:ℚ)+1)))

def wTerm6 (j : ℕ) : List ℚ :=
  let q := coeff6 j * (72/(6+2*(j:ℚ)))
  let k := 7-2*(j:ℚ)
  pAdd (mono6 0 (q/13))
    (pAdd (mono6 (6+2*j) (-q/k)) (mono6 13 (q/k-q/13)))

def wTrunc6 : List ℚ := (List.range 21).foldl (fun acc j => pAdd acc (wTerm6 j)) [0]

def nTrunc6 : List ℚ :=
  let u := pAdd [1] (mono6 6 (-1))
  let v := pAdd [1] (mono6 8 (-1))
  pAdd (pScale (pMul v (pMul u (pMul u u))) (3/2)) (pScale (pMul wTrunc6 wTrunc6) (-1))

def fTrunc6 : List ℚ :=
  let u := pAdd [1] (mono6 6 (-1))
  pAdd (pMul u ((derivCoeffs nTrunc6).drop 5)) (pScale nTrunc6 26)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem six_polynomial_arithmetic :
    fTrunc6.take 93 = sixF ∧ (fTrunc6.drop 93).all (fun c => c == 0) = true ∧
      ((derivCoeffs nTrunc6).take 5).all (fun c => c == 0) = true := by
  decide +kernel

#print axioms six_polynomial_arithmetic

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem six_horner_certificate :
    meshCert (sixF.map (fun c => -c)) 0 (43/100) (1/100) 4 = true ∧
    meshCert (derivCoeffs sixF) (43/100) (47/100) 1 1 = true ∧
    meshCert sixF (47/100) (3/4) (1/100) 5 = true := by
  decide +kernel

theorem hornerEval_neg (cs : List ℚ) (t : ℝ) :
    hornerEval (cs.map (fun c => -c)) t = -hornerEval cs t := by
  induction cs with
  | nil => simp [hornerEval]
  | cons c cs ih =>
    simp only [List.map_cons, hornerEval, ih, Rat.cast_neg]
    ring

/-- The paper's three numerical inequalities transfer with the actual error
bounds. No assumption is made here that a concrete geometric F has these errors. -/
theorem six_unique_stationarity_window (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (43/100) (47/100)))
    (hF : ∀ t ∈ Set.Icc 0 (3/4), |F t - hornerEval sixF t| ≤ 1/1000)
    (hF' : ∀ t ∈ Set.Ioo (43/100) (47/100),
      |deriv F t - hornerEval (derivCoeffs sixF) t| ≤ 1/1000)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 (3/4)) (hy : y ∈ Set.Icc 0 (3/4))
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  have hL (t : ℝ) (ht : t ∈ Set.Icc 0 (43/100)) : F t < 0 := by
    have hh := meshCert_sound 4 _ 0 (43/100) (1/100) (by norm_num) (by norm_num)
      six_horner_certificate.1 t (by simpa using ht)
    rw [hornerEval_neg] at hh
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨ht.1,ht.2.trans (by norm_num)⟩)).2
    linarith
  have hR (t : ℝ) (ht : t ∈ Set.Icc (47/100) (3/4)) : 0 < F t := by
    have hh := meshCert_sound 5 _ (47/100) (3/4) (1/100) (by norm_num) (by norm_num)
      six_horner_certificate.2.2 t (by simpa using ht)
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨(by norm_num : (0:ℝ) ≤ 47/100).trans ht.1,ht.2⟩)).1
    linarith
  have hM : StrictMonoOn F (Set.Icc (43/100) (47/100)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro t ht
    have hh := meshCert_sound 1 _ (43/100) (47/100) 1 (by norm_num) (by norm_num)
      six_horner_certificate.2.1 t (by simpa using (Set.Ioo_subset_Icc_self ht))
    push_cast at hh
    have h := (abs_le.mp (hF' t ht)).1
    linarith
  have locate (t : ℝ) (ht : t ∈ Set.Icc 0 (3/4)) (hFt : F t = 0) :
      t ∈ Set.Icc (43/100) (47/100) := by
    constructor
    · by_contra hh
      linarith [hL t ⟨ht.1,(lt_of_not_ge hh).le⟩]
    · by_contra hh
      linarith [hR t ⟨(lt_of_not_ge hh).le,ht.2⟩]
  exact hM.injOn (locate x hx hFx) (locate y hy hFy) (hFx.trans hFy.symm)

noncomputable def sixCutNum : ℝ :=
  (1-(4096/(945*Real.pi))^2/2)*(3/2)*(1-(3/4)^8)

noncomputable def sixCutDen : ℝ := (1-(3/4)^6)^4

theorem six_cutoff_numeric :
    (3/2:ℝ)-(131072/(35035*Real.pi))^2 < 819/10000 ∧
    (845/10000:ℝ)^3*sixCutDen < sixCutNum^3 := by
  have hp0 : (314159/100000:ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    linarith
  have hp1 : Real.pi < (314160/100000:ℝ) := by
    have h := Real.pi_lt_d6
    linarith
  have hn1 : (0:ℝ) ≤ 131072 / (35035 * (314160/100000)) := by norm_num
  have hm : (131072:ℝ)/(35035*(314160/100000)) ≤ 131072/(35035*Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hp1.le (by norm_num))
  have hm2 := pow_le_pow_left₀ hn1 hm 2
  have hb : (3/2:ℝ)-(131072/(35035*(314160/100000)))^2 < 819/10000 := by norm_num
  refine ⟨by linarith, ?_⟩
  let B : ℝ := (1-(4096/(945*(314159/100000)))^2/2)*(3/2)*(1-(3/4)^8)
  have hB : 0 ≤ B := by norm_num [B]
  have hs : (4096:ℝ)/(945*Real.pi) ≤ 4096/(945*(314159/100000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left hp0.le (by norm_num))
  have hs2 := pow_le_pow_left₀ (by positivity : 0 ≤ (4096:ℝ)/(945*Real.pi)) hs 2
  have hBN : B ≤ sixCutNum := by
    unfold B sixCutNum
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (by norm_num)) (by norm_num)
  have hrat : (845/10000:ℝ)^3*sixCutDen < B^3 := by norm_num [sixCutDen,B]
  exact hrat.trans_le (pow_le_pow_left₀ hB hBN 3)

/-- End-to-end numerical implications for dimension six, conditional on the
geometric cutoff, approximation and stationary-point hypotheses stated below. -/
theorem six_candidate_unique (V F : ℝ → ℝ)
    (hball : V 0 ≤ (3/2:ℝ)-(131072/(35035*Real.pi))^2)
    (hcut : ∀ t ∈ Set.Ico (3/4) 1, sixCutNum^3 ≤ (V t)^3*sixCutDen)
    (hV : ∀ t ∈ Set.Ico 0 1, 0 ≤ V t)
    (hstation : ∀ t ∈ Set.Ioo 0 (3/4), (∀ s ∈ Set.Ico 0 1, V t ≤ V s) → F t = 0)
    (hcont : ContinuousOn F (Set.Icc (43/100) (47/100)))
    (hF : ∀ t ∈ Set.Icc 0 (3/4), |F t - hornerEval sixF t| ≤ 1/1000)
    (hF' : ∀ t ∈ Set.Ioo (43/100) (47/100),
      |deriv F t - hornerEval (derivCoeffs sixF) t| ≤ 1/1000)
    {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (hxmin : ∀ s ∈ Set.Ico 0 1, V x ≤ V s) (hymin : ∀ s ∈ Set.Ico 0 1, V y ≤ V s) :
    x = y := by
  have restrict (t : ℝ) (ht : t ∈ Set.Ioo 0 1)
      (hm : ∀ s ∈ Set.Ico 0 1, V t ≤ V s) : t ∈ Set.Ioo 0 (3/4) := by
    refine ⟨ht.1, ?_⟩
    by_contra h
    have hc := hcut t ⟨le_of_not_gt h, ht.2⟩
    have hh : V t ≤ 819/10000 :=
      ((hm 0 (by norm_num)).trans hball).trans six_cutoff_numeric.1.le
    have hp := pow_le_pow_left₀ (hV t ⟨ht.1.le,ht.2⟩)
      (hh.trans (by norm_num : (819/10000:ℝ) ≤ 845/10000)) 3
    have htlt := (hc.trans (mul_le_mul_of_nonneg_right hp
      (by norm_num [sixCutDen] : 0 ≤ sixCutDen))).trans_lt six_cutoff_numeric.2
    exact (lt_irrefl _) htlt
  have hx' := restrict x hx hxmin
  have hy' := restrict y hy hymin
  exact six_unique_stationarity_window F hcont hF hF' (Set.Ioo_subset_Icc_self hx')
    (Set.Ioo_subset_Icc_self hy') (hstation x hx' hxmin) (hstation y hy' hymin)

#print axioms six_candidate_unique

#print axioms six_unique_stationarity_window

#print axioms six_horner_certificate

#print axioms meshCert_sound
end Stein28Even
