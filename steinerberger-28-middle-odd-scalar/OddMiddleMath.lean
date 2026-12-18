import OddMiddleRaw
import EvenMiddleMath
namespace MiddleZ.Odd
open Set
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem ev_append (p q : List Int) (x : ℝ) :
    ev (p++q) x = ev p x+x^p.length*ev q x := by
  induction p with
  | nil => simp [ev]
  | cons c cs ih => simp only [List.cons_append,List.length_cons,ev,ih,pow_succ]; ring

theorem ev_zero (p : List Int) (x : ℝ) (h : p.all (· == 0) = true) : ev p x = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hc : c = 0 := by simpa using h.1
    simp [ev,hc,ih h.2]

theorem pos_mono (p : List Int) (h : p.all (fun c => decide (0<c)) = true) :
    MonotoneOn (ev p) (Ioi 0) := by
  induction p with
  | nil => intro x hx y hy hxy; simp [ev]
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    intro x hx y hy hxy
    have h0 : 0 ≤ ev cs x := ev_nonneg cs x hx.le (by
      apply List.all_eq_true.mpr
      intro b hb
      exact decide_eq_true (le_of_lt (of_decide_eq_true (List.all_eq_true.mp h.2 b hb))))
    have hh := ih h.2 hx hy hxy
    exact add_le_add_right (mul_le_mul hxy hh h0 hy.le) _

noncomputable def negNorm (p : List Int) (x : ℝ) : ℝ := ev p x / x^p.length

theorem negNorm_cons (c : Int) (cs : List Int) {x : ℝ} (hx : 0 < x) :
    negNorm (c::cs) x = (c:ℝ)/x^(cs.length+1) + negNorm cs x := by
  simp only [negNorm, ev, List.length_cons,add_div,pow_succ]
  congr 1
  field_simp

theorem neg_mono (p : List Int) (h : p.all (fun c => decide (c<0)) = true) :
    MonotoneOn (negNorm p) (Ioi 0) := by
  induction p with
  | nil => intro x hx y hy hxy; simp [negNorm,ev]
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    intro x hx y hy hxy
    rw [negNorm_cons c cs hx,negNorm_cons c cs hy]
    apply add_le_add _ (ih h.2 hx hy hxy)
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left
      (inv_anti₀ (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy _))
      (Int.cast_nonpos.mpr h.1.le)

theorem neg_strict (p : List Int) (hp : p ≠ []) (h : p.all (fun c => decide (c<0)) = true) :
    StrictMonoOn (negNorm p) (Ioi 0) := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons c cs =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    intro x hx y hy hxy
    rw [negNorm_cons c cs hx,negNorm_cons c cs hy]
    apply add_lt_add_of_lt_of_le _ (neg_mono cs h.2 hx hy hxy.le)
    simp only [div_eq_mul_inv]
    exact mul_lt_mul_of_neg_left
      (inv_strictAnti₀ (pow_pos hx _) (pow_lt_pow_left₀ hxy hx.le (Nat.succ_ne_zero _)))
      (Int.cast_lt_zero.mpr h.1)

theorem oneChange_unique (p : List Int) (n : Nat) (h : splitSign p n = true)
    {x y : ℝ} (hx : 0<x) (hy : 0<y) (hX : ev p x = 0) (hY : ev p y = 0) : x = y := by
  simp only [splitSign,Bool.and_eq_true,decide_eq_true_eq] at h
  let m := p.take n
  let k := p.drop n
  have hm : m ≠ [] := by
    intro hc
    have hh := congrArg List.length hc
    simp only [m,List.length_take,List.length_nil] at hh
    omega
  have hsum : StrictMonoOn (fun z => negNorm m z + ev k z) (Ioi 0) := by
    intro a ha b hb hab
    exact add_lt_add_of_lt_of_le (neg_strict m hm h.1.1.1 ha hb hab) (pos_mono k h.1.1.2 ha hb hab.le)
  have he (z : ℝ) (hz : 0 < z) (hZ : ev p z = 0) : negNorm m z + ev k z = 0 := by
    rw [←List.take_append_drop n p,ev_append] at hZ
    change ev m z + z^m.length * ev k z = 0 at hZ
    have hh : z^m.length ≠ 0 := pow_ne_zero _ hz.ne'
    unfold negNorm
    apply (mul_left_cancel₀ hh)
    rw [mul_zero,mul_add]
    convert hZ using 1
    field_simp
  exact hsum.injOn hx hy ((he x hx hX).trans (he y hy hY).symm)

theorem mob_root_unique (p : List Int) (n : Nat)
    (h : splitSign ((mob p).take p.length) n = true)
    (hpad : ((mob p).drop p.length).all (· == 0) = true)
    {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hX : ev p x = 0) (hY : ev p y = 0) :
    x = y := by
  have ht (u : ℝ) (hu : u ∈ Ioo 0 1) : 0 < u/(1-u) := div_pos hu.1 (sub_pos.mpr hu.2)
  have hback (u : ℝ) (hu : u ∈ Ioo 0 1) : u/(1-u)/(1+u/(1-u))=u := by
    have hn : 1-u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have hq : 1+u/(1-u) ≠ 0 := (add_pos (by norm_num) (ht u hu)).ne'
    field_simp
    ring
  have mkZ (u : ℝ) (hu : u ∈ Ioo 0 1) (hU : ev p u = 0) :
      ev ((mob p).take p.length) (u/(1-u)) = 0 := by
    let z := u/(1-u)
    have hz : 0 < z := ht u hu
    have H := (homFast_sound p 0 1 1 (by decide) z hz.le).1
    simp only [Int.cast_zero,Int.cast_one,one_mul,zero_add] at H
    change (1+z)*ev (mob p) z = _ at H
    rw [hback u hu,hU,mul_zero] at H
    have HH := (mul_eq_zero.mp H).resolve_left (by positivity)
    rw [←List.take_append_drop p.length (mob p),ev_append,ev_zero _ _ hpad,mul_zero,add_zero] at HH
    exact HH
  have hZ := oneChange_unique _ n h (ht x hx) (ht y hy) (mkZ x hx hX) (mkZ y hy hY)
  rw [←hback x hx,←hback y hy,hZ]

theorem factor4_eval (p : List Int) (x : ℝ) : ev (factor4 p) x = (1-x)^4*ev p x := by
  simp only [factor4,ev_lin,Int.cast_one,Int.cast_neg]
  ring

theorem ratEvalZ_sound (p : List Int) (a b : Int) (hb : 0 < b) :
    ((ratEvalZ p a b).1:ℝ) = ((ratEvalZ p a b).2:ℝ)*ev p ((a:ℝ)/b) ∧ 0 < (ratEvalZ p a b).2 := by
  induction p with
  | nil => simp [ratEvalZ,ev]
  | cons c cs ih =>
    simp only [ratEvalZ,Int.cast_add,Int.cast_mul,ev]
    rw [ih.1]
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    refine ⟨?_,mul_pos hb ih.2⟩
    field_simp

theorem signedHash_eq (p cert : List Int) (h : signedHash p cert = true) : cert = mob p := by
  simp only [signedHash,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [evalZHorner_eq_evR,(numHom_eq _ _ _ _ _).1] at h
  apply bounded_hash_injective (radius p 0 1 1)
  · simpa only [mob,List.length_map,homFast_length] using h.1.1
  · intro q hq
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 q hq)
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact (homFast_bound p 0 1 1 q hq).1
  · exact h.2

theorem signRadix_sound (p : List Int) (n : Nat) (h : ∃ cert : List Int, signRadix p cert n = true) :
    splitSign ((mob p).take p.length) n = true ∧ ((mob p).drop p.length).all (· == 0) = true := by
  obtain ⟨cert,H⟩ := h
  simp only [signRadix,Bool.and_eq_true] at H
  have H' := signedHash_eq p cert H.1.1
  rw [H'] at H
  exact ⟨H.1.2,H.2⟩

theorem exactScalar_root (d : Nat) (p z : List Int) (D a b : Int) (m : Nat)
    (hd : 0<D) (ha : 0<a) (hab : a<b) (hb : b<100000000)
    (hf : p = factor4 z) (hn : exactOddRow d (sc 500 p) D)
    (hs : splitSign ((mob z).take z.length) m = true)
    (hz : ((mob z).drop z.length).all (· == 0) = true)
    (hl : (ratEvalZ z a 100000000).1 < 0)
    (hr : 0 < (ratEvalZ z b 100000000).1) :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ qev (fExact d) t = 0) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, qev (fExact d) t = 0 → t ∈ Ioo ((a:ℝ)/100000000) ((b:ℝ)/100000000) := by
  have ha' : 0 < (a:ℝ)/100000000 := by positivity
  have hs' : (a:ℝ)/100000000 < (b:ℝ)/100000000 := by
    exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by norm_num)
  have hb' : (b:ℝ)/100000000 < 1 := (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast hb)
  have same (t : ℝ) (h : t ∈ Ioo 0 1) : qev (fExact d) t = 0 ↔ ev z t = 0 := by
    have he : qev (fExact d) t = ev (sc 500 p) t/(500*(D:ℝ)) := by
      rw [← List.take_append_drop (sc 500 p).length (fExact d),qev_append,hn.1,
        qev_all_zero _ t hn.2.1,mul_zero,add_zero,qev_int_scaled]
    rw [he,ev_sc,hf,factor4_eval]
    have hD : (500:ℝ)*(D:ℝ) ≠ 0 := by positivity
    have hT : (1-t)^4 ≠ 0 := pow_ne_zero _ (sub_pos.mpr h.2).ne'
    simp [hD,hT]
  have H1 := ratEvalZ_sound z a 100000000 (by decide)
  have H2 := ratEvalZ_sound z b 100000000 (by decide)
  push_cast at H1 H2
  have h1 : (0:ℝ) ≤ ((ratEvalZ z a 100000000).2:ℝ) := by exact_mod_cast H1.2.le
  have h2 : (0:ℝ) ≤ ((ratEvalZ z b 100000000).2:ℝ) := by exact_mod_cast H2.2.le
  have s1 : ev z ((a:ℝ)/100000000) < 0 := neg_of_mul_neg_right (by rw [←H1.1]; exact_mod_cast hl) h1
  have s2 : 0 < ev z ((b:ℝ)/100000000) := pos_of_mul_pos_right (by rw [←H2.1]; exact_mod_cast hr) h2
  obtain ⟨t,hT,hE⟩ := intermediate_value_Ioo hs'.le (ev_cont z).continuousOn ⟨s1,s2⟩
  have hT' : t ∈ Ioo (0:ℝ) 1 := ⟨ha'.trans hT.1,hT.2.trans hb'⟩
  have eq (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) (hY : qev (fExact d) y = 0) : y = t :=
    mob_root_unique z m hs hz hy hT' ((same y hy).mp hY) hE
  exact ⟨⟨t,⟨hT',(same t hT').mpr hE⟩,fun y hy => eq y hy.1 hy.2⟩,
    fun y hy hY => (eq y hy hY).symm ▸ hT⟩
#print axioms exactScalar_root
end MiddleZ.Odd
