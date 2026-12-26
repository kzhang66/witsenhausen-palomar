/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQm
public import WitsBenchmark.EQo
public import WitsBenchmark.EQp

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 39: the ledger holds. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian
def pc : Hessian.Columns :=
  ⟨fun i j l => ⟨GZ (ix i j l),O135+GR (11*i+l),GZ (ix i j l)+GR (11*i+l),O135⟩,
   fun k l => ⟨SZt (11*k+l),O143+SRa (11*k+l),SZt (11*k+l)+SRa (11*k+l),O143⟩⟩
theorem nb_eq : nodeBuffer = nb := by decide +kernel
theorem sb_eq (k l : Fin 11) : seamBuffer k l = sbN k l := by
  have h : ∀ k l : Fin 11, (2*nodeBuffer+if l=k then deltaBuffer k else 0) = sbN k l := by decide +kernel
  exact h k l
attribute [local irreducible] GZ GR SZt SRa Ut At Bt St UMt mu Mn QT LNt tk
/-- the center and radius of a padded entry -/
def Zr (i : Fin 13) (j : Fin 48) (l : Fin 11) : ℝ := (ZP i j l).v
theorem pad_g (i : Fin 13) (j : Fin 48) (l : Fin 11) : GOK (pc.padded.gradient i j l) (Zr i j l) (Rg i l) ∧ Engine.upper (pc.padded.gradient i j l) = Ut (ix i j l) := by
  have h := ext_ok (GZ (ix i j l)) O135 (GR (11*i+l)) nodeBuffer
  have e : (GR (11*i+l):ℝ)+nodeBuffer = Rg i l := by rw [nb_eq]; unfold Rg; push_cast [Nat.add_eq,Nat.mul_eq]; rfl
  have hu := runN_zero (runN_zero cU_all i i.2) l l.2
  unfold cU at hu; rw [bnd_eq] at hu
  have hu := runN_zero hu j j.2
  refine ⟨?_,?_⟩
  · have := h.1; rw [e] at this; exact this
  · refine h.2.trans ?_
    have h₁ : Ut (ix i j l) = absN (ZP i j l)+Rg i l := by unfold adN at hu; simp only [Nat.sub_eq,Nat.add_eq] at hu; omega
    rw [h₁,nb_eq]; rfl
theorem Ut_r (i : Fin 13) (j : Fin 48) (l : Fin 11) : (Ut (ix i j l):ℝ) = |Zr i j l|+Rg i l := by
  have hu := runN_zero (runN_zero cU_all i i.2) l l.2
  unfold cU at hu; rw [bnd_eq] at hu
  have hu := runN_zero hu j j.2
  have h₁ : Ut (ix i j l) = absN (ZP i j l)+Rg i l := by unfold adN at hu; simp only [Nat.sub_eq,Nat.add_eq] at hu; omega
  rw [h₁]; push_cast [absN_r]; rfl
theorem mass_v (i : Fin 13) (j : Fin 48) : (upperMass i).getD j.val 0 = UMt (Nat.add (Nat.mul 48 i) j) := by
  have h := runN_zero (UM_chk i) j j.2
  unfold adN at h; simp only [Nat.sub_eq,Nat.add_eq] at h ⊢; omega
theorem dsum (f : ℕ → ℕ → ℕ) : ∑ i : Fin 13, ∑ j : Fin 48, f i j = runN (fun i => runN (fun j => f i j) 48) 13 := by
  rw [runN_sum,sum_range]; exact sum_congr rfl fun i _ => by rw [runN_sum,sum_range]
theorem square_v (k l : Fin 11) : pc.padded.book.square k l = sqN k l := by
  unfold Book.square sqN
  rw [← dsum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (upperMass i).getD j.val 0*(Engine.upper (pc.padded.gradient i j k)*Engine.upper (pc.padded.gradient i j l)) = _
  rw [mass_v,(pad_g i j k).2,(pad_g i j l).2]; rfl
theorem finm (k : Fin 11) : (⟨Nat.mod k 11,Nat.mod_lt k (by decide)⟩:Fin 11) = k := Fin.ext (Nat.mod_eq_of_lt k.2)
theorem gram_ok (k l : Fin 11) (h : k ≤ l) : (pc.padded.book.square k l:ℤ) ≤ min (get11 outerN k l*matrixUnit*massUnit160) (get11 outerN l k*matrixUnit*massUnit160) := by
  have hkl : (k:ℕ) ≤ l := h
  have g := cG_all k l hkl l.2
  unfold cG at g; rw [bnd_eq,finm,finm,Nat.add_eq,Nat.add_eq_zero] at g
  have aux (s : ℕ) (z : ℤ) (h : Nat.sub s (Nat.mul z.toNat T272) = 0) (hs : 0 < s) : (s:ℤ) ≤ z*matrixUnit*massUnit160 := by
    have h : s ≤ z.toNat*T272 := Nat.sub_eq_zero_iff_le.mp h
    have hz : 0 ≤ z := by
      by_contra hc; rw [Int.toNat_of_nonpos (by omega)] at h; omega
    have h₁ : (s:ℤ) ≤ (z.toNat:ℤ)*T272 := by exact_mod_cast h
    rw [Int.toNat_of_nonneg hz] at h₁
    rwa [mul_assoc,show ((matrixUnit:ℕ):ℤ)*((massUnit160:ℕ):ℤ) = (T272:ℤ) by norm_num [matrixUnit,massUnit160,T272]]
  rw [square_v]
  rcases Nat.eq_zero_or_pos (sqN k l) with h0|h0
  · rw [h0]
    have hn : ∀ k l : Fin 11, 0 ≤ get11 outerN k l := by decide +kernel
    have u₁ : (0:ℤ) ≤ matrixUnit := Int.natCast_nonneg _
    have u₂ : (0:ℤ) ≤ massUnit160 := Int.natCast_nonneg _
    exact le_min (mul_nonneg (mul_nonneg (hn _ _) u₁) u₂) (mul_nonneg (mul_nonneg (hn _ _) u₁) u₂)
  · exact le_min (aux _ _ g.1 h0) (aux _ _ g.2 h0)
/-- the reference weight -/
def qt (i : Fin 13) (j : Fin 48) (k : Fin 11) : ℝ := Mn i*mu (48*i+j)*(QP i k).v/(2^143*LNt k)
theorem Q_ok (i : Fin 13) (j : Fin 48) (k : Fin 11) : ∃ q, QOK (pc.padded.book.weightsQ i j k) q 0.0047 ∧ |q-qt i j k| ≤ |qt i j k|/10^6 := by
  have hn := LN_pos k
  have hd : 0 < d430*liftScale*lambdaN k := Nat.mul_pos (by norm_num [d430,liftScale]) (lam_num_pos k)
  have b := box_ok (weightNumerator i j k) (weightDenominator k) 9953 10047 (weightDenominator_pos k) (δ:=0.0047) (by norm_num) (by norm_num)
  refine ⟨_,b,?_⟩
  have e : rounded64 (weight430 pinned i j) = (rawZ (lineMass (phaseLine i j)):ℝ)/2^430 := by
    simp only [rounded64,val430,panelM,rawZ,d430]; norm_num
  have hm := (m_ok i j).2.2
  have p₁ := (m_ok i j).1
  have p₂ := (m_ok i j).2.1
  have hq := q_real i k
  have hq' : (atIndex (liftRows i) k.val:ℝ) = (QP i k).v := by
    have h : (atIndex (liftRows i) k.val:ℝ)+(O120:ℝ) = QT (Nat.add (Nat.mul 11 i) k) := by exact_mod_cast QT_chk i k
    unfold QP P2.v; linarith
  have e₁ : 10000*(weightNumerator i j k:ℝ)/(weightDenominator k:ℝ) = rounded64 (weight430 pinned i j)*((QP i k).v*2^87/LNt k) := by
    rw [e]; unfold weightNumerator weightDenominator
    push_cast [d430,liftScale,lambdaUnit,matrixUnit]; rw [hq',(LN_chk k).1]
    rw [show ((decode64 (word64 (lineMass (phaseLine i j))):ℤ):ℝ) = (rawZ (lineMass (phaseLine i j)):ℝ) from rfl]
    generalize (rawZ (lineMass (phaseLine i j)):ℝ) = z
    generalize (QP i k).v = z'
    field_simp; (try ring)
  have e₂ : qt i j k = Mr i*μr i j*((QP i k).v*2^87/LNt k) := by
    unfold qt Mr μr; generalize (QP i k).v = z'; field_simp; (try ring)
  rw [e₁,e₂,← sub_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (le_of_eq ?_)
  rw [abs_mul (Mr i*μr i j),abs_of_pos (mul_pos p₂ p₁)]; ring
theorem term_ok (i : Fin 13) (j : Fin 48) (k l : Fin 11) :
    let P := partsProduct (pc.padded.book.weightsQ i j k) (pc.padded.book.gradient i j l)
    let e := |qt i j k| *(1.004702*Rg i l+0.004702*|Zr i j l|)+2*(|Zr i j l|+Rg i l)
    qt i j k*Zr i j l-e ≤ (lowZ P:ℝ) ∧ (highZ P:ℝ) ≤ qt i j k*Zr i j l+e := by
  obtain ⟨q,hq,hd⟩ := Q_ok i j k
  have h := prod_ok (by norm_num) (Nat.cast_nonneg _) hq (pad_g i j l).1
  have hR : (0:ℝ) ≤ Rg i l := Nat.cast_nonneg _
  change _ ≤ (lowZ (partsProduct (pc.padded.book.weightsQ i j k) (pc.padded.gradient i j l)):ℝ) ∧ (highZ (partsProduct (pc.padded.book.weightsQ i j k) (pc.padded.gradient i j l)):ℝ) ≤ _
  generalize qt i j k = t at *
  generalize Zr i j l = Z at *
  generalize (Rg i l:ℝ) = R at *
  have hq1 : |q| ≤ |t|+|t|/10^6 := by
    have := abs_sub_abs_le_abs_sub q t; linarith
  have h₁ : |(q-t)*Z| ≤ |t|/10^6*|Z| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have hz := abs_nonneg Z
  have ht := abs_nonneg t
  have h₂ : |q| *(R+0.0047*(|Z|+R)) ≤ (|t|+|t|/10^6)*(R+0.0047*(|Z|+R)) := mul_le_mul_of_nonneg_right hq1 (by positivity)
  have h₃ : (|t|+|t|/10^6)*(R+0.0047*(|Z|+R))+|t|/10^6*|Z| ≤ |t| *(1.004702*R+0.004702*|Z|) := by
    have := mul_nonneg ht hR; have := mul_nonneg ht hz; nlinarith
  rw [abs_le] at h₁
  have e : q*Z = t*Z+(q-t)*Z := by ring
  constructor
  · refine le_trans ?_ h.1; rw [e]; linarith [h₁.1]
  · refine h.2.trans ?_; rw [e]; linarith [h₁.2]
theorem A_eq (i : Fin 13) (l : Fin 11) : ∑ j : Fin 48, (mu (48*i+j):ℝ)*Zr i j l = (AP i l).v := by
  have h := runN_zero (runN_zero cA_all i i.2) l l.2
  unfold cA at h; rw [sumK_eq] at h
  have h := nearN_ok h
  have h0 : (⟨0,0⟩:P2).v = 0 := by simp [P2.v]
  rw [sumP_v,h0,zero_add,Nat.cast_zero] at h
  have h := abs_nonpos_iff.mp h
  rw [← sub_eq_zero.mp h,sum_range]
  exact sum_congr rfl fun j _ => by rw [psc_v]; rfl
theorem B_le (i : Fin 13) (l : Fin 11) : ∑ j : Fin 48, (mu (48*i+j):ℝ)*(1004702*Rg i l+4702*|Zr i j l|) ≤ Bt (11*i+l) := by
  have h := runN_zero (runN_zero cB_all i i.2) l l.2
  unfold cB at h; rw [bnd_eq] at h
  have h : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_eq_zero_iff_le.mp h)
  rw [runN_sum,Nat.cast_sum,sum_range] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun j _ => by push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; rfl
theorem S_le (l : Fin 11) : ∑ i : Fin 13, ∑ j : Fin 48, (|Zr i j l|+Rg i l) ≤ St l := by
  have h := runN_zero cS_all l l.2
  unfold cS at h
  have h : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_eq_zero_iff_le.mp h)
  rw [← dsum (fun i j => Ut (ix i j l))] at h
  push_cast at h; simp only [Ut_r] at h; exact h
theorem low_add (a b : Parts) : (lowZ (addRaw a b):ℝ) = lowZ a+lowZ b ∧ (highZ (addRaw a b):ℝ) = highZ a+highZ b := by
  unfold lowZ highZ addRaw; push_cast [Nat.add_eq]; constructor <;> ring
theorem low_sum {α : Type*} [Fintype α] (f : α → Parts) : (lowZ (sumParts f):ℝ) = ∑ a, (lowZ (f a):ℝ) ∧ (highZ (sumParts f):ℝ) = ∑ a, (highZ (f a):ℝ) := by
  unfold lowZ highZ sumParts; push_cast; simp only [sum_sub_distrib,and_self]
def FR (k : Fin 11) : ℝ := 2^143*LNt k
theorem FR_pos (k : Fin 11) : 0 < FR k := by have := LN_pos k; unfold FR; positivity
theorem FF_r (k : Fin 11) : (FF k:ℝ) = FR k := by unfold FF FR; push_cast [Nat.mul_eq]; norm_num
def V1 (k l : Fin 11) : ℝ := ∑ i : Fin 13, (Mn i:ℝ)*((QP i k).v*(AP i l).v)
theorem main_ok (k l : Fin 11) :
    V1 k l/FR k-((WW k l:ℝ)/(10^6*FR k)+2*St l) ≤ ∑ i : Fin 13, ∑ j : Fin 48, (lowZ (partsProduct (pc.padded.book.weightsQ i j k) (pc.padded.book.gradient i j l)):ℝ) ∧
    ∑ i : Fin 13, ∑ j : Fin 48, (highZ (partsProduct (pc.padded.book.weightsQ i j k) (pc.padded.book.gradient i j l)):ℝ) ≤ V1 k l/FR k+((WW k l:ℝ)/(10^6*FR k)+2*St l) := by
  have hF := FR_pos k
  have e₁ : ∑ i : Fin 13, ∑ j : Fin 48, qt i j k*Zr i j l = V1 k l/FR k := by
    unfold V1; rw [sum_div]; refine sum_congr rfl fun i _ => ?_
    rw [← A_eq,mul_sum,mul_sum,sum_div]; exact sum_congr rfl fun j _ => by unfold qt FR; ring
  have e₂ : ∑ i : Fin 13, ∑ j : Fin 48, |qt i j k| *(1.004702*Rg i l+0.004702*|Zr i j l|) ≤ (WW k l:ℝ)/(10^6*FR k) := by
    unfold WW; rw [runN_sum,Nat.cast_sum,sum_range,sum_div]; refine sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_left (B_le i l) (by positivity : 0 ≤ (Mn i:ℝ)*|(QP i k).v|/(10^6*FR k))
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      unfold qt; rw [abs_div,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ Mn i*mu (48*i+j)),show |(2:ℝ)^143*LNt k| = FR k from abs_of_pos hF]
      generalize |(QP i k).v| = z
      field_simp; (try ring)
    · push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; ring
  have e₃ : ∑ i : Fin 13, ∑ j : Fin 48, 2*(|Zr i j l|+Rg i l) ≤ 2*(St l:ℝ) := by
    simp only [← mul_sum]; exact mul_le_mul_of_nonneg_left (S_le l) (by norm_num)
  have h₁ := sum_le_sum fun (i:Fin 13) (_:i ∈ univ) => sum_le_sum fun (j:Fin 48) (_:j ∈ univ) => (term_ok i j k l).1
  have h₂ := sum_le_sum fun (i:Fin 13) (_:i ∈ univ) => sum_le_sum fun (j:Fin 48) (_:j ∈ univ) => (term_ok i j k l).2
  simp only [sum_sub_distrib,sum_add_distrib] at h₁ h₂ e₁ e₂ e₃
  constructor <;> linarith
theorem SR_v (k l : Fin 11) : GOK (pc.padded.seam k l) ((SZp k l).v) (Rs k l) := by
  have h := (ext_ok (SZt (11*k+l)) O143 (SRa (11*k+l)) (seamBuffer k l)).1
  have e : (SRa (11*k+l):ℝ)+seamBuffer k l = Rs k l := by rw [sb_eq]; unfold Rs; push_cast [Nat.add_eq,Nat.mul_eq]; rfl
  rw [e] at h; exact h
theorem sing (n : ℕ) : Phase.Hessian.singleton n = exactZ (n:ℤ) := by
  have h₁ : ((n:ℤ)).toNat = n := Int.toNat_natCast n
  have h₂ : (-(n:ℤ)).toNat = 0 := by omega
  unfold Phase.Hessian.singleton exactZ; rw [h₁,h₂]
theorem seam_box (k : Fin 11) : QOK (fixedSeam k) ((LNt k:ℝ)*2^32) 0.0042 := by
  have b := box_ok (lambdaN k*matrixUnit:ℕ) (10000*lambdaUnit) 9958 10042 (by norm_num [lambdaUnit]) (δ:=0.0042) (by norm_num) (by norm_num)
  have e : (10000*(((lambdaN k*matrixUnit:ℕ):ℤ):ℝ)/((10000*lambdaUnit:ℕ):ℝ)) = (LNt k:ℝ)*2^32 := by
    rw [(LN_chk k).1]; push_cast [matrixUnit,lambdaUnit]; ring
  rw [e,← sing] at b; exact b
theorem cut_ok (k l : Fin 11) :
    (LNt k:ℝ)*2^32*(SZp k l).v-(cRn k l:ℝ)/10^6 ≤ (lowZ (pc.padded.book.cut k l):ℝ) ∧ (highZ (pc.padded.book.cut k l):ℝ) ≤ (LNt k:ℝ)*2^32*(SZp k l).v+(cRn k l:ℝ)/10^6 := by
  have h := prod_ok (by norm_num) (Nat.cast_nonneg _) (seam_box k) (SR_v k l)
  have hn := LN_pos k
  have e : (cRn k l:ℝ)/10^6 = |(LNt k:ℝ)*2^32| *(Rs k l+0.0042*(|(SZp k l).v|+Rs k l))+2*(|(SZp k l).v|+Rs k l) := by
    rw [abs_of_pos (by positivity)]
    unfold cRn; rw [bnd_eq,bnd_eq]; push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; rw [show (T32:ℝ) = 2^32 by norm_num [T32]]; ring
  rw [e]; exact h
theorem toP_v (z : ℤ) : (toP z).v = z := zP_v z
theorem leP_ok {a b : P2} (h : leP a b = 0) : a.v ≤ b.v := by
  have h : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_eq_zero_iff_le.mp h)
  push_cast [Nat.add_eq] at h; unfold P2.v; linarith
theorem fin_lo {F V W S c r X Q M C L : ℝ} (hF : 0 < F) (h : Q*1000000*F*X ≤ 1000000*V+F*(1000000*(c))+-(W+2000000*S*F+F*r)) (m : V/F-(W/(10^6*F)+2*S) ≤ M) (hc : c-r/10^6 ≤ C) (hL : L = M+C) : X*Q ≤ L := by
  have hp : 0 < 1000000*F := by positivity
  have e : V/F-(W/(10^6*F)+2*S)+(c-r/10^6) = (1000000*V+F*(1000000*c)+-(W+2000000*S*F+F*r))/(1000000*F) := by field_simp; (try ring)
  have h' : X*Q ≤ (1000000*V+F*(1000000*c)+-(W+2000000*S*F+F*r))/(1000000*F) := by rw [le_div_iff₀ hp]; linarith
  linarith
theorem fin_hi {F V W S c r X Q M C L : ℝ} (hF : 0 < F) (h : 1000000*V+F*(1000000*(c))+(W+2000000*S*F+F*r) ≤ Q*1000000*F*X) (m : M ≤ V/F+(W/(10^6*F)+2*S)) (hc : C ≤ c+r/10^6) (hL : L = M+C) : L ≤ X*Q := by
  have hp : 0 < 1000000*F := by positivity
  have e : V/F+(W/(10^6*F)+2*S)+(c+r/10^6) = (1000000*V+F*(1000000*c)+(W+2000000*S*F+F*r))/(1000000*F) := by field_simp; (try ring)
  have h' : (1000000*V+F*(1000000*c)+(W+2000000*S*F+F*r))/(1000000*F) ≤ X*Q := by rw [div_le_iff₀ hp]; linarith
  linarith
theorem low_load (k l : Fin 11) : (lowZ (pc.padded.book.load k l):ℝ) = (∑ i : Fin 13, ∑ j : Fin 48, (lowZ (partsProduct (pc.padded.book.weightsQ i j k) (pc.padded.book.gradient i j l)):ℝ))+lowZ (pc.padded.book.cut k l) ∧
    (highZ (pc.padded.book.load k l):ℝ) = (∑ i : Fin 13, ∑ j : Fin 48, (highZ (partsProduct (pc.padded.book.weightsQ i j k) (pc.padded.book.gradient i j l)):ℝ))+highZ (pc.padded.book.cut k l) := by
  unfold Book.load; rw [(low_add _ _).1,(low_sum _).1,(low_add _ _).2,(low_sum _).2]; simp only [(low_sum _).1,(low_sum _).2,and_self]
theorem uM : ((matrixUnit:ℕ):ℝ) = 2^112 := by norm_num [matrixUnit]
theorem load_ok (k l : Fin 11) : (get11 crossLo k l*matrixUnit:ℤ) ≤ lowZ (pc.padded.book.load k l) ∧ highZ (pc.padded.book.load k l) ≤ (get11 crossHi k l*matrixUnit:ℤ) := by
  have h := runN_zero (runN_zero cL_all k k.2) l l.2
  unfold cL VV at h
  rw [bnd_eq,sumK_eq,bnd_eq,fp_eq,bnd_eq,finm,Nat.add_eq,Nat.add_eq_zero] at h
  have h0 : (⟨0,0⟩:P2).v = 0 := by simp [P2.v]
  have h₁ := leP_ok h.1
  have h₂ := leP_ok h.2
  have eV : (sumP (fun i => psc (Mn i) (pmu (QP i k) (AP i l))) 13 ⟨0,0⟩).v = V1 k l := by
    rw [sumP_v,h0,zero_add,sum_range]; unfold V1; exact sum_congr rfl fun i _ => by rw [psc_v,pmu_v]
  have r₁ (r : ℕ) : (⟨0,r⟩:P2).v = -r := by simp [P2.v]
  have r₂ (r : ℕ) : (⟨r,0⟩:P2).v = r := by simp [P2.v]
  rw [psc_v,toP_v,pad2_v,pad2_v,psc_v,psc_v,psc_v,eV] at h₁ h₂
  rw [r₁] at h₁; rw [r₂] at h₂
  push_cast [Nat.mul_eq,Nat.add_eq,FF_r] at h₁ h₂
  rw [show (PU:ℝ) = 2^112 by norm_num [PU],show (T32:ℝ) = 2^32 by norm_num [T32]] at h₁ h₂
  have hF := FR_pos k
  have m := main_ok k l
  have c := cut_ok k l
  have g₁ := fin_lo (X:=(atIndex (crossLo k) l:ℝ)) (Q:=2^112) (c:=(LNt k:ℝ)*2^32*(SZp k l).v) hF (h₁.trans (le_of_eq (by ring))) m.1 c.1 ((low_load k l).1)
  have g₂ := fin_hi (X:=(atIndex (crossHi k) l:ℝ)) (Q:=2^112) (c:=(LNt k:ℝ)*2^32*(SZp k l).v) hF (le_trans (le_of_eq (by ring)) h₂) m.2 c.2 ((low_load k l).2)
  rw [← uM] at g₁ g₂
  constructor
  · rw [← Int.cast_le (R:=ℝ),Int.cast_mul,Int.cast_natCast]; exact g₁
  · rw [← Int.cast_le (R:=ℝ),Int.cast_mul,Int.cast_natCast]; exact g₂
theorem ledger : TriangularChecks pc.padded.book := ⟨gram_ok,fun k l => (load_ok k l).1,fun k l => (load_ok k l).2⟩
end Wits.Gaussian.V14.Red.EP
