/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGauss
public import WitsBenchmark.CP62NoiseJoint

@[expose] public section

/-! `Trial.claim` (one source rectangle) from one global table of the Gaussian weight instead of an exponential for every node. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.dupNamespace false
set_option maxHeartbeats 1000000
namespace BW.Trial
open Wits.Gaussian.V14.Adjacent Wits.Gaussian.V14.Adjacent.OneSided Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Fees.Fixed BW BW.Gauss
noncomputable section
def mini (a b : Nat) : Nat := pick (Nat.ble a b) a b
def maxi (a b : Nat) : Nat := pick (Nat.ble a b) b a
def sqr (a : Nat) : Nat := force a fun a => Nat.mul a a
theorem fe {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := (force_eq n k).trans (Eq.refl _)
theorem mini_eq (a b : Nat) : mini a b = min a b := by unfold mini; rw [pick_ble]; split <;> omega
theorem maxi_eq (a b : Nat) : maxi a b = max a b := by unfold maxi; rw [pick_ble]; split <;> omega
theorem sqr_eq (a : Nat) : sqr a = a*a := rfl
def arg0 (z a b : Nat) : Nat := raw% (z*a)/b+1
theorem arg0_eq (z a b : Nat) : arg0 z a b = (z*a)/b+1 := rfl
def arg (z : Nat) : Nat := arg0 z (raw% 2^128) (raw% 10^36)
theorem arg_eq (z : Nat) : arg z = (z*2^128)/10^36+1 := by
  rw [← arg0_eq]; unfold arg; congr 1
/-- weights -/
def den (T n : Nat) : Nat := sum (fun i => dg T (Nat.succ i)) 0 n
def num (T : Nat) (g : Nat → Nat) (n : Nat) : Nat := sum (fun i => raw% g i*(dg T i+1)) 0 n
def gN (S L i : Nat) : Nat := raw% S*(L-i)
def gP (W T l i : Nat) : Nat := mini W (raw% T*(i+1-l))
def gP' (S W T l v i : Nat) : Nat := raw% gP W T l i+v-S*(l-(i+1))
def zz (c m b W T l i : Nat) : Nat := maxi c (raw% (m+gP W T l i)*(b+m))
def left (p T n L S m v vl d fl : Nat) : Bool := force (den T n) fun D =>
  both (Nat.ble (num T (gN S L) n) (raw% m*D)) (both (Nat.ble (num T (fun i => sqr (raw% gN S L i-v)) n) (raw% vl*p*D))
    (Nat.ble (num T (fun i => sqr (raw% gN S L i-d)) n) (raw% fl*p*D)))
theorem left_eq (p T n L S m v vl d fl : Nat) : left p T n L S m v vl d fl =
  both (Nat.ble (num T (gN S L) n) (m*den T n)) (both (Nat.ble (num T (fun i => sqr (gN S L i-v)) n) (vl*p*den T n))
    (Nat.ble (num T (fun i => sqr (gN S L i-d)) n) (fl*p*den T n))) := rfl
def right (p r q T n l S W T' c b m₁ m₂ v vr d fr : Nat) : Bool := force (den T n) fun D =>
  both (Nat.ble (num T (gP W T' l) n) (raw% m₂*D)) (both (Nat.ble (num T (fun i => sqr (gP' S W T' l v i)) n) (raw% vr*p*D))
    (both (Nat.ble (maxi c (raw% (m₁+W)*(b+m₁))) q)
      (Nat.ble (num T (fun i => raw% sqr (gP' S W T' l d i)*force (arg (zz c m₁ b W T' l i)) exU) n) (raw% fr*r*D))))
theorem right_eq (p r q T n l S W T' c b m₁ m₂ v vr d fr : Nat) : right p r q T n l S W T' c b m₁ m₂ v vr d fr =
  both (Nat.ble (num T (gP W T' l) n) (m₂*den T n)) (both (Nat.ble (num T (fun i => sqr (gP' S W T' l v i)) n) (vr*p*den T n))
    (both (Nat.ble (maxi c ((m₁+W)*(b+m₁))) q)
      (Nat.ble (num T (fun i => sqr (gP' S W T' l d i)*exU (arg (zz c m₁ b W T' l i))) n) (fr*r*den T n)))) := by
  unfold right; simp only [fe,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
def nn (z : ℤ) : Bool := Int.rec (fun _ => true) (fun _ => false) z
theorem nn_ok {z : ℤ} (h : nn z = true) : ((z.toNat : Nat) : ℤ) = z := by cases z <;> [rfl;cases h]
def win (a l : Nat) : Nat := raw% gT >>> (96*(a-l))
def core (c₁ c₂ p r q x y A α w U W S T t β l m₁ m₂ v d vl vr fl fr : Nat) : Bool :=
  both (both (Nat.ble β A) (Nat.ble l α)) (both (both (Nat.ble (raw% A+x) 4399) (Nat.ble (raw% α+y) 4399))
  (force (raw% S*c₁) fun S => force m₁ fun m₁ => force m₂ fun m₂ => force v fun v => force d fun d =>
    both (force (win A β) fun T => left p T (raw% β+x) β S m₁ v vl d fl)
      (force (win α l) fun K => force (raw% W*c₂) fun W => force (raw% T*c₁) fun T' => force (raw% t*c₂) fun b =>
        force (maxi (raw% m₁*(b+m₁)) (raw% (w*c₂+m₂)*(U*c₂+m₂))) fun c =>
        right p r q K (raw% l+y) l S W T' c b m₁ m₂ v vr d fr)))
theorem core_eq (c₁ c₂ p r q x y A α w U W S T t β l m₁ m₂ v d vl vr fl fr : Nat) : core c₁ c₂ p r q x y A α w U W S T t β l m₁ m₂ v d vl vr fl fr =
  both (both (Nat.ble β A) (Nat.ble l α)) (both (both (Nat.ble (A+x) 4399) (Nat.ble (α+y) 4399))
    (both (left p (win A β) (β+x) β (S*c₁) m₁ v vl d fl)
      (right p r q (win α l) (l+y) l (S*c₁) (W*c₂) (T*c₁) (maxi (m₁*(t*c₂+m₁)) ((w*c₂+m₂)*(U*c₂+m₂))) (t*c₂) m₁ m₂ v vr d fr))) := by
  unfold core; simp only [fe,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
def testC (c₁ c₂ p q' q : Nat) (r : Trial) : Bool :=
  both (both (nn r.A) (nn r.α)) (both (both (nn r.w) (nn r.U))
    (core c₁ c₂ p q' q 230 575 r.A.toNat r.α.toNat r.w.toNat r.U.toNat r.W.toNat r.S.toNat r.T.toNat r.t.toNat
      r.β r.l r.m₁.toNat r.m₂.toNat r.v.toNat r.d.toNat r.vl.toNat r.vr.toNat r.fl.toNat r.fr.toNat))
/-- the test -/
def test (r : Trial) : Bool := testC (raw% 10^13) (raw% 10^15) (raw% 10^18) (raw% 10^18*2^128) (raw% 200*10^36) r
theorem test_eq (r : Trial) : test r = testC (10^13) (10^15) (10^18) (10^18*2^128) (200*10^36) r := by
  rw [show test r = testC 10000000000000 1000000000000000 1000000000000000000 340282366920938463463374607431768211456000000000000000000 200000000000000000000000000000000000000 r from rfl]
  norm_num
/-! ### soundness -/
theorem sum_range (f : Nat → Nat) (n : Nat) : sum f 0 n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ,ih,Finset.sum_range_succ,Nat.zero_add]
theorem dg_win (a l i : Nat) : dg (win a l) i = dg gT (a-l+i) := by
  show ((gT >>> (96*(a-l))) >>> (96*i)) &&& _ = (gT >>> (96*(a-l+i))) &&& _
  rw [← Nat.shiftRight_add,Nat.mul_add]
theorem weight {a l : Nat} (h : l ≤ a) (i : Nat) :
    sourceWeight (axis a) (node (axis l) i) = Real.exp ((a:ℝ)^2/500000)*w (a-l+i) := by
  unfold sourceWeight w
  rw [← Real.exp_add]
  congr 1
  have : ((a-l+i : Nat) : ℝ) = (a:ℝ)-l+i := by rw [Nat.cast_add,Nat.cast_sub h]
  rw [this]; unfold node axis; push_cast; ring
theorem mesh {a l n V : Nat} {q K : ℝ} {lf : Bool} {f : ℝ → ℝ} (g : Nat → Nat) (hl : l ≤ a) (hn : a-l+n ≤ 4399) (hK : 0 < K)
    (hq : node (axis l) n = q) (hf : ∀ i < n, f (getEdge (axis l) lf i)*K ≤ g i)
    (h : num (win a l) g n ≤ V*den (win a l) n) : MeshBound (axis a) (axis l) q lf f (V/K) := by
  refine ⟨n,hq,by positivity,?_⟩
  unfold num den at h
  rw [sum_range,sum_range] at h
  have h' : (∑ i ∈ Finset.range n, (g i:ℝ)*(dg gT (a-l+i)+1)) ≤ V*∑ i ∈ Finset.range n, (dg gT (a-l+(i+1)) : ℝ) := by
    have e₁ : ∀ i, (raw% g i*(dg (win a l) i+1)) = g i*(dg gT (a-l+i)+1) := fun i => by rw [← dg_win]; rfl
    have e₂ : ∀ i, dg (win a l) (Nat.succ i) = dg gT (a-l+(i+1)) := fun i => dg_win a l (i+1)
    simp only [e₁,e₂] at h
    exact_mod_cast h
  set C := Real.exp ((a:ℝ)^2/500000) with hC
  have hC0 : 0 < C := Real.exp_pos _
  have b₁ : (∑ i ∈ Finset.range n, f (getEdge (axis l) lf i)*sourceWeight (axis a) (node (axis l) i))*(K*2^95) ≤
      C*∑ i ∈ Finset.range n, (g i:ℝ)*(dg gT (a-l+i)+1) := by
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [weight hl]
    have t := (gT_ok (N:=a-l+i) (by omega)).2
    have wp : 0 < w (a-l+i) := Real.exp_pos _
    calc _ = C*((f (getEdge (axis l) lf i)*K)*(2^95*w (a-l+i))) := by ring
      _ ≤ C*(g i*(dg gT (a-l+i)+1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hf i hi') t (by positivity) (by positivity)) hC0.le
  have b₂ : C*∑ i ∈ Finset.range n, (dg gT (a-l+(i+1)) : ℝ) ≤
      (∑ i ∈ Finset.range n, sourceWeight (axis a) (node (axis l) (i+1)))*2^95 := by
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [weight hl]
    have t := (gT_ok (N:=a-l+(i+1)) (by omega)).1
    calc C*(dg gT (a-l+(i+1)) : ℝ) ≤ C*(2^95*w (a-l+(i+1))) := mul_le_mul_of_nonneg_left t hC0.le
      _ = _ := by ring
  refine le_of_mul_le_mul_right (a:=K*2^95) ?_ (by positivity)
  refine b₁.trans ((mul_le_mul_of_nonneg_left h' hC0.le).trans ?_)
  calc _ = (V:ℝ)*(C*∑ i ∈ Finset.range n, (dg gT (a-l+(i+1)) : ℝ)) := by ring
    _ ≤ (V:ℝ)*((∑ i ∈ Finset.range n, sourceWeight (axis a) (node (axis l) (i+1)))*2^95) := mul_le_mul_of_nonneg_left b₂ (by positivity)
    _ = _ := by field_simp; (try ring)
/-! node values -/
theorem gN_eq (S L i : Nat) : negMean L S i = ((gN (S*10^13) L i : Nat) : ℤ) := by
  show _ = ((S*10^13*(L-i) : Nat) : ℤ)
  unfold negMean
  rcases le_total i L with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_left (by push_cast; omega),Nat.add_sub_cancel_left,max_eq_left]
    · push_cast; ring
    · have : (0:ℤ) ≤ S*10^13*k := by positivity
      push_cast; linarith
  · rw [min_eq_right (by omega),Nat.sub_eq_zero_of_le h]; simp
theorem gP_eq (W T l i : Nat) : posMean l T W i = ((gP (W*10^15) (T*10^13) l i : Nat) : ℤ) := by
  rw [show gP (W*10^15) (T*10^13) l i = min (W*10^15) (T*10^13*(i+1-l)) from mini_eq _ _]
  unfold posMean
  rw [max_eq_left (le_min (by positivity) (by positivity)),Nat.cast_min]
  congr 1
  push_cast
  congr 1
  omega
theorem nP_eq (S T W L D i : Nat) : max (-motion S T W ((i:ℤ)-L)-D) 0 = ((gN (S*10^13) L i-D : Nat) : ℤ) := by
  show _ = ((S*10^13*(L-i)-D : Nat) : ℤ)
  unfold motion
  rcases le_total i L with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hW : (0:ℤ) ≤ W*10^15 := by positivity
    rw [min_eq_left (by push_cast; omega : (i:ℤ)-((i+k : Nat):ℤ) ≤ 0),max_eq_right (by push_cast; omega : (i:ℤ)-((i+k : Nat):ℤ) ≤ 0),
      mul_zero,min_eq_right hW,Nat.add_sub_cancel_left]
    have e : -((S:ℤ)*10^13*((i:ℤ)-((i+k : Nat):ℤ))+0)-D = ((S*10^13*k : Nat) : ℤ)-D := by push_cast; ring
    rw [e]; generalize S*10^13*k = x; omega
  · have hW : (0:ℤ) ≤ W*10^15 := by positivity
    have h0 : (0:ℤ) ≤ (T:ℤ)*10^13 := mul_nonneg (Int.natCast_nonneg _) (by norm_num)
    have hT : (0:ℤ) ≤ max ((i:ℤ)-L) 0 := le_max_right _ _
    have hM := le_min hW (mul_nonneg h0 hT)
    rw [min_eq_right (sub_nonneg.mpr (Int.ofNat_le.mpr h)),mul_zero,Nat.sub_eq_zero_of_le h,mul_zero,Nat.zero_sub,Nat.cast_zero]
    exact max_eq_right (by linarith [Int.natCast_nonneg D])
theorem mot_eq (S T W l i : Nat) : motion S T W ((i:ℤ)+1-l) = ((gP (W*10^15) (T*10^13) l i : Nat) : ℤ)-((S*10^13*(l-(i+1)) : Nat) : ℤ) := by
  rw [show gP (W*10^15) (T*10^13) l i = min (W*10^15) (T*10^13*(i+1-l)) from mini_eq _ _]
  unfold motion
  rw [Nat.cast_min]
  have e₁ : min ((i:ℤ)+1-l) 0 = -((l-(i+1) : Nat) : ℤ) := by omega
  have e₂ : max ((i:ℤ)+1-l) 0 = ((i+1-l : Nat) : ℤ) := by omega
  rw [e₁,e₂]; push_cast; ring
theorem pP_eq (S T W l D i : Nat) : max (motion S T W ((i:ℤ)+1-l)+D) 0 = ((gP' (S*10^13) (W*10^15) (T*10^13) l D i : Nat) : ℤ) := by
  rw [mot_eq]
  show _ = ((gP (W*10^15) (T*10^13) l i+D-S*10^13*(l-(i+1)) : Nat) : ℤ)
  generalize gP (W*10^15) (T*10^13) l i = x
  generalize S*10^13*(l-(i+1)) = y
  omega
theorem coeff_nat (n : Nat) : coeff n = (n:ℝ)/10^18 := by unfold coeff Fees.Fixed.scale; norm_num
theorem quad_nat (n : Nat) : quad n = (n:ℝ)/10^36 := by unfold quad Fees.Fixed.scale; push_cast; norm_num
theorem left_ok {a L S T W m v vl d fl : Nat} (hl : L ≤ a) (ha : a+230 ≤ 4399)
    (h : left (10^18) (win a L) (L+230) L (S*10^13) m v vl d fl = true) :
    MeshBound (axis a) (axis L) 2.3 true (negative (milli S) (milli T) (milli W)) (coeff m) ∧
    MeshBound (axis a) (axis L) 2.3 true (sqL (milli S) (milli T) (milli W) (coeff v)) (coeff vl) ∧
    MeshBound (axis a) (axis L) 2.3 true (sqL (milli S) (milli T) (milli W) (coeff d)) (coeff fl) := by
  rw [left_eq] at h
  rw [both_iff,both_iff,ble_iff,ble_iff,ble_iff] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have q : node (axis L) (L+230) = 2.3 := by unfold node axis; push_cast; ring
  have hsq (D V : Nat) (h : num (win a L) (fun i => sqr (gN (S*10^13) L i-D)) (L+230) ≤ V*10^18*den (win a L) (L+230)) :
      MeshBound (axis a) (axis L) 2.3 true (sqL (milli S) (milli T) (milli W) (coeff D)) (coeff V) := by
    have := mesh (K:=10^36) (lf:=true) (f:=sqL (milli S) (milli T) (milli W) (coeff D)) _ hl (by omega) (by positivity) q ?_ h
    · rw [show coeff V = ((V*10^18 : Nat) : ℝ)/10^36 by rw [coeff_nat]; push_cast; ring]; exact this
    · intro i _
      have e := neg_power L S T W D i
      rw [negPower,nP_eq] at e
      rw [← Nat.cast_pow,quad_nat] at e
      rw [← e,div_mul_cancel₀ _ (by positivity : (10:ℝ)^36 ≠ 0),sqr_eq,pow_two]
  refine ⟨?_,hsq v vl h₂,hsq d fl h₃⟩
  rw [coeff_nat]
  refine mesh (K:=10^18) (lf:=true) _ hl (by omega) (by positivity) q ?_ h₁
  intro i _
  have e := neg_mean S L i
  rw [gN_eq,coeff_nat] at e
  rw [← le_div_iff₀ (by positivity),e,negative,displacement,neg_mul]
  exact max_le_max (neg_le_neg (le_add_of_nonneg_right
    (le_min (milli_pos (Int.natCast_nonneg _)) (mul_nonneg (milli_pos (Int.natCast_nonneg _)) (le_max_right _ _))))) le_rfl
theorem right_ok {a l S T W m₁ m₂ v vr d fr b wt U : Nat} (hl : l ≤ a) (ha : a+575 ≤ 4399)
    (h : right (10^18) (10^18*2^128) (200*10^36) (win a l) (l+575) l (S*10^13) (W*10^15) (T*10^13) (maxi (m₁*(b*10^15+m₁)) ((wt*10^15+m₂)*(U*10^15+m₂))) (b*10^15) m₁ m₂ v vr d fr = true) :
    MeshBound (axis a) (axis l) 5.75 false (positive (milli S) (milli T) (milli W)) (coeff m₂) ∧
    MeshBound (axis a) (axis l) 5.75 false (sqR (milli S) (milli T) (milli W) (coeff v)) (coeff vr) ∧
    MeshBound (axis a) (axis l) 5.75 false (upsilon (milli S) (milli T) (milli W) (milli wt) (milli b) (milli U) (coeff m₁) (coeff m₂) (coeff d)) (coeff fr) := by
  generalize hc : maxi (m₁*(b*10^15+m₁)) ((wt*10^15+m₂)*(U*10^15+m₂)) = c at h
  rw [maxi_eq] at hc
  rw [right_eq] at h
  rw [both_iff,both_iff,both_iff,ble_iff,ble_iff,ble_iff,ble_iff,maxi_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have q : node (axis l) (l+575) = 5.75 := by unfold node axis; push_cast; ring
  have e (D i : Nat) : sqR (milli S) (milli T) (milli W) (coeff D) (getEdge (axis l) false i)*10^36 =
      ((sqr (gP' (S*10^13) (W*10^15) (T*10^13) l D i) : Nat) : ℝ) := by
    have e := pos_power l S T W D i
    rw [posPower,pP_eq,← Nat.cast_pow,quad_nat] at e
    rw [← e,div_mul_cancel₀ _ (by positivity : (10:ℝ)^36 ≠ 0),sqr_eq,pow_two]
  refine ⟨?_,?_,?_⟩
  · rw [coeff_nat m₂]
    refine mesh (K:=10^18) (lf:=false) _ hl (by omega) (by positivity) q ?_ h₁
    intro i _
    have e := pos_mean T W l i
    rw [gP_eq,coeff_nat] at e
    rw [← le_div_iff₀ (by positivity),e,positive,displacement]
    exact max_le_max (add_le_of_nonpos_left
      (mul_nonpos_of_nonneg_of_nonpos (milli_pos (Int.natCast_nonneg _)) (min_le_right _ _))) le_rfl
  · rw [show coeff vr = ((vr*10^18 : Nat) : ℝ)/10^36 by rw [coeff_nat]; push_cast; ring]
    exact mesh (K:=10^36) (lf:=false) _ hl (by omega) (by positivity) q (fun i _ => (e v i).le) h₂
  · rw [show coeff fr = ((fr*(10^18*2^128) : Nat) : ℝ)/(10^36*2^128) by rw [coeff_nat]; push_cast; ring]
    refine mesh (K:=10^36*2^128) (lf:=false) _ hl (by omega) (by positivity) q ?_ h₄
    intro i _
    rw [Nat.cast_mul,← e d i]
    unfold upsilon
    generalize hz : zz c m₁ (b*10^15) (W*10^15) (T*10^13) l i = z
    have hz' : z = max c ((m₁+gP (W*10^15) (T*10^13) l i)*(b*10^15+m₁)) := by rw [← hz]; exact maxi_eq _ _
    have hy : gP (W*10^15) (T*10^13) l i ≤ W*10^15 := by
      rw [show gP (W*10^15) (T*10^13) l i = min (W*10^15) (T*10^13*(i+1-l)) from mini_eq _ _]; exact min_le_left _ _
    have z1 : z ≤ 200*10^36 := by
      rw [hz']; exact (max_le_max le_rfl (Nat.mul_le_mul_right _ (Nat.add_le_add_left hy _))).trans h₃
    have key : capY (milli wt) (milli b) (milli U) (coeff m₁) (coeff m₂) (displacement (milli S) (milli T) (milli W) (getEdge (axis l) false i)) ≤ (z:ℝ)/10^36 := by
      rw [← inScale_value,← inScale_value,← inScale_value,← last_edge,← motion_value,← tilt_value,← quad_nat]
      refine qu_le ?_
      rw [mot_eq,hz',← hc]
      unfold tiltInt capInt inScale
      generalize gP (W*10^15) (T*10^13) l i = x
      push_cast
      refine max_le_max le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : (0:ℤ) ≤ (S:ℤ)*10^13*((l-(i+1) : Nat) : ℤ) := by positivity
      linarith
    have a1 : (z:ℝ)/10^36 ≤ (arg z : ℝ)/2^128 := by
      rw [arg_eq z,div_le_div_iff₀ (by positivity) (by positivity)]
      have := (Nat.lt_div_mul_add (a:=z*2^128) (b:=10^36) (by positivity)).le
      have h : ((z*2^128 : Nat) : ℝ) ≤ (((z*2^128)/10^36*10^36+10^36 : Nat) : ℝ) := by exact_mod_cast this
      generalize (z*2^128)/10^36 = r at h ⊢
      push_cast at h ⊢; linarith
    have a2 : arg z ≤ 2^136 := by
      rw [arg_eq z]
      have : (z*2^128)/10^36 ≤ 200*2^128 := Nat.div_le_of_le_mul (by nlinarith)
      omega
    have E := exU_ok a2 (key.trans a1)
    have p : 0 ≤ sqR (milli S) (milli T) (milli W) (coeff d) (getEdge (axis l) false i)*10^36 := by unfold sqR; positivity
    calc _ = sqR (milli S) (milli T) (milli W) (coeff d) (getEdge (axis l) false i)*10^36*(2^128*Real.exp (capY (milli wt) (milli b) (milli U) (coeff m₁) (coeff m₂) (displacement (milli S) (milli T) (milli W) (getEdge (axis l) false i)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left E p
theorem claim_core {r : Trial} (hv : r.Valid) (hf : r.Flux)
    (a₁ : MeshBound (axis r.A) (axis r.β) 2.3 true (negative (milli r.S) (milli r.T) (milli r.W)) (coeff r.m₁))
    (a₂ : MeshBound (axis r.A) (axis r.β) 2.3 true (sqL (milli r.S) (milli r.T) (milli r.W) (coeff r.v)) (coeff r.vl))
    (a₃ : MeshBound (axis r.A) (axis r.β) 2.3 true (sqL (milli r.S) (milli r.T) (milli r.W) (coeff r.d)) (coeff r.fl))
    (b₁ : MeshBound (axis r.α) (axis r.l) 5.75 false (positive (milli r.S) (milli r.T) (milli r.W)) (coeff r.m₂))
    (b₂ : MeshBound (axis r.α) (axis r.l) 5.75 false (sqR (milli r.S) (milli r.T) (milli r.W) (coeff r.v)) (coeff r.vr))
    (b₃ : MeshBound (axis r.α) (axis r.l) 5.75 false (upsilon (milli r.S) (milli r.T) (milli r.W) (milli r.w) (milli r.t) (milli r.U) (coeff r.m₁) (coeff r.m₂) (coeff r.d)) (coeff r.fr)) :
    r.claim := by
  obtain ⟨hW,hS,hT,ht,h₁,h₂,hv,hv',hd,hd',hvl,hvr,hfl,hfr,hV⟩ := hv
  refine ⟨coeff r.m₁,coeff r.m₂,coeff r.v,coeff r.d,coeff r.V,coeff r.F,
    coeff r.m₁,coeff r.m₂,coeff r.vl,coeff r.vr,coeff r.fl,coeff r.fr,
    coeff_pos h₁,coeff_pos h₂,add_nonneg (milli_pos ht) (coeff_pos h₁),
    le_rfl,le_rfl,le_rfl,le_rfl,⟨coeff_pos hv,(co_le hv').trans_eq (shift_value ..)⟩,
    ⟨coeff_pos hd,(co_le hd').trans_eq (shift_value ..)⟩,
    a₁,min_le_right _ _,b₁,min_le_right _ _,a₂,b₂,?_,a₃,b₃,Trial.flux_sound hf hfl hfr⟩
  rw [←co_add]
  exact co_le hV
theorem claim_of {r : Trial} (hv : r.Valid) (hf : r.Flux) (h : test r = true) : r.claim := by
  have hv0 := hv
  obtain ⟨hW,hS,hT,ht,h₁,h₂,hv,hv',hd,hd',hvl,hvr,hfl,hfr,hV⟩ := hv
  rw [test_eq] at h
  unfold testC at h
  obtain ⟨hA,h⟩ := both_iff.mp h
  obtain ⟨hw,h⟩ := both_iff.mp h
  obtain ⟨nA,nα⟩ := both_iff.mp hA
  obtain ⟨nw,nU⟩ := both_iff.mp hw
  rw [core_eq,both_iff,both_iff,both_iff,both_iff,both_iff,ble_iff,ble_iff,ble_iff,ble_iff] at h
  obtain ⟨⟨bA,bα⟩,⟨rA,rα⟩,hL,hR⟩ := h
  have L := left_ok (T:=r.T.toNat) (W:=r.W.toNat) bA rA hL
  have R := right_ok (wt:=r.w.toNat) (b:=r.t.toNat) (U:=r.U.toNat) bα rα hR
  rw [nn_ok nA,Int.toNat_of_nonneg hS,Int.toNat_of_nonneg hT,Int.toNat_of_nonneg hW,Int.toNat_of_nonneg h₁,Int.toNat_of_nonneg hv,Int.toNat_of_nonneg hvl,
    Int.toNat_of_nonneg hd,Int.toNat_of_nonneg hfl] at L
  rw [nn_ok nα,nn_ok nw,nn_ok nU,Int.toNat_of_nonneg ht,Int.toNat_of_nonneg hS,Int.toNat_of_nonneg hT,Int.toNat_of_nonneg hW,Int.toNat_of_nonneg h₁,Int.toNat_of_nonneg h₂,
    Int.toNat_of_nonneg hv,Int.toNat_of_nonneg hvr,Int.toNat_of_nonneg hd,Int.toNat_of_nonneg hfr] at R
  exact claim_core hv0 hf L.1 L.2.1 L.2.2 R.1 R.2.1 R.2.2
end
end BW.Trial
