/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17LoRow

@[expose] public section

/-! E.17, risk tables by an analytic mesh: from the tests of a band of gaps to the tables. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

/-! ### Trees -/
theorem atHi_lt : ∀ (t : RT) (k i : ℕ), t.at leafHi k i ≤ 1099511627775
  | .nil,_,_ => Nat.zero_le _
  | .leaf s m N,_,i => by
    change leafHi s m N i ≤ _
    unfold leafHi
    cases Nat.ble s i
    · exact Nat.zero_le _
    exact ent_le _ _
  | .node p l r,k,i => by
    change cond (Nat.ble p k) (r.at leafHi k i) (l.at leafHi k i) ≤ _
    cases Nat.ble p k
    · exact atHi_lt l k i
    exact atHi_lt r k i
theorem dHi_pos {x : ℕ} (h : x ≠ 0) : dHi x = x := by
  unfold dHi
  rw [Nat.ble_eq_true_of_le (Nat.one_le_iff_ne_zero.mpr h)]
  rfl
theorem dLo_pos {x : ℕ} (h : x ≠ 0) : (dLo x:ℝ) = x := by
  unfold dLo
  rw [Nat.ble_eq_true_of_le (Nat.one_le_iff_ne_zero.mpr h)]
  simp
theorem zero_below {t : RT} (hg : t.good = true) {k i b : ℕ} (hib : i ≤ b) (h : t.at leafHi k b = 0) : t.at leafHi k i = 0 := by
  by_contra c
  have a := atHi_anti hg k hib
  rw [h,dHi_pos c] at a
  have := a.trans (atHi_lt t k i)
  exact absurd this (by decide)

/-- Shape of a tree: leaves stand for exactly one column and fulfil `q`. -/
def shp (q : ℕ → ℕ → Bool) (t : RT) : ℕ → ℕ → Bool := RT.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
  (fun s m _ a b => also (Nat.beq b (Nat.succ a)) (q s m)) (fun p _ _ l r a b => also (also (Nat.ble a p) (Nat.ble p b)) (also (l a p) (r p b))) t

theorem cols_of {P : ℕ → ℕ → ℕ → Prop} {q : ℕ → ℕ → Bool} {T : RT}
    (h : ∀ K s m N, q s m = true → rowTest s m N = true → K < 320 → (∀ g i, T.at g K i = g s m N i) → P K s m) :
    ∀ {t : RT} {a b : ℕ}, b ≤ 320 → shp q t a b = true → t.good = true → (∀ g K i, a ≤ K → K < b → T.at g K i = t.at g K i) → Cols P a b t
  | .nil,_,_,_,_,_,_ => .nil
  | .leaf s m N,a,b,hb,hs,hg,e => by
    obtain ⟨h₁,h₂⟩ := also_true hs
    obtain rfl : b = a+1 := Nat.eq_of_beq_eq_true h₁
    exact .leaf (h a s m N h₂ hg (by omega) (fun g i => e g a i le_rfl (Nat.lt_succ_self a)))
  | .node p l r,a,b,hb,hs,hg,e => by
    obtain ⟨h₁,h₂⟩ := also_true hs
    obtain ⟨h₃,h₄⟩ := also_true h₁
    obtain ⟨h₅,h₆⟩ := also_true h₂
    obtain ⟨g₁,g₂⟩ := also_true (show also l.good r.good = true from hg)
    have h₃ := le_of_ble h₃
    have h₄ := le_of_ble h₄
    refine .node (cols_of h (h₄.trans hb) h₅ g₁ fun g K i k₁ k₂ => ?_) (cols_of h hb h₆ g₂ fun g K i k₁ k₂ => ?_)
    · rw [e g K i k₁ (by omega)]
      change cond (Nat.ble p K) _ _ = _
      rcases c : Nat.ble p K with _|_
      · rfl
      exact absurd (le_of_ble c) (by omega)
    rw [e g K i (by omega) k₂]
    change cond (Nat.ble p K) _ _ = _
    rw [Nat.ble_eq_true_of_le k₁]
    rfl

/-! ### Upper bands -/
/-- The table is an upper bound for the gaps of one cell `[i,i+1]/100`. -/
def CellHi (t : RT) (c i : ℕ) : Prop := ∀ (K : ℕ) (Φ : Measure ℝ) (y r u : ℝ), K < 320 → t.at leafHi K i ≠ 0 → sharpPacket (vR c) Φ y r →
  (i:ℝ)/100 ≤ y → y ≤ ((i+1:ℕ):ℝ)/100 → 0 ≤ u → u ≤ 1 → r ≤ Real.exp (((K:ℝ)-160)/10+u/10) →
    halfPaid Φ ≤ (1-u)*((dHi (t.at leafHi K i):ℝ)/2097152000)+u*((dHi (t.at leafHi (K+1) i):ℝ)/2097152000)

def pars (C₀ C₁ kk ke lq m : ℕ) : Bool := also (also (Nat.ble 1 C₀) (Nat.ble 1 C₁)) (also (also (Nat.ble kk 12) (Nat.ble ke 12)) (also (Nat.ble lq 16) (Nat.ble m 3)))
theorem kz_range (c : ℕ) : 0 < kz c ∧ kz c ≤ 11300000000 := by
  unfold kz
  cases Nat.ble 2 c
  · cases Nat.ble 1 c <;> exact ⟨by norm_num,by norm_num⟩
  exact ⟨by norm_num,by norm_num⟩
variable {C₀ C₁ kk ke lq m z N lo hi a b c n : ℕ} {t : RT} {L : ℕ → ℕ → ℕ}
theorem pars_ok (h : pars C₀ C₁ kk ke lq m = true) (c : ℕ) : PR (kz c) C₀ C₁ kk ke lq m := by
  obtain ⟨h₁,h₂⟩ := also_true h
  obtain ⟨h₂,h₃⟩ := also_true h₂
  obtain ⟨a₁,a₂⟩ := also_true h₁
  obtain ⟨a₃,a₄⟩ := also_true h₂
  obtain ⟨a₅,a₆⟩ := also_true h₃
  exact ⟨(kz_range c).1,(kz_range c).2,le_of_ble a₁,le_of_ble a₂,le_of_ble a₃,le_of_ble a₄,le_of_ble a₅,le_of_ble a₆⟩

/-- The geometry of a mesh for the columns `lo ≤ K < hi`; `M = N-1-z`. -/
def geo (z M lo hi a b : ℕ) : Bool :=
  also (also (also (Nat.ble 420 a) (Nat.ble b 1210)) (also (Nat.ble 36 z) (Nat.ble z 100)))
  (also (also (also (Nat.ble (Nat.mul 400000 z) (Nat.mul 134 (Nat.mul a a))) (Nat.ble (Nat.mul 400000 M) (Nat.mul 134 (Nat.mul a a))))
    (also (Nat.ble (Nat.add hi (Nat.mul 4 M)) 857) (Nat.ble hi (Nat.add 80 (Nat.mul 4 z)))))
  (also (also (Nat.ble 190 (Nat.add lo (Nat.mul 4 M))) (Nat.ble hi 319))
    (also (Nat.ble (Nat.add (Nat.mul 1400 a) (Nat.mul (Nat.mul 2 (Nat.sub 700 a)) (Nat.sub b a))) (Nat.add (Nat.mul 8000 M) (Nat.mul a a)))
      (Nat.ble (Nat.add (Nat.shiftRight hi 2) (Nat.succ M)) 216))))

structure Geo (z M lo hi a b : ℕ) : Prop where
  a₀ : 420 ≤ a
  b₀ : b ≤ 1210
  z₁ : 36 ≤ z
  z₂ : z ≤ 100
  z₃ : 400000*z ≤ 134*(a*a)
  M₁ : 400000*M ≤ 134*(a*a)
  M₂ : hi+4*M ≤ 857
  h₁ : hi ≤ 80+4*z
  l₁ : 190 ≤ lo+4*M
  h₂ : hi ≤ 319
  x : 1400*a+2*(700-a)*(b-a) ≤ 8000*M+a*a
  h₃ : hi/4+(M+1) ≤ 216
theorem geo_ok {M : ℕ} (h : geo z M lo hi a b = true) : Geo z M lo hi a b := by
  obtain ⟨h₁,h₂⟩ := also_true h
  obtain ⟨h₂,h₃⟩ := also_true h₂
  obtain ⟨a₁,a₂⟩ := also_true h₁
  obtain ⟨a₁,b₁⟩ := also_true a₁
  obtain ⟨a₂,b₂⟩ := also_true a₂
  obtain ⟨a₃,a₄⟩ := also_true h₂
  obtain ⟨a₃,b₃⟩ := also_true a₃
  obtain ⟨a₄,b₄⟩ := also_true a₄
  obtain ⟨a₅,a₆⟩ := also_true h₃
  obtain ⟨a₅,b₅⟩ := also_true a₅
  obtain ⟨a₆,b₆⟩ := also_true a₆
  have b₆ := le_of_ble b₆
  rw [shr2] at b₆
  exact ⟨le_of_ble a₁,le_of_ble b₁,le_of_ble a₂,le_of_ble b₂,le_of_ble a₃,le_of_ble b₃,le_of_ble a₄,le_of_ble b₄,le_of_ble a₅,le_of_ble b₅,le_of_ble a₆,b₆⟩

/-- Real consequences for one cell of the band and one pair of columns. -/
structure RG (z N K : ℕ) (a b : ℝ) : Prop where
  a₀ : 4.2 ≤ a
  hab : a ≤ b
  hb : b-a ≤ 0.01
  hb' : b ≤ 12.1
  hz' : 0.4*(z:ℝ) ≤ 1.34*a^2
  hz₀ : 4*z ≤ K+840
  hM : 0.4*((N:ℝ)-1-z) ≤ 1.34*a^2
  hi : K+840+4*N ≤ 1700+4*z
  hK : (K:ℝ)+1+80-160 ≤ 4*z
  hK' : (160:ℝ)+30 ≤ K+4*((N:ℝ)-1-z)
  hx : ∀ y ∈ Set.Icc a b, 7*y ≤ y^2/2+0.4*((N:ℝ)-1-z)

theorem Geo.real {M : ℕ} (g : Geo z M lo hi a b) {i K : ℕ} (h₁ : a ≤ i) (h₂ : i < b) (k₁ : lo ≤ K) (k₂ : K < hi) :
    RG z (z+M+1) K ((i:ℝ)/100) (((i+1:ℕ):ℝ)/100) := by
  have a₀ : (420:ℝ) ≤ a := by exact_mod_cast g.a₀
  have i₀ : (a:ℝ) ≤ i := by exact_mod_cast h₁
  have i₁ : (i:ℝ)+1 ≤ b := by exact_mod_cast h₂
  have b₁ : (b:ℝ) ≤ 1210 := by exact_mod_cast g.b₀
  have eN : (((z+M+1:ℕ):ℝ)-1-z) = M := by push_cast;ring
  have sq : (a:ℝ)*a ≤ i*i := mul_le_mul i₀ i₀ (by positivity) (by positivity)
  have z₃ : 400000*(z:ℝ) ≤ 134*(a*a) := by exact_mod_cast g.z₃
  have M₁ : 400000*(M:ℝ) ≤ 134*(a*a) := by exact_mod_cast g.M₁
  have l₁ : (190:ℝ) ≤ lo+4*M := by exact_mod_cast g.l₁
  have h₁' : ((hi:ℕ):ℝ) ≤ 80+4*z := by exact_mod_cast g.h₁
  have k₁' : (lo:ℝ) ≤ K := by exact_mod_cast k₁
  have k₂' : (K:ℝ)+1 ≤ hi := by exact_mod_cast k₂
  have m₂ := g.M₂
  have hh := g.h₂
  have z₁ := g.z₁
  have z₂ := g.z₂
  constructor
  · linarith only [a₀,i₀]
  · push_cast;linarith only
  · push_cast;linarith only
  · push_cast;linarith only [i₁,b₁]
  · rw [div_pow,pow_two];linarith only [z₃,sq]
  · omega
  · rw [eN,div_pow,pow_two];linarith only [M₁,sq]
  · omega
  · linarith only [h₁',k₂']
  · rw [eN];linarith only [l₁,k₁']
  intro y hy
  rw [eN]
  have x := g.x
  have y₀ : (a:ℝ)/100 ≤ y := le_trans (by linarith only [i₀]) hy.1
  have y₁ : y ≤ (b:ℝ)/100 := hy.2.trans (by push_cast;linarith only [i₁])
  have x' : 1400*(a:ℝ)+2*((700-a:ℕ):ℝ)*((b-a:ℕ):ℝ) ≤ 8000*M+a*a := by exact_mod_cast x
  have e₁ : ((b-a:ℕ):ℝ) = b-a := Nat.cast_sub (by omega)
  have e₂ : (700:ℝ)-a ≤ ((700-a:ℕ):ℝ) := by
    rcases le_total a 700 with q|q
    · rw [Nat.cast_sub q];push_cast;exact le_rfl
    rw [Nat.sub_eq_zero_of_le q];have : (700:ℝ) ≤ a := by exact_mod_cast q
    push_cast;linarith only [this]
  rw [e₁] at x'
  have p : (7-(a:ℝ)/100)*(y-(a:ℝ)/100) ≤ ((700-a:ℕ):ℝ)/100*(((b:ℝ)-a)/100) := by
    refine (mul_le_mul_of_nonneg_right (show 7-(a:ℝ)/100 ≤ ((700-a:ℕ):ℝ)/100 by linarith only [e₂]) (sub_nonneg.mpr y₀)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [y₁]) (by positivity)
  nlinarith only [p,x',sq_nonneg (y-(a:ℝ)/100)]

/-- No value outside the window at the last row. -/
def covU (t : RT) (lo hi b : ℕ) : Bool := also (tw 0 lo (fun _ s m N => Nat.beq (leafHi s m N b) 0) t 0 320) (tw hi 320 (fun _ s m N => Nat.beq (leafHi s m N b) 0) t 0 320)
theorem covU_ok (hs : sgl t 0 320 = true) (hg : t.good = true) (h : covU t lo hi b = true) (hb : 1 ≤ b) {K i : ℕ} (hK : K < 320) (hib : i ≤ b)
    (hn : t.at leafHi K i ≠ 0) : lo ≤ K ∧ K < hi := by
  obtain ⟨h₁,h₂⟩ := also_true h
  constructor
  · by_contra q
    exact hn (zero_below hg hib (tw_ok (P:=fun _ x => x = 0) leafHi b (hi0 hb) (fun _ _ _ _ _ _ h => Nat.eq_of_beq_eq_true h) hs h₁ K (Nat.zero_le K) hK (Nat.zero_le K) (not_le.mp q)))
  by_contra q
  exact hn (zero_below hg hib (tw_ok (P:=fun _ x => x = 0) leafHi b (hi0 hb) (fun _ _ _ _ _ _ h => Nat.eq_of_beq_eq_true h) hs h₂ K (Nat.zero_le K) hK (not_lt.mp q) hK))

theorem k_ok (c C₀ C₁ kk ke lq m : ℕ) : vR c/(1-vR c/2) ≤ (pz (kz c) C₀ C₁ kk ke lq m).k := by
  obtain ⟨_,_,h⟩ := class_ok c
  unfold pz
  rw [le_div_iff₀ (by positivity)]
  exact h

theorem band_hi {M : ℕ} (hs : sgl t 0 320 = true) (hg : t.good = true) (hL : Lit L) (hT : Tabs m (Dl L)) (hP : pars C₀ C₁ kk ke lq m = true)
    (hG : geo z M lo hi a b = true) (hF : fit (Nat.add (Nat.mul 16 m) lq) a b C₀ C₁ kk ke n = true) (hC : covU t lo hi b = true)
    (hR : ∀ i, a ≤ i → i ≤ b → rowUp L t (kz c) C₀ C₁ kk ke lq z (z+M+1) lo hi i = true) : ∀ i, a ≤ i → i < b → CellHi t c i := by
  intro i ha hb K Φ y r u hK hn hp y₀ y₁ u₀ u₁ hr
  have P := pars_ok hP c
  have G := geo_ok hG
  have ga := G.a₀
  have gb := G.b₀
  have gz := G.z₁
  have gz' := G.z₂
  have g3 := G.h₃
  have gh := G.h₂
  obtain ⟨k₁,k₂⟩ := covU_ok hs hg hC (by omega) hK hb.le hn
  have g := G.real ha hb k₁ k₂
  obtain ⟨v₀,v₁,_⟩ := class_ok c
  have ho (j : ℕ) (hj : j ≤ b) : t.at leafHi hi j = 0 := by
    by_contra q
    exact absurd (covU_ok hs hg hC (by omega) (by omega) hj q).2 (lt_irrefl _)
  have row (j : ℕ) (h₁ : a ≤ j) (h₂ : j ≤ b) := rowUp_ok (m:=m) P hL (by omega) (by omega) gz' (by omega) (by omega) (by omega) hs (by omega) (ho j h₂) (hR j h₁ h₂)
  have hS : ∀ y ∈ Set.Icc ((i:ℝ)/100) (((i+1:ℕ):ℝ)/100), ∀ x, 0 ≤ x → x ≤ y+1.65 →
      ((pz (kz c) C₀ C₁ kk ke lq m).m+(pz (kz c) C₀ C₁ kk ke lq m).l)*hiA x-y*loB x ≤
        Sx (pz (kz c) C₀ C₁ kk ke lq m).c₀ (pz (kz c) C₀ C₁ kk ke lq m).c₁ (pz (kz c) C₀ C₁ kk ke lq m).k₀ (pz (kz c) C₀ C₁ kk ke lq m).κ x := by
    intro y hy x x₀ x₁
    have := fit_ok P.kk hF y ⟨(div_le_div_of_nonneg_right (by exact_mod_cast ha) (by norm_num)).trans hy.1,hy.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by norm_num))⟩ x x₀ x₁
    have e : ((Nat.add (Nat.mul 16 m) lq:ℕ):ℝ)/16 = m+lq/16 := by rw [Nat.add_eq,Nat.mul_eq];push_cast;ring
    rw [e] at this
    exact this
  have θ₀ : 0 ≤ 100*y-i := by linarith only [y₀]
  have θ₁ : 100*y-i ≤ 1 := by push_cast at y₁;linarith only [y₁]
  have key := up_cell P.ok hT v₀ v₁ (k_ok c C₀ C₁ kk ke lq m) g.a₀ g.hab g.hb g.hb' (by omega) gz g.hz' g.hz₀ g.hM g.hi g.hK g.hK' g.hx hS θ₀ θ₁ u₀ u₁
    (show y = _ by push_cast;ring) hp hr
  have s₁ := row i ha hb.le K k₁ k₂.le
  have s₂ := row (i+1) (by omega) hb K k₁ k₂.le
  have s₃ := row i ha hb.le (K+1) (by omega) k₂
  have s₄ := row (i+1) (by omega) hb (K+1) (by omega) k₂
  have A (K : ℕ) : (dHi (t.at leafHi K (i+1)):ℝ)/2097152000 ≤ (dHi (t.at leafHi K i):ℝ)/2097152000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast atHi_anti hg K (Nat.le_succ i)) (by norm_num)
  have s₂ := s₂.trans (A K)
  have s₄ := s₄.trans (A (K+1))
  have ek : K+1+840-4*z = K+840-4*z+1 := by have := g.hz₀;omega
  rw [ek] at s₃ s₄
  refine key.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr u₁)) (mul_le_mul_of_nonneg_left ?_ u₀))
  · have h₁ := mul_le_mul_of_nonneg_left s₁ (sub_nonneg.mpr θ₁)
    have h₂ := mul_le_mul_of_nonneg_left s₂ θ₀
    linarith only [h₁,h₂]
  have h₁ := mul_le_mul_of_nonneg_left s₃ (sub_nonneg.mpr θ₁)
  have h₂ := mul_le_mul_of_nonneg_left s₄ θ₀
  linarith only [h₁,h₂]

theorem leafHi_ne {s m N i : ℕ} (h : rowTest s m N = true) (hi : s ≤ i) : leafHi s m N i ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := rowTest_anti h
  have hv : leafHi s m N i = ent N (min i m-s) := by
    rw [leafHi,Nat.ble_eq_true_of_le hi]
    rcases hb : Nat.ble i m with _|_
    · rw [min_eq_right (not_ble hb)];rfl
    rw [min_eq_left (le_of_ble hb)];rfl
  rw [hv]
  have := h₃ (min i m-s) (m-s) (by omega) le_rfl
  omega
theorem leafHi_top {s m N : ℕ} (hs : s ≤ 1209) (hm : m ≤ 1209) : leafHi s m N 1210 = leafHi s m N 1209 := by
  rw [leafHi,leafHi,Nat.ble_eq_true_of_le hs,Nat.ble_eq_true_of_le (show s ≤ 1210 by omega)]
  have e : Nat.ble 1210 m = false := by
    rcases h : Nat.ble 1210 m with _|_
    · rfl
    exact absurd (le_of_ble h) (by omega)
  rw [e]
  rcases h : Nat.ble 1209 m with _|_
  · rfl
  have := le_of_ble h
  obtain rfl : m = 1209 := by omega
  rfl

def shH (s m : ℕ) : Bool := also (Nat.ble 420 s) (also (Nat.ble s 1209) (Nat.ble m 1209))
theorem atHi_top : ∀ {t : RT} {a b : ℕ}, shp shH t a b = true → ∀ K, t.at leafHi K 1209 = t.at leafHi K 1210
  | .nil,_,_,_,_ => rfl
  | .leaf s m N,_,_,h,_ => by
    obtain ⟨_,h₂⟩ := also_true h
    obtain ⟨_,h₂⟩ := also_true h₂
    obtain ⟨h₁,h₂⟩ := also_true h₂
    exact (leafHi_top (le_of_ble h₁) (le_of_ble h₂)).symm
  | .node p l r,_,_,h,K => by
    obtain ⟨_,h₂⟩ := also_true h
    obtain ⟨h₁,h₂⟩ := also_true h₂
    change cond (Nat.ble p K) (r.at leafHi K 1209) (l.at leafHi K 1209) = cond (Nat.ble p K) (r.at leafHi K 1210) (l.at leafHi K 1210)
    cases Nat.ble p K
    · exact atHi_top h₁ K
    exact atHi_top h₂ K
theorem hiOK (hg : t.good = true) (hs : shp shH t 0 320 = true) (h0 : ∀ i, t.at leafHi 0 i = 0) (h : ∀ i, 420 ≤ i → i < 1210 → CellHi t c i) : HiOK t c := by
  refine ⟨hg,cols_of (fun K s m N hq hr hK e => ?_) le_rfl hs hg fun _ _ _ _ _ => rfl,h0⟩
  obtain ⟨q₁,q₂⟩ := also_true hq
  obtain ⟨q₂,q₃⟩ := also_true q₂
  have q₃ := le_of_ble q₃
  have q₁ := le_of_ble q₁
  have q₂ := le_of_ble q₂
  intro Φ y r u hp hy hy' u0 u1 hre i hi
  have y₀ : 0 ≤ y := le_trans (by positivity) hy
  have hre : r ≤ Real.exp (((K:ℝ)-160)/10+u/10) := by exact_mod_cast hre
  have fin (j : ℕ) (hj : i ≤ j) (X : halfPaid Φ ≤ (1-u)*((dHi (t.at leafHi K j):ℝ)/2097152000)+u*((dHi (t.at leafHi (K+1) j):ℝ)/2097152000)) :
      halfPaid Φ ≤ (1-u)*((dHi (t.at leafHi K i):ℝ)/2097152000)+u*((dHi (t.at leafHi (K+1) i):ℝ)/2097152000) :=
    X.trans (mixR u0 u1 (by exact_mod_cast atHi_anti hg K hj) (by exact_mod_cast atHi_anti hg (K+1) hj))
  obtain ⟨j,hj⟩ : ∃ j : ℕ, j = ⌊100*y⌋₊ := ⟨_,rfl⟩
  have j₀ : (j:ℝ) ≤ 100*y := by rw [hj];exact Nat.floor_le (by positivity)
  have j₁ : 100*y < j+1 := by rw [hj];exact Nat.lt_floor_add_one _
  have j₂ : s ≤ j := by rw [hj];exact Nat.le_floor (by linarith only [hy])
  have j₃ : i ≤ j := by rw [hj];exact Nat.le_floor (by linarith only [hi])
  have j₄ : j ≤ 1210 := by
    have : (j:ℝ) ≤ 1210 := by linarith only [j₀,hy']
    exact_mod_cast this
  rcases Nat.lt_or_eq_of_le j₄ with k|rfl
  · exact fin j j₃ (h j (by omega) k K Φ y r u hK (by rw [e];exact leafHi_ne hr j₂) hp (by linarith only [j₀]) (by push_cast;linarith only [j₁]) u0 u1 hre)
  have key := h 1209 (by norm_num) (by norm_num) K Φ y r u hK (by rw [e];exact leafHi_ne hr (by omega)) hp (by push_cast at j₀ ⊢;linarith only [j₀]) (by push_cast;linarith only [hy']) u0 u1 hre
  rw [atHi_top hs K,atHi_top hs (K+1)] at key
  exact fin 1210 j₃ key

end Wits.Gaussian.V14.R17
end
