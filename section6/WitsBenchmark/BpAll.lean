/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpRec

@[expose] public section

/-! The receiver of all thirteen cells at one lattice point. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-- the nodes of a phase: `X`, `U` true coordinates and signals, `l` lengths, `k` half the coefficients of the rule;
`x u L q` the shifted integers, `kl kr` lattice points around each cell -/
structure PF (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) : Prop where
  hc : CC c
  hX : ∀ i < 13, ∀ j < 48, |X i j| ≤ 50
  hU : ∀ i < 13, ∀ j < 48, |U i j| ≤ 45
  hl : ∀ i < 13, 0 ≤ l i ∧ l i ≤ 10
  hk : ∀ j < 48, 0 ≤ k j ∧ k j ≤ 1.01
  hw : ∀ i < 13, ∀ j < 48, 9e-26 ≤ wR c (X i j) (l i) (k j) ∧ wR c (X i j) (l i) (k j) ≤ 1
  ix : ∀ i < 13, ∀ j < 48, |(x i j:ℝ)-(X i j+64)*2^224| ≤ 2000
  iu : ∀ i < 13, ∀ j < 48, |(u i j:ℝ)-(U i j+64)*2^224| ≤ 20000
  iL : ∀ i < 13, |(L i:ℝ)-l i*2^224| ≤ 3
  iq : ∀ j < 48, |(q j:ℝ)-k j*2^224| ≤ 2
  hlat : ∀ i < 13, ∀ j < 48, lat (kl i) ≤ u i j ∧ u i j ≤ lat (kr i)
  hkl : ∀ i < 13, kl i ≤ kr i ∧ kr i ≤ kl i+47
theorem lat_eq (k : ℕ) : lat k = k*2^224/135 := by rw [lat,shl,divE]
theorem lat_err (k : ℕ) : (k:ℝ)/135*2^224-1 ≤ lat k ∧ (lat k:ℝ) ≤ (k:ℝ)/135*2^224 := by
  have h := fdiv (k*2^224) (b:=135) (by norm_num)
  rw [←lat_eq,Nat.cast_mul,castQ] at h
  push_cast at h
  constructor <;> linarith [h.1,h.2]
section
variable {c : ℝ} {X U : ℕ → ℕ → ℝ} {l k : ℕ → ℝ} {x u : ℕ → ℕ → ℕ} {L q kl kr : ℕ → ℕ}
noncomputable def dL (u : ℕ → ℕ → ℕ) (kl : ℕ → ℕ) (i j : ℕ) : ℕ := u i j-lat (kl i)
noncomputable def dR (u : ℕ → ℕ → ℕ) (kr : ℕ → ℕ) (i j : ℕ) : ℕ := lat (kr i)-u i j
/-- weight of a node times `exp (-d²/2)` -/
noncomputable def bE (x : ℕ → ℕ → ℕ) (L q : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := mu (wei (x i j) (L i) (q j)) (bex (dvec 52 (d i j) one 0))
noncomputable def cD (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (i n : ℕ) : ℕ :=
  if kl i ≤ n then KD (bE x L q (dL u kl) i) (dL u kl i) (n-kl i) else KD (bE x L q (dR u kr) i) (dR u kr i) (kr i-n)
noncomputable def cN (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (i n : ℕ) : ℕ :=
  if kl i ≤ n then KD (fun j => mu (bE x L q (dL u kl) i j) (u i j)) (dL u kl i) (n-kl i)
  else KD (fun j => mu (bE x L q (dR u kr) i j) (u i j)) (dR u kr i) (kr i-n)
noncomputable def Wy (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (y : ℝ) (i j : ℕ) : ℝ := wR c (X i j) (l i) (k j)*G c (y-U i j)
noncomputable def Dn (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (y : ℝ) : ℝ := ∑ i ∈ range 13, ∑ j ∈ range 48, Wy c X U l k y i j
noncomputable def Nn (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (y : ℝ) : ℝ := ∑ i ∈ range 13, ∑ j ∈ range 48, Wy c X U l k y i j*(U i j+64)
/-- receiver plus 64 -/
noncomputable def Hn (c : ℝ) (X U : ℕ → ℕ → ℝ) (l k : ℕ → ℝ) (y : ℝ) : ℝ := Nn c X U l k y/Dn c X U l k y
theorem PF.gap (h : PF c X U l k x u L q kl kr) {i : ℕ} (hi : i < 13) {v : ℕ} (h1 : lat (kl i) ≤ v) (h2 : v ≤ lat (kr i)) :
    ((v-lat (kl i):ℕ):ℝ) ≤ 0.35*2^224 ∧ ((lat (kr i)-v:ℕ):ℝ) ≤ 0.35*2^224 := by
  have a1 := lat_err (kl i)
  have a2 := lat_err (kr i)
  have a3 : (kr i:ℝ) ≤ kl i+47 := by exact_mod_cast (h.hkl i hi).2
  have b1 : (lat (kl i):ℝ) ≤ v := by exact_mod_cast h1
  have b2 : (v:ℝ) ≤ lat (kr i) := by exact_mod_cast h2
  have a4 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a3 (by norm_num : (0:ℝ) ≤ 135)) (by positivity : (0:ℝ) ≤ 2^224)
  rw [Nat.cast_sub h1,Nat.cast_sub h2]
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
theorem bE_le (h : PF c X U l k x u L q kl kr) {i j : ℕ} (hi : i < 13) (hj : j < 48) {d : ℕ → ℕ → ℕ} (hd : (d i j:ℝ) ≤ 0.35*2^224) : bE x L q d i j ≤ 2^226 := by
  have h1 := wei_err h.hc (h.hX i hi j hj) (h.hl i hi).1 (h.hl i hi).2 (h.hk j hj).1 (h.hk j hj).2 (h.ix i hi j hj) (h.iL i hi) (h.iq j hj)
  have h2 := bex_err hd
  have h3 : Real.exp (-(((d i j:ℝ)/2^224)^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h4 := (h.hw i hi j hj).2
  have a1 : (wei (x i j) (L i) (q j):ℝ) ≤ 2^225 := by
    have := (abs_le.mp h1).2
    have := mul_le_mul_of_nonneg_right h4 (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have a2 : (bex (dvec 52 (d i j) one 0):ℝ) ≤ 2^225 := by
    have := (abs_le.mp h2).2
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 2^224)
    linarith
  have b1 : wei (x i j) (L i) (q j) ≤ 2^225 := by exact_mod_cast a1
  have b2 : bex (dvec 52 (d i j) one 0) ≤ 2^225 := by exact_mod_cast a2
  rw [bE,mu_eq]
  refine Nat.div_le_of_le_mul ((Nat.mul_le_mul b1 b2).trans ?_)
  norm_num
theorem PF.u_le (h : PF c X U l k x u L q kl kr) {i j : ℕ} (hi : i < 13) (hj : j < 48) : (u i j:ℝ) ≤ 110*2^224 := by
  have h1 := (abs_le.mp (h.iu i hi j hj)).2
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp (h.hU i hi j hj)).2 (by positivity : (0:ℝ) ≤ 2^224)
  linarith
theorem bu_le (h : PF c X U l k x u L q kl kr) {i j : ℕ} (hi : i < 13) (hj : j < 48) {d : ℕ → ℕ → ℕ} (hd : (d i j:ℝ) ≤ 0.35*2^224) : mu (bE x L q d i j) (u i j) ≤ 2^233 := by
  have h1 : u i j ≤ 110*2^224 := by exact_mod_cast h.u_le hi hj
  rw [mu_eq]
  refine Nat.div_le_of_le_mul ((Nat.mul_le_mul (bE_le h hi hj hd) h1).trans ?_)
  norm_num
theorem Wy_range (h : PF c X U l k x u L q kl kr) (y : ℝ) {i j : ℕ} (hi : i < 13) (hj : j < 48) : 0 ≤ Wy c X U l k y i j ∧ Wy c X U l k y i j ≤ 1 := by
  have h1 := h.hw i hi j hj
  have h2 := G_pos h.hc (y-U i j)
  have h3 := G_le h.hc (y-U i j)
  have h4 : 0 ≤ wR c (X i j) (l i) (k j) := (by norm_num : (0:ℝ) ≤ 9e-26).trans h1.1
  exact ⟨mul_nonneg h4 h2.le,(mul_le_mul h1.2 h3 h2.le (by norm_num)).trans (by norm_num)⟩
/-- one cell at the lattice point `n` -/
theorem cell_real (h : PF c X U l k x u L q kl kr) {i : ℕ} (hi : i < 13) (n : ℕ) :
    |(cD x u L q kl kr i n:ℝ)/2^224-(∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j)*2^224| ≤
      4e-32*((∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j)*2^224)+1500000 ∧
    |(cN x u L q kl kr i n:ℝ)/2^224-(∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j*(U i j+64))*2^224| ≤
      110*(4e-32*((∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j)*2^224)+1500000) := by
  have small {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) : d ≤ 2^224 := by
    have : (d:ℝ) ≤ 2^224 := hd.trans (by norm_num)
    exact_mod_cast this
  have hS : (0:ℝ) < 2^224 := by positivity
  rw [cD,cN]
  split
  · next hh =>
    have gp (j) (hj : j < 48) : (dL u kl i j:ℝ) ≤ 0.35*2^224 := (h.gap hi (h.hlat i hi j hj).1 (h.hlat i hi j hj).2).1
    refine cell_err h.hc (fun j hj => small (gp j hj)) (fun j hj => h.u_le hi hj) (n-kl i) (fun j hj => Wy_range h _ hi hj) (fun j hj => h.iu i hi j hj) fun j hj => ?_
    refine node_err h.hc (h.hX i hi j hj) (h.hl i hi).1 (h.hl i hi).2 (h.hk j hj).1 (h.hk j hj).2 (h.ix i hi j hj) (h.iL i hi) (h.iq j hj) (gp j hj) (h.hw i hi j hj).2 _ ?_
    have a1 := lat_err (kl i)
    have a2 := abs_le.mp (h.iu i hi j hj)
    rw [dL,Nat.cast_sub hh,Nat.cast_sub (h.hlat i hi j hj).1,abs_le,←neg_div]
    have e : ((n:ℝ)-kl i)/135-((u i j:ℝ)-lat (kl i))/2^224-((n:ℝ)/135-64-U i j) = (((U i j+64)*2^224-u i j)+(lat (kl i)-(kl i:ℝ)/135*2^224))/2^224 := by
      field_simp
      (try ring)
    rw [e]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith [a1.1,a1.2,a2.1,a2.2]) hS.le
    · exact div_le_div_of_nonneg_right (by linarith [a1.1,a1.2,a2.1,a2.2]) hS.le
  · next hh =>
    have hk := (h.hkl i hi).1
    have gp (j) (hj : j < 48) : (dR u kr i j:ℝ) ≤ 0.35*2^224 := (h.gap hi (h.hlat i hi j hj).1 (h.hlat i hi j hj).2).2
    refine cell_err h.hc (fun j hj => small (gp j hj)) (fun j hj => h.u_le hi hj) (kr i-n) (fun j hj => Wy_range h _ hi hj) (fun j hj => h.iu i hi j hj) fun j hj => ?_
    rw [Wy,←G_even]
    refine node_err h.hc (h.hX i hi j hj) (h.hl i hi).1 (h.hl i hi).2 (h.hk j hj).1 (h.hk j hj).2 (h.ix i hi j hj) (h.iL i hi) (h.iq j hj) (gp j hj) (h.hw i hi j hj).2 _ ?_
    have a1 := lat_err (kr i)
    have a2 := abs_le.mp (h.iu i hi j hj)
    rw [dR,Nat.cast_sub (by omega : n ≤ kr i),Nat.cast_sub (h.hlat i hi j hj).2,abs_le,←neg_div]
    have e : ((kr i:ℝ)-n)/135-((lat (kr i):ℝ)-u i j)/2^224- -((n:ℝ)/135-64-U i j) = (((u i j:ℝ)-(U i j+64)*2^224)-(lat (kr i)-(kr i:ℝ)/135*2^224))/2^224 := by
      field_simp
      (try ring)
    rw [e]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith [a1.1,a1.2,a2.1,a2.2]) hS.le
    · exact div_le_div_of_nonneg_right (by linarith [a1.1,a1.2,a2.1,a2.2]) hS.le
theorem sum13 {W f g : ℕ → ℝ} {η E S K : ℝ} (hh : ∀ i < 13, |f i-g i*S| ≤ K*(η*(W i*S)+E)) :
    |(∑ i ∈ range 13, f i)-(∑ i ∈ range 13, g i)*S| ≤ K*(η*((∑ i ∈ range 13, W i)*S)+13*E) := by
  rw [sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => hh j (mem_range.mp hj)).trans (le_of_eq ?_))
  rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_mul,mul_sum]
  norm_num
noncomputable def Ds (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range 13, cD x u L q kl kr i n
noncomputable def Ns (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range 13, cN x u L q kl kr i n
/-- the receiver of the evaluator, scale `2^96` -/
noncomputable def Lr (x u : ℕ → ℕ → ℕ) (L q kl kr : ℕ → ℕ) (n : ℕ) : ℕ := Ns x u L q kl kr n*2^96/Ds x u L q kl kr n
theorem Dn_pos (h : PF c X U l k x u L q kl kr) (y : ℝ) : 0 < Dn c X U l k y := by
  refine sum_pos (fun i hi => sum_pos (fun j hj => ?_) (by simp)) (by simp)
  have h1 := h.hw i (mem_range.mp hi) j (mem_range.mp hj)
  exact mul_pos ((by norm_num : (0:ℝ) < 9e-26).trans_le h1.1) (G_pos h.hc _)
theorem Dn_ge (h : PF c X U l k x u L q kl kr) (y : ℝ) {i j : ℕ} (hi : i < 13) (hj : j < 48) : Wy c X U l k y i j ≤ Dn c X U l k y := by
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j ∈ range 48, Wy c X U l k y i j) (fun i hi => sum_nonneg fun j hj => (Wy_range h y (mem_range.mp hi) (mem_range.mp hj)).1) (mem_range.mpr hi))
  exact single_le_sum (f:=fun j => Wy c X U l k y i j) (fun j hj => (Wy_range h y hi (mem_range.mp hj)).1) (mem_range.mpr hj)
theorem Hn_range (h : PF c X U l k x u L q kl kr) (y : ℝ) : 0 ≤ Hn c X U l k y ∧ Hn c X U l k y ≤ 109 := by
  have hp := Dn_pos h y
  rw [Hn]
  constructor
  · refine div_nonneg (sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (Wy_range h y (mem_range.mp hi) (mem_range.mp hj)).1 ?_) hp.le
    linarith [(abs_le.mp (h.hU i (mem_range.mp hi) j (mem_range.mp hj))).1]
  · rw [div_le_iff₀ hp,Dn,Nn,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h.hU i (mem_range.mp hi) j (mem_range.mp hj))).2]) (Wy_range h y (mem_range.mp hi) (mem_range.mp hj)).1
theorem Lr_err (h : PF c X U l k x u L q kl kr) (n : ℕ) (hn : 2e10 ≤ Dn c X U l k ((n:ℝ)/135-64)*2^224) :
    |(Lr x u L q kl kr n:ℝ)/2^96-Hn c X U l k ((n:ℝ)/135-64)| ≤ 1/2^96+440*(4e-32+19500000/(Dn c X U l k ((n:ℝ)/135-64)*2^224)) := by
  have hp := Dn_pos h ((n:ℝ)/135-64)
  have hr := Hn_range h ((n:ℝ)/135-64)
  have hD := sum13 (K:=1) (η:=4e-32) (E:=1500000) (S:=2^224) (f:=fun i => (cD x u L q kl kr i n:ℝ)/2^224) (g:=fun i => ∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j) fun i hi => by
    rw [one_mul]
    exact (cell_real h hi n).1
  have hN := sum13 (K:=110) (η:=4e-32) (E:=1500000) (S:=2^224) (f:=fun i => (cN x u L q kl kr i n:ℝ)/2^224) (g:=fun i => ∑ j ∈ range 48, Wy c X U l k ((n:ℝ)/135-64) i j*(U i j+64)) fun i hi =>
    (cell_real h hi n).2
  rw [←sum_div,←Nat.cast_sum] at hD hN
  rw [one_mul] at hD
  refine quot_err (A:=Ds x u L q kl kr n) (B:=Ns x u L q kl kr n) (a:=Dn c X U l k ((n:ℝ)/135-64)*2^224) (b:=Nn c X U l k ((n:ℝ)/135-64)*2^224) (E:=19500000)
    (hD.trans (le_of_eq (by norm_num [Dn]))) (hN.trans (le_of_eq (by norm_num [Dn]))) ?_ hr.1 hr.2 (by norm_num) (by linarith) (by positivity)
  rw [Hn,←mul_assoc,div_mul_cancel₀ _ hp.ne']
end
end Bp
