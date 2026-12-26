/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanStatements
public import WitsBenchmark.GA
public import WitsBenchmark.DK

@[expose] public section

/-! Lane D, glue B: the exact rows of the family. -/
set_option autoImplicit false
set_option maxRecDepth 4000
noncomputable section
namespace PanPlan
open Real Finset
open Pan (Has p1 p2 N0)
open PanD (yc no be be2 Th Rl Ll zt FX PX TabOk RowF)
open PanD.R (Win uf φF φP Nr Rw fj pj)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff StripData rowPart retained135 grid135 forceFactor lossFactor)
open Wits.Gaussian.V13.Flow (gauss)

theorem gauss_uf (z : ℝ) : gauss z = uf*exp (-(z^2/2)) := by
  unfold gauss uf Wits.Gaussian.unitFactor; rw [one_div]
theorem part_true (h : ℝ → ℝ) (y₀ o t : ℝ) : rowPart true h (y₀+o) (y₀+t) = uf*φF t o (h (y₀+t)-y₀) := by
  unfold rowPart φF; rw [if_pos rfl,gauss_uf,show y₀+t-(y₀+o) = t-o by ring]; unfold forceFactor; ring_nf
theorem part_false (h : ℝ → ℝ) (y₀ o t : ℝ) : rowPart false h (y₀+o) (y₀+t) = uf*φP t o (h (y₀+t)-y₀) := by
  unfold rowPart φP; rw [if_neg (by simp),gauss_uf,show y₀+t-(y₀+o) = t-o by ring]; unfold lossFactor; ring

theorem yc_abs {c : ℕ} (hc : 2000 ≤ c ∧ c ≤ 14200) : |yc c| ≤ 45.2 := by
  have h₁ : (2000:ℝ) ≤ c := by exact_mod_cast hc.1
  have h₂ : (c:ℝ) ≤ 14200 := by exact_mod_cast hc.2
  unfold PanD.yc
  rw [abs_le]; constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
/-- **the integral against the sum over the window** -/
theorem row_int {m : ℕ} {g : Family (m+1)} (cl : StripData (fun p : Fin (m+1) × Fin 48 => g.nodeMass p.1 p.2) (fun p => g.r p.1 (ruleNode p.2)))
    (hg : ∀ y, |g.grid y| ≤ 45) {u o : ℝ} {c : ℕ} (hc : 2000 ≤ c ∧ c ≤ 14200) (hu : |u| ≤ 45) (ho : |o| ≤ 0.2701) (e : u = yc c+o) :
    |∑ j ∈ Win, 1/135*(uf*φF ((j:ℝ)/135) o (g.grid (yc c+(j:ℝ)/135)-yc c))-∫ y, rowPart true g.grid u y| ≤ 1.1e-15 ∧
    |∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) o (g.grid (yc c+(j:ℝ)/135)-yc c))-∫ y, rowPart false g.grid u y| ≤ 1.1e-15 := by
  classical
  have key : ∀ q : Bool, (∑ k ∈ retained135, rowPart q g.grid u (grid135 k))/135 = ∑ j ∈ Icc (-(c:ℤ)) (16200-c), 1/135*rowPart q g.grid u (yc c+(j:ℝ)/135) := fun q => by
    rw [sum_div]
    refine sum_bij' (fun k _ => k-((c:ℤ)-8100)) (fun j _ => j+((c:ℤ)-8100)) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := mem_Icc.mp hk; refine mem_Icc.mpr ?_; (try dsimp only); omega
    · intro k hk; have := mem_Icc.mp hk; refine mem_Icc.mpr ?_; (try dsimp only); omega
    · intro k _; ring
    · intro k _; ring
    · intro k _
      have : grid135 k = yc c+((k-((c:ℤ)-8100):ℤ):ℝ)/135 := by unfold PanD.yc grid135; push_cast; ring
      rw [this]; ring
  have hsub : Win ⊆ Icc (-(c:ℤ)) (16200-c) := fun j hj => by have := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega,by omega⟩
  have out := PanD.R.outside (S:=Icc (-(c:ℤ)) (16200-c) \ Win) (g:=fun j => g.grid (yc c+(j:ℝ)/135)-yc c) (fun j hj => (mem_sdiff.mp hj).2) ho (fun j _ =>
    (abs_sub _ _).trans ((add_le_add (hg _) (yc_abs hc)).trans (by norm_num)))
  have fin : ∀ {q : Bool} {f : ℤ → ℝ}, (∀ j : ℤ, rowPart q g.grid u (yc c+(j:ℝ)/135) = f j) → |∑ j ∈ Icc (-(c:ℤ)) (16200-c) \ Win, 1/135*f j| ≤ 1e-15 →
      |∑ j ∈ Win, 1/135*f j-∫ y, rowPart q g.grid u y| ≤ 1.1e-15 := fun {q f} hf ho => by
    have a := g.grid_mesh cl hu q
    rw [key q,←sum_sdiff hsub] at a
    simp only [hf] at a
    generalize ∑ j ∈ Icc (-(c:ℤ)) (16200-c) \ Win, 1/135*f j = A at *
    generalize ∑ j ∈ Win, 1/135*f j = B at *
    generalize ∫ y, rowPart q g.grid u y = C at *
    rw [show B-C = (A+B-C)-A by ring]
    exact (abs_sub _ _).trans ((add_le_add a.le ho).trans (by norm_num))
  exact ⟨fin (fun j => by rw [e]; exact part_true _ _ _ _) out.1,fin (fun j => by rw [e]; exact part_false _ _ _ _) out.2⟩

/-! ### The receiver on the whole mesh of a panel -/
variable {m : ℕ} {D : Desc m}
structure Pts (D : Desc m) (pt : ℕ → ℕ × ℕ) (B : ℕ → ℝ → ℝ) : Prop where
  first : ∀ k, D.K 0 ≤ k → k < D.K (m+2) → Has (pt k).1 (fun v => 540*(B k v+60)) 0
  second : ∀ k, D.K 0 ≤ k → k < D.K (m+2) → Has (pt k).2 (fun v => (540*(B k v+60))^2/2^16) 6e-15
  range : ∀ k v, |v| ≤ 1 → D.K 0 ≤ k → k < D.K (m+2) → |B k v| ≤ 64
  close : ∀ k v, |v| ≤ 1 → D.K 0 ≤ k → k < D.K (m+2) → |(D.F v).grid (mesh k)-mesh k| ≤ 12
  near : ∀ k v, |v| ≤ 1 → D.K 0 ≤ k → k < D.K (m+2) → ∀ (i : Fin (m+1)) (z : ℝ), |z| ≤ 1.15 →
    gauss (mesh k-(D.F v).r i z)*|B k v-(D.F v).grid (mesh k)| ≤ 1.6e-15*exp (-|mesh k-(D.F v).r i z|)+D.κ
/-- positions of the centres -/
structure Pos (D : Desc m) : Prop where
  left : 2000 ≤ D.c 0
  right : D.c m ≤ 14200
  gaps : ∀ j < m, D.c j+850 ≤ D.c (j+1) ∧ D.c (j+1) ≤ D.c j+1200
theorem Pos.mono (h : Pos D) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) : D.c a ≤ D.c b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b+1) with h' | h'
    · exact (ih (by omega) (by omega)).trans (by have := (h.gaps b (by omega)).1; omega)
    · rw [show a = b+1 by omega]
theorem c_val (i : Fin (m+1)) : D.c i.val = D.C i := by unfold Desc.c; rw [dif_pos i.isLt]
theorem Pos.C (h : Pos D) (i : Fin (m+1)) : D.c 0 ≤ D.C i ∧ D.C i ≤ D.c m := by
  rw [←c_val]; exact ⟨h.mono (Nat.zero_le _) (by omega),h.mono (by omega) le_rfl⟩
theorem Pos.rng (h : Pos D) (i : Fin (m+1)) : 2000 ≤ D.C i ∧ D.C i ≤ 14200 := ⟨h.left.trans (h.C i).1,(h.C i).2.trans h.right⟩
theorem Pos.win (h : Pos D) (i : Fin (m+1)) {k : ℕ} (h₁ : D.C i-1361 ≤ k) (h₂ : k ≤ D.C i+1361) : D.K 0 ≤ k ∧ k < D.K (m+2) := by
  have a := h.C i
  have b := h.left
  unfold Desc.K; rw [if_pos rfl,if_neg (by omega),if_neg (by omega)]; omega
theorem no_win {c : ℕ} (hc : 2000 ≤ c) {j : ℤ} (hj : j ∈ Win) : c-1361 ≤ no c j ∧ no c j ≤ c+1361 ∧ mesh (no c j) = yc c+(j:ℝ)/135 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  unfold PanD.no
  refine ⟨by omega,by omega,?_⟩
  have : ((((c:ℤ)+j).toNat:ℕ):ℝ) = (c:ℝ)+j := by
    have h : ((((c:ℤ)+j).toNat:ℕ):ℤ) = (c:ℤ)+j := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  unfold mesh PanD.yc; rw [this]; ring
theorem p1_eq (p : ℕ × ℕ) : p1 p = p.1 := by cases p; rfl
theorem p2_eq (p : ℕ × ℕ) : p2 p = p.2 := by cases p; rfl

/-- receiver minus centre at the mesh -/
def ga (D : Desc m) (i : Fin (m+1)) (v : ℝ) (j : ℤ) : ℝ := (D.F v).grid (yc (D.C i)+(j:ℝ)/135)-yc (D.C i)
variable {pt : ℕ → ℕ × ℕ} {B : ℕ → ℝ → ℝ} {t : List ℕ} {v : ℝ}
theorem sig_eq (D : Desc m) (i : Fin (m+1)) (z v : ℝ) : (D.F v).r i z = yc (D.C i)+D.off i z v := by unfold Desc.off PanD.yc; ring
theorem nr_at (hP : Pts D pt B) (hp : Pos D) (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) :
    ∀ j ∈ Win, Nr ((j:ℝ)/135) (D.off i z v) (be (fun k => B k v) (D.C i) j) (ga D i v j) D.κ := fun j hj => by
  obtain ⟨a₁,a₂,a₃⟩ := no_win (hp.rng i).1 hj
  obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
  have := hP.near _ v hv b₁ b₂ i z hz
  rw [gauss_uf,a₃,sig_eq,show yc (D.C i)+(j:ℝ)/135-(yc (D.C i)+D.off i z v) = (j:ℝ)/135-D.off i z v by ring] at this
  unfold Nr ga PanD.be
  rw [show B (no (D.C i) j) v-yc (D.C i)-((D.F v).grid (yc (D.C i)+(j:ℝ)/135)-yc (D.C i)) = B (no (D.C i) j) v-(D.F v).grid (yc (D.C i)+(j:ℝ)/135) by ring]
  exact this
theorem kap (hD : D.Good) : 0 ≤ D.κ ∧ D.κ ≤ 2e-15 := by
  rcases hD.tol with h | h <;> rw [h.2.2] <;> norm_num
theorem val_first (hP : Pts D pt B) (hp : Pos D) (hv : |v| ≤ 1) (i : Fin (m+1)) : ∀ j ∈ Win, PanD.val (p1 (pt (no (D.C i) j))) v = 540*(B (no (D.C i) j) v+60) := fun j hj => by
  obtain ⟨a₁,a₂,-⟩ := no_win (hp.rng i).1 hj
  obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
  have := PanD.Has.val (hP.first _ b₁ b₂) v hv
  rw [p1_eq]; exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
theorem rw_at (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (hv : |v| ≤ 1) (i : Fin (m+1)) :
    Rw (Th t) (be (fun k => B k v) (D.C i)) (be2 pt (fun k => B k v) (D.C i) v) (ga D i v) := by
  have hy := yc_abs (hp.rng i)
  have hx := hD.range v hv
  obtain ⟨n,E,B',hok⟩ := hD.ok _ hx
  have hg : ∀ y, |(D.F v).grid y| ≤ 45 := hok.grid_range
  have cl : ∀ j ∈ Win, |ga D i v j-(j:ℝ)/135| ≤ 12 := fun j hj => by
    obtain ⟨a₁,a₂,a₃⟩ := no_win (hp.rng i).1 hj
    obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
    have := hP.close _ v hv b₁ b₂
    rw [a₃] at this; unfold ga
    rwa [show (D.F v).grid (yc (D.C i)+(j:ℝ)/135)-yc (D.C i)-(j:ℝ)/135 = (D.F v).grid (yc (D.C i)+(j:ℝ)/135)-(yc (D.C i)+(j:ℝ)/135) by ring]
  have hB : ∀ j ∈ Win, |B (no (D.C i) j) v| ≤ 64 := fun j hj => by
    obtain ⟨a₁,a₂,-⟩ := no_win (hp.rng i).1 hj
    obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
    exact hP.range _ v hv b₁ b₂
  refine ⟨fun j hj => PanD.Jd_of hT hj ?_ (fun ht => ?_) ?_,cl,fun j hj => ?_⟩
  · unfold PanD.be; exact (abs_sub _ _).trans ((add_le_add (hB j hj) hy).trans (by norm_num))
  · exact PanD.R.nr_beta (kap hD) (nr_at hP hp hv i (show |(0:ℝ)| ≤ 1.15 by norm_num) j hj) ((hS.off i 0 v (by norm_num) hv).1) (cl j hj) ht
  · obtain ⟨a₁,a₂,-⟩ := no_win (hp.rng i).1 hj
    obtain ⟨b₁,b₂⟩ := hp.win i a₁ a₂
    have := PanD.Has.val (hP.second _ b₁ b₂) v hv
    unfold PanD.be2 PanD.be; rw [p2_eq]
    have e : 2^16/540^2*PanD.val (pt (no (D.C i) j)).2 v-2*(yc (D.C i)+60)*(B (no (D.C i) j) v+60)+(yc (D.C i)+60)^2-(B (no (D.C i) j) v-yc (D.C i))^2 =
      2^16/540^2*(PanD.val (pt (no (D.C i) j)).2 v-(540*(B (no (D.C i) j) v+60))^2/2^16) := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^16/540^2)]
    exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
  · unfold PanD.be ga
    rw [show B (no (D.C i) j) v-yc (D.C i)-((D.F v).grid (yc (D.C i)+(j:ℝ)/135)-yc (D.C i)) = B (no (D.C i) j) v-(D.F v).grid (yc (D.C i)+(j:ℝ)/135) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hB j hj) (hg _)).trans (by norm_num))

/-! ### Forces and prices at a point -/
def f₀ : ℝ := uf/(128*135)
def c₀ : ℝ := uf/(16*135)
/-- the two row polynomials of cell `i` -/
def FF (D : Desc m) (pt : ℕ → ℕ × ℕ) (t : List ℕ) (i : Fin (m+1)) (n : ℕ) (v : ℝ) : ℝ :=
  FX (Rl t pt (D.C i)) (Ll t pt (D.C i)) (p1 (pt (D.C i))) (p2 (pt (D.C i))) (4*D.C i) (zt t) n v*f₀
def PP (D : Desc m) (pt : ℕ → ℕ × ℕ) (t : List ℕ) (i : Fin (m+1)) (n : ℕ) (v : ℝ) : ℝ :=
  PX (Rl t pt (D.C i)) (Ll t pt (D.C i)) (p1 (pt (D.C i))) (p2 (pt (D.C i))) (4*D.C i) (zt t) n v*c₀
theorem polys_win (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (hv : |v| ≤ 1) (i : Fin (m+1)) (ξ : ℝ) :
    ∑ n ∈ range 20, FF D pt t i n v*ξ^n = f₀*∑ j ∈ Win, fj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) ξ ∧
    ∑ n ∈ range 20, PP D pt t i n v*ξ^n = c₀*∑ j ∈ Win, pj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) ξ := by
  obtain ⟨hl,ht⟩ := PanD.tab_rowF hT
  have h := fun f => PanD.rows_win (B:=fun k => B k v) ht hl (by have := (hp.rng i).1; omega) (val_first hP hp hv i) f ξ
  exact ⟨(h f₀).1,(h c₀).2⟩
theorem size_F (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (i : Fin (m+1)) :
    (∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ n ∈ range 20, FF D pt t i n v*(4*s)^n| ≤ 2^14) ∧
    (∀ v s : ℝ, |v| ≤ 1 → |s| ≤ 0.2702 → |∑ n ∈ range 20, PP D pt t i n v*(4*s)^n| ≤ 2^14) :=
  ⟨fun v s hv hs => by rw [(polys_win hP hp hT hv i _).1]; exact (rw_at hD hS hP hp hT hv i).sizeF hs,
    fun v s hv hs => by rw [(polys_win hP hp hT hv i _).2]; exact (rw_at hD hS hP hp hT hv i).sizeP hs⟩
theorem int_at (hD : D.Good) (hS : Sizes D) (hp : Pos D) (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) :
    |∑ j ∈ Win, 1/135*(uf*φF ((j:ℝ)/135) (D.off i z v) (ga D i v j))-∫ y, rowPart true (D.F v).grid ((D.F v).r i z) y| ≤ 1.1e-15 ∧
    |∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) (D.off i z v) (ga D i v j))-∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y| ≤ 1.1e-15 :=
  row_int (hD.cloud _ (hD.range v hv)) (by obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv); exact hok.grid_range) (hp.rng i)
    (by obtain ⟨n,E,B',hok⟩ := hD.ok _ (hD.range v hv); exact Family.extended hok (hD.center _ (hD.range v hv)) hz i) ((hS.off i z v hz hv).1) (sig_eq D i z v)
/-- **force** -/
theorem force_at (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15)
    {s : ℝ} (hs : |s-D.off i z v| ≤ 1/2^66) :
    |PanD.Rv (fun n => FF D pt t i n v) s+((D.off i z v+(D.F v).shift-5*((D.F v).input i z/5))/25+(D.C i:ℝ)/3375-12/5)-(D.F v).pointG (D.F v).grid i z| ≤ 8.2e-14+2e4*D.κ := by
  have a := (rw_at hD hS hP hp hT hv i).force (kap hD) (hS.off i z v hz hv).1 hs (nr_at hP hp hv i hz)
  have b := (int_at hD hS hp hv i hz).1
  have e₁ : PanD.Rv (fun n => FF D pt t i n v) s = exp (-(s^2/2))*(uf/(128*135)*∑ j ∈ Win, fj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) (4*s)) := by
    unfold PanD.Rv; rw [(polys_win hP hp hT hv i _).1]; rfl
  have e₂ : (D.F v).pointG (D.F v).grid i z = 0.04*((D.F v).r i z-((D.F v).input i z-(D.F v).shift))+∫ y, rowPart true (D.F v).grid ((D.F v).r i z) y := by
    unfold Family.pointG; rw [Wits.Gaussian.V13.FixedPath.real_row,if_pos rfl]
  rw [e₁,e₂]
  generalize exp (-(s^2/2))*(uf/(128*135)*∑ j ∈ Win, fj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) (4*s)) = A at *
  generalize ∑ j ∈ Win, 1/135*(uf*φF ((j:ℝ)/135) (D.off i z v) (ga D i v j)) = M at *
  have e₃ : (D.F v).r i z = ((D.C i:ℝ)-8100)/135+D.off i z v := sig_eq D i z v
  generalize ∫ y, rowPart true (D.F v).grid ((D.F v).r i z) y = I at *
  rw [e₃]
  have : A+((D.off i z v+(D.F v).shift-5*((D.F v).input i z/5))/25+(D.C i:ℝ)/3375-12/5)-(0.04*(((D.C i:ℝ)-8100)/135+D.off i z v-((D.F v).input i z-(D.F v).shift))+I) = (A-M)+(M-I) := by ring
  rw [this]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans (by linarith))
/-- **price** -/
theorem price_at' (hD : D.Good) (hS : Sizes D) (hP : Pts D pt B) (hp : Pos D) (hT : TabOk (2^104::t)) (hv : |v| ≤ 1) (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15)
    {s : ℝ} (hs : |s-D.off i z v| ≤ 1/2^66) :
    |PanD.Rv (fun n => PP D pt t i n v) s+((D.off i z v+(D.F v).shift)/5+(D.C i:ℝ)/675-12-(D.F v).input i z/5)^2-(D.F v).cutCost (D.F v).grid i z| ≤ 9.2e-14+2e4*D.κ := by
  have a := (rw_at hD hS hP hp hT hv i).price (kap hD) (hS.off i z v hz hv).1 hs (nr_at hP hp hv i hz)
  have b := (int_at hD hS hp hv i hz).2
  have e₁ : PanD.Rv (fun n => PP D pt t i n v) s = exp (-(s^2/2))*(uf/(16*135)*∑ j ∈ Win, pj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) (4*s)) := by
    unfold PanD.Rv; rw [(polys_win hP hp hT hv i _).2]; rfl
  have e₂ : (D.F v).cutCost (D.F v).grid i z = 0.04*((D.F v).r i z-((D.F v).input i z-(D.F v).shift))^2+∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y := by
    unfold Family.cutCost; rw [Wits.Gaussian.V13.FixedPath.real_row,if_neg (by simp)]
  rw [e₁,e₂]
  generalize exp (-(s^2/2))*(uf/(16*135)*∑ j ∈ Win, pj (Th t j) (be (fun k => B k v) (D.C i) j) (be2 pt (fun k => B k v) (D.C i) v j) (4*s)) = A at *
  generalize ∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) (D.off i z v) (ga D i v j)) = M at *
  have e₃ : (D.F v).r i z = ((D.C i:ℝ)-8100)/135+D.off i z v := sig_eq D i z v
  generalize ∫ y, rowPart false (D.F v).grid ((D.F v).r i z) y = I at *
  rw [e₃]
  have : A+((D.off i z v+(D.F v).shift)/5+(D.C i:ℝ)/675-12-(D.F v).input i z/5)^2-(0.04*(((D.C i:ℝ)-8100)/135+D.off i z v-((D.F v).input i z-(D.F v).shift))^2+I) = (A-M)+(M-I) := by ring
  rw [this]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans (by linarith))
end PanPlan
end
