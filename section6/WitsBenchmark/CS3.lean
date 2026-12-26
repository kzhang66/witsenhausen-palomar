/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CS1
public import WitsBenchmark.B4_M

@[expose] public section

/-! Lane C, assembly: `SolveLayer`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Polynomial
open Pan (Has Pol St c_stp run Out)
open Wits.Gaussian.V13.Flow (gauss)
variable {m : ℕ} {D : Desc m}

/-! ### Geometry of the mesh in whole numbers -/
/-- distance of two numbers -/
def nd (a b : ℕ) : ℕ := (a-b)+(b-a)
theorem nd_cast (a b : ℕ) : (nd a b:ℝ) = |(a:ℝ)-b| := by
  unfold nd; rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
theorem dist_eq (k : ℕ) (i : Fin (m+1)) : |mesh k-ctr D i| = nd k (D.C i)/135 := by
  rw [nd_cast, mesh, ctr, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 135 by norm_num)]; congr 2; ring
theorem near_mk {k : ℕ} {n : Fin (m+1)} (h1 : nd k (D.C n) ≤ 1361) (h2 : ∀ i, nd k (D.C n) ≤ nd k (D.C i)+1 ∧ (nd k (D.C n)+850 ≤ nd k (D.C i) ∨ nd k (D.C i) ≤ 1566))
    (h3 : D.sh n ≤ 48) : Near D (mesh k) n := by
  refine ⟨?_, fun i => ⟨?_, fun hi => ?_⟩, h3⟩
  · rw [dist_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by norm_num)
  · rw [dist_eq, dist_eq]
    have : (nd k (D.C n):ℝ) ≤ nd k (D.C i)+1 := by exact_mod_cast (h2 i).1
    linarith
  · rw [dist_eq] at hi ⊢; rw [dist_eq]
    rcases (h2 i).2 with h | h
    · have : (nd k (D.C n):ℝ)+850 ≤ nd k (D.C i) := by exact_mod_cast h
      linarith
    · have : (nd k (D.C i):ℝ) ≤ 1566 := by exact_mod_cast h
      linarith

/-- the part of `Fits` that is used -/
structure Geo (D : Desc m) : Prop where
  left : 2000 ≤ D.c 0
  right : D.c m ≤ 14200
  gaps : ∀ j < m, D.c j+850 ≤ D.c (j+1) ∧ D.c (j+1) ≤ D.c j+1200
  exponents : ∀ i, D.sh i ≤ 48
theorem c_eq (i : Fin (m+1)) : D.c i.val = D.C i := by unfold Desc.c; rw [dif_pos i.isLt]
theorem c_eq' {n : ℕ} (h : n < m+1) : D.c n = D.C ⟨n,h⟩ := c_eq ⟨n,h⟩
theorem ex_eq {n : ℕ} (h : n < m+1) : D.ex n = D.sh ⟨n,h⟩ := by unfold Desc.ex; rw [dif_pos h]
theorem c_mono (hg : Geo D) {a : ℕ} : ∀ t, a+t ≤ m → D.c a+850*t ≤ D.c (a+t) := by
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih => intro h; have h1 := ih (by omega); have h2 := (hg.gaps (a+t) (by omega)).1; show D.c a+850*(t+1) ≤ D.c (a+t+1); linarith only [h1,h2]
theorem c_le (hg : Geo D) {a b : ℕ} (h : a ≤ b) (hb : b ≤ m) : D.c a+850*(b-a) ≤ D.c b := by
  have := c_mono hg (a := a) (b-a) (by omega); rwa [Nat.add_sub_cancel' h] at this

theorem c_K_zero : D.K 0 = D.c 0-1361 := by simp [Desc.K]
theorem K_mid {j : ℕ} (h : 1 ≤ j) (h' : j ≤ m+1) : D.K j = D.c (j-1) := by unfold Desc.K; rw [if_neg (by omega), if_pos h']
theorem K_end : D.K (m+1+1) = D.c m+1362 := by unfold Desc.K; rw [if_neg (by omega), if_neg (by omega)]

/-- what is needed at one mesh point of a block -/
def Place (D : Desc m) (hm t0 k : ℕ) : Prop := |mesh k| ≤ 56 ∧ ∃ (n : Fin (m+1)) (τ : ℕ), Near D (mesh k) n ∧ t0+D.sh n ≤ hm+τ ∧ Tol |mesh k-ctr D n| τ D.κ

theorem mesh_abs {k : ℕ} (h1 : 639 ≤ k) (h2 : k ≤ 15562) : |mesh k| ≤ 56 := by
  have h3 : (639:ℝ) ≤ k := by exact_mod_cast h1
  have h4 : (k:ℝ) ≤ 15562 := by exact_mod_cast h2
  unfold mesh; exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tol_end (h : D.Good) {x : ℝ} (hx : x ≤ 1361/135) : Tol x D.tE D.κ := by
  rcases h.tol with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
  · exact .endC hx h1 h3
  · exact .endF hx h1 h3
theorem tol_in (h : D.Good) {x : ℝ} (hx : x ≤ 40/9) : Tol x D.tM D.κ := by
  rcases h.tol with ⟨_, h1, h3⟩ | ⟨_, h1, h3⟩
  · exact .inC hx h1 h3
  · exact .inF hx h1 h3

/-- every point of a segment lies near the cell its block belongs to -/
theorem places (h : D.Good) (hg : Geo D) {j : ℕ} {s : Pan.Sg} (hj : j ≤ m+1) (hs : SegFits D j s) :
    (∀ l < s.b.n, Place D s.b.hm s.b.t0 (s.b.k0+l)) ∧ ∀ l < s.b'.n, Place D s.b'.hm s.b'.t0 (s.b'.k0+l) := by
  have g1 := hg.left; have g2 := hg.right
  have g3 := c_le hg (Nat.zero_le m) le_rfl
  have hst := hs.start; have hsp := hs.stop; have hmi := hs.mid
  have inner : 1 ≤ j → j ≤ m → ∀ i : Fin (m+1), (D.C i ≤ D.c (j-1)) ∨ (D.c j ≤ D.C i) := by
    intro h1 h2 i
    rw [← c_eq i]
    rcases Nat.lt_or_ge i.val j with hi | hi
    · left; have := c_le hg (a := i.val) (b := j-1) (by omega) (by omega); omega
    · right; have := c_le hg hi (by omega); omega
  constructor
  · intro l hl
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · -- in front of the first centre
      subst h0
      have hn := hs.ends (Or.inl rfl)
      rw [K_mid (by omega) (by omega)] at hsp; rw [c_K_zero] at hst
      simp only [Nat.zero_add, Nat.sub_self] at hsp
      have hc : D.C 0 = D.c 0 := (c_eq (D := D) 0).symm
      have hd : nd (s.b.k0+l) (D.C 0) ≤ 1361 := by unfold nd; omega
      refine ⟨mesh_abs (by omega) (by omega), 0, D.tE, near_mk hd (fun i => ?_) (hg.exponents 0), ?_, tol_end h ?_⟩
      · rcases Nat.eq_zero_or_pos i.val with hi | hi
        · have : i = 0 := Fin.ext hi
          subst this; exact ⟨by omega, Or.inr (by omega)⟩
        · have h1 := c_le hg (show 1 ≤ i.val from hi) (by omega : i.val ≤ m)
          have h2 := c_le hg (Nat.zero_le 1) (by omega : 1 ≤ m)
          rw [c_eq i] at h1
          unfold nd; omega
      · have := hs.first rfl; rwa [ex_eq (by omega)] at this
      · rw [dist_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by norm_num)
    rcases Nat.lt_or_ge m j with h1 | h1
    · -- behind the last centre
      have h2 : j = m+1 := by omega
      subst h2
      have hn := hs.ends (Or.inr rfl)
      rw [K_end] at hsp; rw [K_mid (by omega) (by omega)] at hst
      simp only [Nat.add_sub_cancel] at hst
      have hc : D.C (Fin.last m) = D.c m := (c_eq (D := D) (Fin.last m)).symm
      have hd : nd (s.b.k0+l) (D.C (Fin.last m)) ≤ 1361 := by unfold nd; omega
      refine ⟨mesh_abs (by omega) (by omega), Fin.last m, D.tE, near_mk hd (fun i => ?_) (hg.exponents _), ?_, tol_end h ?_⟩
      · rcases Nat.lt_or_ge i.val m with hi | hi
        · have h1 := c_le hg hi.le le_rfl
          rw [c_eq i] at h1
          unfold nd; omega
        · have : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          subst this; exact ⟨by omega, Or.inr (by omega)⟩
      · have := hs.last rfl; rwa [ex_eq (by omega)] at this
      · rw [dist_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by norm_num)
    · -- between two centres, left half
      have hh := hs.half h0 h1
      have hgap := hg.gaps (j-1) (by omega)
      rw [Nat.sub_add_cancel h0] at hgap
      rw [K_mid h0 (by omega)] at hst
      have h2 := c_le hg (Nat.zero_le (j-1)) (by omega : j-1 ≤ m)
      have h3 := c_le hg (show j ≤ m from h1) le_rfl
      have hc : D.C ⟨j-1, by omega⟩ = D.c (j-1) := (c_eq' _).symm
      have hd : nd (s.b.k0+l) (D.C ⟨j-1, by omega⟩) ≤ 600 := by unfold nd; omega
      refine ⟨mesh_abs (by omega) (by omega), ⟨j-1, by omega⟩, D.tM, near_mk (by omega) (fun i => ?_) (hg.exponents _), ?_, tol_in h ?_⟩
      · have := inner h0 h1 i; unfold nd; omega
      · have := (hs.inner h0 h1).1; rwa [ex_eq (by omega)] at this
      · rw [dist_eq]; refine (div_le_div_of_nonneg_right (show (nd (s.b.k0+l) (D.C ⟨j-1, by omega⟩):ℝ) ≤ 600 by exact_mod_cast hd) (by norm_num)).trans (by norm_num)
  · intro l hl
    have h0 : 1 ≤ j := by
      by_contra hh; have h9 : j = 0 := by omega
      have := hs.ends (Or.inl h9); omega
    have h1 : j ≤ m := by
      by_contra hh; have h9 : j = m+1 := by omega
      have := hs.ends (Or.inr h9); omega
    have hh := hs.half h0 h1
    have hgap := hg.gaps (j-1) (by omega)
    rw [Nat.sub_add_cancel h0] at hgap
    rw [K_mid h0 (by omega)] at hst
    rw [K_mid (by omega) (by omega), Nat.add_sub_cancel] at hsp
    have hk : s.b'.k0 = s.b.k0+s.b.n := by rcases hmi with h | h; · omega
                                           · exact h
    have h2 := c_le hg (Nat.zero_le (j-1)) (by omega : j-1 ≤ m)
    have h3 := c_le hg (show j ≤ m from h1) le_rfl
    have hc : D.C ⟨j, by omega⟩ = D.c j := (c_eq' _).symm
    have hd : nd (s.b'.k0+l) (D.C ⟨j, by omega⟩) ≤ 600 := by unfold nd; omega
    refine ⟨mesh_abs (by omega) (by omega), ⟨j, by omega⟩, D.tM, near_mk (by omega) (fun i => ?_) (hg.exponents _), ?_, tol_in h ?_⟩
    · have := inner h0 h1 i; unfold nd; omega
    · have := (hs.inner h0 h1).2; rwa [ex_eq (by omega)] at this
    · rw [dist_eq]; refine (div_le_div_of_nonneg_right (show (nd (s.b'.k0+l) (D.C ⟨j, by omega⟩):ℝ) ≤ 600 by exact_mod_cast hd) (by norm_num)).trans (by norm_num)

/-! ### One point -/
/-- the exponent is large enough in front of the point `k` -/
def Big (D : Desc m) (k e : ℕ) : Prop := 1/32 ≤ (2:ℝ)^e/2^20*massAt D 0 (mesh k) 0
/-- the claim on one result: `B` is the polynomial of the receiver value -/
structure Val (D : Desc m) (k : ℕ) (x : ℕ × ℕ) (B : ℤ[X]) : Prop where
  pol : Pol x.1 B
  sq : Has x.2 (fun v => (aeval v B/2^104)^2/2^16) 6e-15
  range : ∀ v : ℝ, |v| ≤ 1 → |aeval v B/2^104/540-60| ≤ 64
  close : ∀ v : ℝ, |v| ≤ 1 → |(D.F v).grid (mesh k)-mesh k| ≤ 12
  near : ∀ v : ℝ, |v| ≤ 1 → ∀ (i : Fin (m+1)) (z : ℝ), |z| ≤ 1.15 →
    gauss (mesh k-(D.F v).r i z)*|(aeval v B/2^104/540-60)-(D.F v).grid (mesh k)| ≤ 1.6e-15*exp (-|mesh k-(D.F v).r i z|)+D.κ

theorem val_range {B : ℤ[X]} (h0 : ∀ k, 24 ≤ k → B.coeff k = 0) (h1 : 0 ≤ B.coeff 0 ∧ B.coeff 0 ≤ 2^120) (h2 : ∀ k, 1 ≤ k → k < 24 → |B.coeff k| ≤ 2^(114-k))
    {v : ℝ} (hv : |v| ≤ 1) : -1024 ≤ aeval v B/2^104 ∧ aeval v B/2^104 ≤ 66560 := by
  have h3 : |aeval v B-B.coeff 0| ≤ 2^114 := by
    rw [Pan.aeval_eq (n := 23+1) (by norm_num) h0, sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun k => (2:ℝ)^(113-k)) fun k hk => ?_).trans (by simp only [sum_range_succ, sum_range_zero]; norm_num))
    have hk' := Finset.mem_range.mp hk
    beta_reduce
    rw [abs_mul, abs_pow, ← mul_one ((2:ℝ)^(113-k))]
    refine mul_le_mul ?_ (pow_le_one₀ (abs_nonneg _) hv) (by positivity) (by positivity)
    have := h2 (k+1) (by omega) (by omega)
    rw [show 114-(k+1) = 113-k by omega] at this; exact_mod_cast this
  have h4 : (0:ℝ) ≤ B.coeff 0 := by exact_mod_cast h1.1
  have h5 : (B.coeff 0:ℝ) ≤ 2^120 := by exact_mod_cast h1.2
  have h6 := abs_le.mp h3
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [h6.1, h6.2]

theorem c_step_ok (h : D.Good) (hs : Sizes D) {d k0 n hm t0 a b : ℕ} (hS : Sums D d k0 n hm a b) (hP : ∀ l < n, Place D hm t0 (k0+l)) :
    ∀ l < n, ∀ e qs bs out e₁ q₁ b₁ out₁, Big D (k0+l) e → c_stp hm t0 6144 a b l (.ok e qs bs out) = .ok e₁ q₁ b₁ out₁ →
      Big D (k0+(l+1)) e₁ ∧ ∃ x, out₁ = x::out ∧ ∃ B, Val D (k0+l) x B := by
  intro l hl e qs bs out e₁ q₁ b₁ out₁ hI hstp
  obtain ⟨T, N, hT, hN, hv⟩ := hS.2.2.2 l hl
  obtain ⟨hy, c, τ, hnr, ht, hc⟩ := hP l hl
  have h00 : |(0:ℝ)| ≤ 1 := by norm_num
  have hA0 := at_of h h00
  have hW : 0 < massAt D 0 (mesh (k0+l)) 0 := by rw [massAt_eq]; exact mul_pos (mul_pos (by positivity) K5_pos) (tot_pos hA0 _)
  have hm0 : massAt D hm (mesh (k0+l)) 0 = 2^hm*massAt D 0 (mesh (k0+l)) 0 := by rw [massAt_eq, massAt_eq]; ring
  have hT0 := (hv 0 h00).1
  have hz : aeval (0:ℝ) T = (T.coeff 0:ℝ) := by
    rw [Pan.aeval_eq (n := 23+1) (by norm_num) hT.1, sum_range_succ', pow_zero, mul_one]; simp
  rw [hz, hm0] at hT0
  have hT1 := abs_le.mp hT0
  set W := massAt D 0 (mesh (k0+l)) 0 with hWd
  have hMp : (0:ℝ) < 2^hm*W := by positivity
  have hc0 : 0 ≤ T.coeff 0 := by
    have : (0:ℝ) ≤ T.coeff 0/2^208 := by nlinarith [hT1.1]
    have h2 : (0:ℝ) ≤ T.coeff 0 := by rwa [le_div_iff₀ (by positivity), zero_mul] at this
    exact_mod_cast h2
  obtain ⟨he, b, dd, B, ho, hO⟩ := Pan.solve_ok hT hN hstp
  have hex := Pan.expo_ok (m := e-hm) hT hc0
  change e₁ = hm+Pan.expo (a/2^(6144*l)%2^6144) (e-hm) at he
  change Out (t0+Pan.expo (a/2^(6144*l)%2^6144) (e-hm)) (Pan.expo (a/2^(6144*l)%2^6144) (e-hm)) T N b dd B at hO
  set μ := Pan.expo (a/2^(6144*l)%2^6144) (e-hm) with hμ
  change min 1 (16*((T.coeff 0:ℝ)*2^(e-hm)/2^228)) ≤ (T.coeff 0:ℝ)*2^μ/2^228 at hex
  -- the exponent
  have hbig : 0.49 ≤ (2:ℝ)^(hm+μ)/2^20*W := by
    have e1 : ∀ q : ℕ, (T.coeff 0:ℝ)*2^q/2^228 = T.coeff 0/2^208*(2^q/2^20) := fun q => by rw [show (2:ℝ)^228 = 2^208*2^20 by norm_num]; field_simp
    rw [e1, e1] at hex
    have p1 : (T.coeff 0:ℝ)/2^208*(2^μ/2^20) ≤ (1+1e-3)*(2^hm*W*(2^μ/2^20)) := by
      refine (mul_le_mul_of_nonneg_right (show (T.coeff 0:ℝ)/2^208 ≤ (1+1e-3)*(2^hm*W) by linarith [hT1.2]) (by positivity)).trans (le_of_eq (by ring))
    have p2 : (1:ℝ)/32 ≤ 2^hm*W*(2^(e-hm)/2^20) := by
      have p3 : (2:ℝ)^e ≤ 2^hm*2^(e-hm) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have p4 : (1:ℝ)/32 ≤ 2^hm*2^(e-hm)/2^20*W := hI.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right p3 (by positivity)) hW.le)
      exact p4.trans (le_of_eq (by ring))
    have p5 := big_of (by positivity) (by positivity) hT0 hMp p1 p2 hex
    exact p5.trans (le_of_eq (by rw [pow_add]; ring))
  refine ⟨?_, (b,dd), ho, B, hO.pol, hO.sq, fun v hv1 => ?_, fun v hv1 => grid_close hs hv1 (at_of h hv1) hnr, fun v hv1 i z hz1 => ?_⟩
  · rw [Big, he]
    have e2 : mesh (k0+(l+1)) = mesh (k0+l)+1/135 := by unfold mesh; push_cast; ring
    have e3 : 1/4*W ≤ massAt D 0 (mesh (k0+(l+1))) 0 := by
      rw [e2, hWd, massAt_eq, massAt_eq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (tot_step hA0 hy) (mul_nonneg (by positivity) K5_pos.le)
    have e4 := mul_le_mul_of_nonneg_left e3 (show (0:ℝ) ≤ 2^(hm+μ)/2^20 by positivity)
    linarith
  · have := val_range hO.pol.deg hO.zero hO.rest hv1
    exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  · have hb := val_range hO.pol.deg hO.zero hO.rest hv1
    have hr := hO.res v hv1
    refine point_near hs hv1 hz1 (at_of h hv1) hA0 hnr (hm := hm) (t0 := t0) (μ := μ) (θ := aeval v T/2^208) (ν := aeval v N/2^208) ht hc (hv v hv1).1
      ((hv v hv1).2 i z hz1) ?_ hbig (abs_le.mpr ⟨by linarith [hb.1], hb.2⟩)
    refine le_trans (le_of_eq ?_) hr
    congr 1; rw [show (2:ℝ)^228 = 2^208*2^20 by norm_num]; field_simp

/-- **one block** -/
theorem block_ok (h : D.Good) (hs : Sizes D) {d k0 n hm t0 a b : ℕ} (hS : Sums D d k0 n hm a b) (hP : ∀ l < n, Place D hm t0 (k0+l))
    {e qs bs e₁ q₁ b₁ : ℕ} {out out₁ : List (ℕ × ℕ)} (hI : Big D k0 e)
    (hw : Pan.walk hm t0 d n (Nat.shiftLeft 6144 d) a b 0 0 (.ok e qs bs out) = .ok e₁ q₁ b₁ out₁) :
    Big D (k0+n) e₁ ∧ ∃ L : List (ℕ × ℕ), out₁ = L++out ∧ L.length = n ∧ ∀ l < n, ∃ B, Val D (k0+(n-1-l)) (L.getD l (0,0)) B := by
  have e1 : Nat.shiftLeft 6144 d = 6144*2^d := by show 6144 <<< d = _; rw [Nat.shiftLeft_eq]
  rw [e1, Pan.walk_eq _ _ _ _ _ _ _ _ hS.2.1 hS.2.2.1, min_eq_left hS.1] at hw
  exact Pan.run_ok (I := fun l e => Big D (k0+l) e) (Q := fun l x => ∃ B, Val D (k0+l) x B) (c_step_ok h hs hS hP) hI n le_rfl hw

/-- the state in front of a segment -/
theorem start_ok (h : D.Good) (hs : Sizes D) (hg : Geo D) {j e : ℕ} (hj : j ≤ m+1) (he : (if j = 0 then D.ex 0+112 else D.ex (j-1)+36) ≤ e) : Big D (D.K j) e := by
  have h00 : |(0:ℝ)| ≤ 1 := by norm_num
  have hA := at_of h h00
  have g1 := hg.left
  rw [Big]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; rw [if_pos rfl, ex_eq (by omega)] at he
    have hx : mesh (D.K 0)-ctr D 0 = -(1361/135) := by
      have e2 : D.C 0 = D.c 0 := (c_eq (D := D) 0).symm
      rw [c_K_zero, mesh, ctr, e2, Nat.cast_sub (by omega)]; push_cast; ring
    have h1 := mass_lo hs h00 hA 0 0 (y := mesh (D.K 0))
    rw [hx] at h1
    have h2 : (1:ℝ)/2^76*(1/5) ≤ exp (-((-(1361/135))^2/2)-0.2701*|(-(1361/135):ℝ)|) := by
      refine e53.trans (exp_le_exp.mpr ?_); rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
    have h3 : (2:ℝ)^(D.sh 0)*2^112 ≤ 2^e := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) he
    have h4 : (0:ℝ) < 2^(D.sh 0) := by positivity
    calc (1:ℝ)/32 ≤ 2^112/2^20*(1/2^16*0.187*(1/2^76*(1/5))) := by norm_num
      _ = 2^(D.sh 0)*2^112/2^20*(2^0/2^16*0.187/2^(D.sh 0)*(1/2^76*(1/5))) := by field_simp; (try ring)
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right h3 (by positivity)) ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1) (by positivity) (by positivity)
  · rw [if_neg (by omega), ex_eq (by omega)] at he
    have hx : mesh (D.K j)-ctr D ⟨j-1, by omega⟩ = 0 := by
      have e2 : D.C ⟨j-1, by omega⟩ = D.c (j-1) := (c_eq' _).symm
      rw [K_mid h0 hj, mesh, ctr, e2]; ring
    have h1 := mass_lo hs h00 hA ⟨j-1, by omega⟩ 0 (y := mesh (D.K j))
    rw [hx] at h1
    simp only [abs_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero, mul_one] at h1
    set q := D.sh ⟨j-1, by omega⟩
    have h3 : (2:ℝ)^q*2^36 ≤ 2^e := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) he
    have h4 : (0:ℝ) < 2^q := by positivity
    calc (1:ℝ)/32 ≤ 2^36/2^20*(1/2^16*0.187) := by norm_num
      _ = 2^q*2^36/2^20*(1/2^16*0.187/2^q) := by field_simp; (try ring)
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right h3 (by positivity)) (by simpa using h1) (by positivity) (by positivity)

/-- **Layer 4** -/
theorem solve_layer : SolveLayer := by
  intro m D g p j s a b a' b' e qs bs out h hf hs hj hsf hS hS' hw
  have hg : Geo D := ⟨hf.left, hf.right, hf.gaps, hf.exponents⟩
  obtain ⟨hP, hP'⟩ := places h hg hj hsf
  obtain ⟨e₀, q₀, b₀, hst, he⟩ := hsf.st
  have hI := start_ok h hs hg hj he
  rw [hst] at hw
  rcases h1 : Pan.walk s.b.hm s.b.t0 (dep m j) s.b.n (Nat.shiftLeft 6144 (dep m j)) a b 0 0 (.ok e₀ q₀ b₀ []) with _ | ⟨e₁, q₁, b₁, out₁⟩
  · rw [h1] at hw; cases hw
  rw [h1] at hw
  replace hw : Pan.walk s.b'.hm s.b'.t0 (dep m j) s.b'.n (Nat.shiftLeft 6144 (dep m j)) a' b' 0 0 (.ok e₁ q₁ b₁ out₁) = .ok e qs bs out := hw
  obtain ⟨hI1, L, hL, hLn, hLv⟩ := block_ok h hs hS hP (by rw [hsf.start]; exact hI) h1
  rw [List.append_nil] at hL; subst hL
  have hstop := hsf.stop; have hstart := hsf.start
  -- all results in one list
  have key : out.length = D.K (j+1)-D.K j ∧ ∀ l < out.length, ∃ B, Val D (D.K (j+1)-1-l) (out.getD l (0,0)) B := by
    rcases Nat.eq_zero_or_pos s.b'.n with hn | hn
    · rw [hn] at hw
      have h2 := Pan.walk_eq s.b'.hm s.b'.t0 6144 (dep m j) 0 a' b' (.ok e₁ q₁ b₁ out₁) hS'.2.1 hS'.2.2.1
      rw [show 6144*2^(dep m j) = Nat.shiftLeft 6144 (dep m j) from (Nat.shiftLeft_eq _ _).symm, hw, Nat.zero_min] at h2
      injection h2 with _ _ _ h3
      rw [h3]; refine ⟨by omega, fun l hl => ?_⟩
      have := hLv l (by omega); rwa [show s.b.k0+(s.b.n-1-l) = D.K (j+1)-1-l by omega] at this
    · have hk : s.b'.k0 = s.b.k0+s.b.n := by rcases hsf.mid with h | h; · omega
                                             · exact h
      obtain ⟨_, L', hL', hLn', hLv'⟩ := block_ok h hs hS' hP' (by rw [hk]; exact hI1) hw
      have hlen : out.length = s.b'.n+s.b.n := by rw [hL', List.length_append, hLn, hLn']
      refine ⟨by omega, fun l hl => ?_⟩
      rcases Nat.lt_or_ge l s.b'.n with h2 | h2
      · have := hLv' l h2
        rw [hL', List.getD_append _ _ _ _ (by omega)]
        rwa [show s.b'.k0+(s.b'.n-1-l) = D.K (j+1)-1-l by omega] at this
      · have := hLv (l-s.b'.n) (by omega)
        rw [hL', List.getD_append_right _ _ _ _ (by omega), hLn']
        rwa [show s.b.k0+(s.b.n-1-(l-s.b'.n)) = D.K (j+1)-1-l by omega] at this
  obtain ⟨hlen, hall⟩ := key
  have hall' : ∀ k, ∃ B, D.K j ≤ k → k < D.K (j+1) → Val D k (out.getD (D.K (j+1)-1-k) (0,0)) B := by
    intro k
    by_cases hk : D.K j ≤ k ∧ k < D.K (j+1)
    · obtain ⟨B, hB⟩ := hall (D.K (j+1)-1-k) (by omega)
      rw [show D.K (j+1)-1-(D.K (j+1)-1-k) = k by omega] at hB
      exact ⟨B, fun _ _ => hB⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose B hB using hall'
  have hB' : ∀ n < out.length, Val D (D.K (j+1)-1-n) (out.getD n (0,0)) (B (D.K (j+1)-1-n)) := by
    intro n hn
    have := hB (D.K (j+1)-1-n) (by omega) (by omega)
    rwa [show D.K (j+1)-1-(D.K (j+1)-1-n) = n by omega] at this
  have e1 : ∀ x : ℝ, 540*(x/540-60+60) = x := fun x => by ring
  refine ⟨fun k v => aeval v (B k)/2^104/540-60, hlen, fun n hn => ?_, fun n hn => ?_, fun k v hv h1 h2 => (hB k h1 h2).range v hv,
    fun k v hv h1 h2 => (hB k h1 h2).close v hv, fun k v hv h1 h2 => (hB k h1 h2).near v hv⟩
  · exact ⟨_, (hB' n hn).pol, fun v _ => by beta_reduce; rw [e1, sub_self, abs_zero]⟩
  · exact (hB' n hn).sq.congr fun v _ => by beta_reduce; rw [e1]
end PanPlan
end
