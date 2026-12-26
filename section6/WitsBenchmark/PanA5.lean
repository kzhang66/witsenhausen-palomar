/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanA4

@[expose] public section

/-! Lane A, file 5: one site, the exponential at a node, and the powers of a node. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs RC Pol N0 one e0 ep SC ic ia pkz combC site Nd Gr G1 G2 grades pows moms arg hexp sqs hr EC expL expW exp12)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)

/-! ### One site -/
theorem ic_one (c : ℤ) : ic (2^104) c = c := by
  have h : ∀ n : ℕ, n <<< 104/2^104 = n := fun n => by rw [Nat.shiftLeft_eq]; exact Nat.mul_div_cancel _ (by positivity)
  cases c with
  | ofNat n => show (((n <<< 104/2^104:ℕ)):ℤ) = _; rw [h]; rfl
  | negSucc n => show -((((n+1) <<< 104/2^104:ℕ)):ℤ) = _; rw [h]; rfl
theorem combC_one {β : Type} (z : β) (Ts : List ℕ) (cs : List ℤ) (k : ℕ → β) : combC z Ts cs k = Pan.dotI (2^104) cs Ts 0 0 fun P N => Pan.red Pan.T4 Pan.M4 104 z (Nat.sub (Nat.add P Pan.B4) N) k := by
  have h : (nat_lit 20282409603651670423947251286016) = 2^104 := by norm_num
  unfold combC; rw [h]

/-- a node in numbers: Chebyshev values up to 2 units and sizes at most 128 -/
structure NodeN (n : Nd) (z w : ℝ) (Z : ℕ → ℝ) : Prop where
  len : n.t.length = 11
  t : ∀ k < 11, |(n.t.getD k 0:ℝ)/2^104-cheb k z| ≤ 2/2^104
  a : |(n.a:ℝ)/2^104-((1-z)/10+1/16)| ≤ 1/2^104
  b : |(n.b:ℝ)/2^104-((1+z)/10+1/16)| ≤ 1/2^104
  q : |(n.q:ℝ)/2^104-w| ≤ 1/2^104
  hz : |z| ≤ 1.15
  Z : ∀ k < 11, |cheb k z| ≤ Z k ∧ Z k ≤ 112

theorem ia_node {t : List ℤ} (hl : t.length = 11) (h : ∀ k < 11, |(t.getD k 0:ℝ)| ≤ 113*2^104) : ia (2^104) t ≤ 2^129 := by
  have : ∀ c ∈ t, |ic (2^104) c| ≤ 113*2^104 := fun c hc => by
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hc
    have := h k (by omega); rw [List.getD_eq_getElem _ _ hk] at this
    rw [ic_one]; exact_mod_cast this
  refine (ia_le (by norm_num) this).trans ?_
  rw [hl]; norm_num

/-- signal of a site from the values `V` -/
theorem comb_site {n : Nd} {z w : ℝ} {Z : ℕ → ℝ} (hn : NodeN n z w Z) {V : List ℕ} (hl : V.length ≤ 11) {f : ℕ → ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hV : ∀ k < V.length, ∃ c, Is (V.getD k 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f k v-c v| ≤ e/2^104 ∧ |c v| ≤ 1) :
    Runs (fun _ z k => combC z V n.t k) fun Y => Near Y (fun v => ∑ k ∈ range V.length, cheb k z*f k v) ((∑ k ∈ range 11, Z k)*e+46) := by
  have : ∀ k, ∃ c, k < V.length → Is (V.getD k 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f k v-c v| ≤ e/2^104 ∧ |c v| ≤ 1 := fun k => by
    by_cases hk : k < V.length
    · obtain ⟨c,h⟩ := hV k hk; exact ⟨c,fun _ => h⟩
    · exact ⟨0,fun h => absurd h hk⟩
  choose c hc using this
  have ht : ∀ k < 11, |(n.t.getD k 0:ℝ)| ≤ 113*2^104 := fun k hk => by
    have h1 := hn.t k hk; have h2 := hn.Z k hk
    have h3 : |(n.t.getD k 0:ℝ)/2^104| ≤ 113 := by
      have := abs_sub_abs_le_abs_sub ((n.t.getD k 0:ℝ)/2^104) (cheb k z)
      linarith [show (2:ℝ)/2^104 ≤ 1 by norm_num]
    rwa [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)] at h3
  have H := Pan.dot_is (2^104) (D := 20) (by norm_num) n.t (Us := V) (a := c) (fun k hk => (hc k hk).1) (P := 0) (N := 0) (q0 := 0) (by simp [pkz]) (fun k _ => rfl) (fun k => by simp) (ia_node hn.len ht)
  simp only [combC_one]
  refine H.imp fun Y ⟨s,h1,h2⟩ => ⟨s,h1,fun v hv => ?_⟩
  have h3 := h2 v hv
  rw [map_zero,zero_div,zero_add,hn.len,min_eq_right hl,abs_sub_comm,e0_eq] at h3
  have h4 : |∑ k ∈ range V.length, cheb k z*f k v-∑ k ∈ range V.length, (ic (2^104) (n.t.getD k 0):ℝ)/2^104*c k v| ≤ ((∑ k ∈ range 11, Z k)*e+22)/2^104 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun k => (Z k*e+2)/2^104) fun k hk => ?_).trans ?_)
    · have hk := mem_range.mp hk
      obtain ⟨g1,g2⟩ := (hc k hk).2 v hv
      have g3 := hn.t k (by omega); have g4 := (hn.Z k (by omega)).1
      rw [ic_one]; rw [abs_sub_comm] at g3
      generalize (n.t.getD k 0:ℝ)/2^104 = i at *
      show |cheb k z*f k v-i*c k v| ≤ (Z k*e+2)/2^104
      rw [show cheb k z*f k v-i*c k v = cheb k z*(f k v-c k v)+(cheb k z-i)*c k v by ring,add_div]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,mul_div_assoc]; exact mul_le_mul g4 g1 (abs_nonneg _) ((abs_nonneg _).trans g4)
      · rw [abs_mul]; exact (mul_le_mul g3 g2 (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
    · refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hl) fun k hk _ => ?_).trans (le_of_eq ?_)
      · have := (abs_nonneg _).trans (hn.Z k (mem_range.mp hk)).1; positivity
      · rw [← sum_div,sum_add_distrib,← sum_mul]; simp; norm_num
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h4 h3
    _ = _ := by ring

theorem BX_eq : Pan.BX = Pan.B4+N0*2^101 := by decide +kernel
/-- input of a site -/
theorem inp_site {n : Nd} {z w : ℝ} {Z : ℕ → ℝ} (hn : NodeN n z w Z) {p0 p1 : ℕ} {f0 f1 : ℝ → ℝ} {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 2^30) (h0 : Near p0 f0 e) (h1 : Near p1 f1 e)
    (b0 : ∀ v : ℝ, |v| ≤ 1 → |f0 v| ≤ 50) (b1 : ∀ v : ℝ, |v| ≤ 1 → |f1 v| ≤ 50) :
    Runs (fun _ z k => Pan.red Pan.T4 Pan.M4 104 z (Nat.sub (Nat.add (Nat.add (Nat.mul p0 n.a) (Nat.mul p1 n.b)) Pan.BX)
      (Nat.add (Nat.mul N0 (Nat.add n.a n.b)) (Nat.shiftLeft (Nat.add p0 p1) 100))) k) fun Y => Near Y (fun v => ((1-z)*f0 v+(1+z)*f1 v)/2/5) (0.23*e+126) := by
  obtain ⟨c0,⟨p,hp,hpd,hpa⟩,g0⟩ := h0
  obtain ⟨c1,⟨q,hq,hqd,hqa⟩,g1⟩ := h1
  have hz := abs_le.mp hn.hz
  have bn : ∀ {m : ℕ} {y : ℝ}, |(m:ℝ)/2^104-(y/10+1/16)| ≤ 1/2^104 → |y| ≤ 2.15 → (m:ℤ) ≤ 2^104 := fun {m y} h hy => by
    have h1 := (abs_le.mp h).2; have h2 := (abs_le.mp hy).2
    have : (m:ℝ)/2^104 ≤ 1 := by linarith [show (1:ℝ)/2^104 ≤ 1/100 by norm_num]
    rw [div_le_one (by positivity)] at this; exact_mod_cast this
  have ba := bn hn.a (abs_le.mpr ⟨by linarith,by linarith⟩)
  have bb := bn hn.b (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h := Pan.lin_is Pan.rc4 (P := p0*n.a+p1*n.b+N0*2^101) (N := N0*(n.a+n.b)+(p0+p1)*2^100) (d := 20)
    (q := Polynomial.C ((n.a:ℤ)-2^100)*p+Polynomial.C ((n.b:ℤ)-2^100)*q) ?_ (by norm_num) (fun k hk => ?_) fun k => ?_
  · have e1 : Nat.add (Nat.add (Nat.mul p0 n.a) (Nat.mul p1 n.b)) Pan.BX = Nat.add (p0*n.a+p1*n.b+N0*2^101) Pan.B4 := by
      rw [BX_eq]; show p0*n.a+p1*n.b+(Pan.B4+N0*2^101) = p0*n.a+p1*n.b+N0*2^101+Pan.B4; ring
    have e2 : Nat.add (Nat.mul N0 (Nat.add n.a n.b)) (Nat.shiftLeft (Nat.add p0 p1) 100) = N0*(n.a+n.b)+(p0+p1)*2^100 := by
      show N0*(n.a+n.b)+(p0+p1) <<< 100 = _; rw [Nat.shiftLeft_eq]
    rw [e1,e2]
    refine h.imp fun Y ⟨c,h1,h2⟩ => ⟨c,h1,fun v hv => ?_⟩
    have h3 := h2 v hv
    have e3 : Polynomial.aeval v (Polynomial.C ((n.a:ℤ)-2^100)*p+Polynomial.C ((n.b:ℤ)-2^100)*q)/(2:ℝ)^(104+104) = ((n.a:ℝ)/2^104-1/16)*c0 v+((n.b:ℝ)/2^104-1/16)*c1 v := by
      rw [hpa,hqa,map_add,map_mul,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,pow_add]; simp only [algebraMap_int_eq,eq_intCast]; push_cast; field_simp; (try ring)
    rw [e3,abs_sub_comm,e0_eq] at h3
    have ga := hn.a; have gb := hn.b
    generalize (n.a:ℝ)/2^104 = A at *
    generalize (n.b:ℝ)/2^104 = B at *
    have k0 := g0 v hv; have k1 := g1 v hv; have l0 := b0 v hv; have l1 := b1 v hv
    have he2 : e/2^104 ≤ 1 := by rw [div_le_one (by positivity)]; exact he1.trans (by norm_num)
    have m0 : |c0 v| ≤ 51 := by have := abs_sub_abs_le_abs_sub (c0 v) (f0 v); rw [abs_sub_comm] at this; linarith
    have m1 : |c1 v| ≤ 51 := by have := abs_sub_abs_le_abs_sub (c1 v) (f1 v); rw [abs_sub_comm] at this; linarith
    have t0 : |(1-z)/10*(f0 v-c0 v)| = (1-z)/10*|f0 v-c0 v| ∨ |(1-z)/10*(f0 v-c0 v)| ≤ 0.015*(e/2^104) := by
      by_cases hh : 0 ≤ 1-z
      · left; rw [abs_mul,abs_of_nonneg (by linarith)]
      · right; rw [abs_mul,abs_of_neg (by linarith)]; exact mul_le_mul (by linarith) k0 (abs_nonneg _) (by norm_num)
    have t1 : |(1-z)/10*(f0 v-c0 v)|+|(1+z)/10*(f1 v-c1 v)| ≤ 0.23*(e/2^104) := by
      have hh : 0 ≤ e/2^104 := by positivity
      rw [abs_mul,abs_mul]
      have u0 := mul_le_mul_of_nonneg_left k0 (abs_nonneg ((1-z)/10))
      have u1 := mul_le_mul_of_nonneg_left k1 (abs_nonneg ((1+z)/10))
      have u2 : |(1-z)/10|+|(1+z)/10| ≤ 0.23 := by
        rcases abs_cases ((1-z)/10) with h | h <;> rcases abs_cases ((1+z)/10) with h' | h' <;> linarith
      have := mul_le_mul_of_nonneg_right u2 hh
      linarith
    have t2 : |(A-((1-z)/10+1/16))*c0 v| ≤ 51/2^104 := by rw [abs_mul]; exact (mul_le_mul ga m0 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have t3 : |(B-((1+z)/10+1/16))*c1 v| ≤ 51/2^104 := by rw [abs_mul]; exact (mul_le_mul gb m1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    show |((1-z)*f0 v+(1+z)*f1 v)/2/5-c v| ≤ _
    have e4 : ((1-z)*f0 v+(1+z)*f1 v)/2/5-c v = (1-z)/10*(f0 v-c0 v)+(1+z)/10*(f1 v-c1 v)-(A-((1-z)/10+1/16))*c0 v-(B-((1+z)/10+1/16))*c1 v+
      ((A-1/16)*c0 v+(B-1/16)*c1 v-c v) := by ring
    rw [e4]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans t1) t2)) t3)) h3).trans (le_of_eq ?_))
    ring
  · rw [show pkz (Polynomial.C ((n.a:ℤ)-2^100)*p+Polynomial.C ((n.b:ℤ)-2^100)*q) = ((n.a:ℤ)-2^100)*pkz p+((n.b:ℤ)-2^100)*pkz q by
      simp only [pkz,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [hp.eq,hq.eq]; ring
  · rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,hpd k hk,hqd k hk]; simp
  · rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
    have H : ∀ {m : ℕ} {c : ℤ}, (m:ℤ) ≤ 2^104 → |c| ≤ 2^124 → |((m:ℤ)-2^100)*c| ≤ 2^104*2^124 := fun {m c} hm hc => by
      rw [abs_mul]; refine mul_le_mul (abs_le.mpr ⟨?_,?_⟩) hc (abs_nonneg _) (by positivity)
      · have : (0:ℤ) ≤ m := Int.natCast_nonneg _; norm_num; linarith
      · linarith [show (0:ℤ) ≤ 2^100 by positivity]
    exact ((abs_add_le _ _).trans (add_le_add (H ba (hp.coeff_abs k)) (H bb (hq.coeff_abs k)))).trans (by norm_num)

theorem site_eq {β : Type} (bad : β) (V : List ℕ) (p0 p1 : ℕ) (n : Nd) (k : ℕ → ℕ → β) : site bad V p0 p1 n k = combC bad V n.t fun s =>
    Pan.red Pan.T4 Pan.M4 104 bad (Nat.sub (Nat.add (Nat.add (Nat.mul p0 n.a) (Nat.mul p1 n.b)) Pan.BX) (Nat.add (Nat.mul N0 (Nat.add n.a n.b)) (Nat.shiftLeft (Nat.add p0 p1) 100))) fun X => k s X := by
  cases n; rfl
/-- **a site** -/
theorem site_near {n : Nd} {z w : ℝ} {Z : ℕ → ℝ} (hn : NodeN n z w Z) {V : List ℕ} (hl : V.length ≤ 11) {f : ℕ → ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hV : ∀ k < V.length, ∃ c, Is (V.getD k 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f k v-c v| ≤ e/2^104 ∧ |c v| ≤ 1)
    {p0 p1 : ℕ} {f0 f1 : ℝ → ℝ} {e' : ℝ} (he0 : 0 ≤ e') (he1 : e' ≤ 2^30) (h0 : Near p0 f0 e') (h1 : Near p1 f1 e')
    (b0 : ∀ v : ℝ, |v| ≤ 1 → |f0 v| ≤ 50) (b1 : ∀ v : ℝ, |v| ≤ 1 → |f1 v| ≤ 50) :
    (∀ (β : Type) (bad : β) (k : ℕ → ℕ → β), site bad V p0 p1 n k = bad) ∨ ∃ s X, (∀ (β : Type) (bad : β) (k : ℕ → ℕ → β), site bad V p0 p1 n k = k s X) ∧
      Near s (fun v => ∑ k ∈ range V.length, cheb k z*f k v) ((∑ k ∈ range 11, Z k)*e+46) ∧ Near X (fun v => ((1-z)*f0 v+(1+z)*f1 v)/2/5) (0.23*e'+126) := by
  rcases comb_site hn hl he hV with h | ⟨s,h,hs⟩
  · exact Or.inl fun β bad k => (site_eq ..).trans (h β bad _)
  rcases inp_site hn he0 he1 h0 h1 b0 b1 with h' | ⟨X,h',hX⟩
  · exact Or.inl fun β bad k => (site_eq ..).trans ((h β bad _).trans (h' β bad _))
  · exact Or.inr ⟨s,X,fun β bad k => (site_eq ..).trans ((h β bad _).trans (h' β bad _)),hs,hX⟩

/-! ### The exponential -/
theorem CA_eq : Pan.CA = 2*(N0*N0)+Pan.B15 := by decide +kernel
theorem arg_is {X s L : ℕ} {a b : ℝ → ℝ} (hX : Is X 20 a) (hs : Is s 20 b) (hL : L ≤ 2^250) :
    Runs (fun _ z k => arg z L X s k) fun Y => ∃ c, Is Y 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v-((a v*a v+b v*b v)/2^11-(L:ℝ)/2^219)| ≤ ep 115 128 := by
  obtain ⟨p,hp,hpd,hpa⟩ := hX
  obtain ⟨q,hq,hqd,hqa⟩ := hs
  have hL' : (L:ℤ) ≤ 2^250 := by exact_mod_cast hL
  have hL0 : (0:ℤ) ≤ L := Int.natCast_nonneg _
  have cf : ∀ k, (p*p+q*q-Polynomial.C (L:ℤ)).coeff k = (p*p).coeff k+(q*q).coeff k-if k = 0 then (L:ℤ) else 0 := fun k => by
    rw [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C]
  have h := Pan.red_is Pan.rc15 (a := X*X+s*s+Pan.CA) (b := N0*((X+s)*2)+L) (q := p*p+q*q-Polynomial.C (L:ℤ)) (fun k hk => ?_) (fun k => ?_) ?_
  · have e1 : ∀ (β : Type) (z : β) (k : ℕ → β), arg z L X s k = Pan.red Pan.T15 Pan.M15 115 z (Nat.sub (X*X+s*s+Pan.CA) (N0*((X+s)*2)+L)) k := fun β z k => by
      have : Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul X X) (Nat.mul s s)) Pan.CA) (Nat.mul N0 (Nat.shiftLeft (Nat.add X s) 1))) L = Nat.sub (X*X+s*s+Pan.CA) (N0*((X+s)*2)+L) := by
        show X*X+s*s+Pan.CA-N0*((X+s) <<< 1)-L = X*X+s*s+Pan.CA-(N0*((X+s)*2)+L)
        rw [Nat.shiftLeft_eq,pow_one,Nat.sub_sub]
      unfold arg; rw [this]
    simp only [e1]
    refine h.imp fun Y ⟨c,h1,h2,_⟩ => ⟨c,h1,fun v hv => ?_⟩
    have := h2 v hv
    rwa [show Polynomial.aeval v (p*p+q*q-Polynomial.C (L:ℤ))/(2:ℝ)^(115+104) = (a v*a v+b v*b v)/2^11-(L:ℝ)/2^219 by
      rw [hpa,hqa,map_sub,map_add,map_mul,map_mul,Polynomial.aeval_C]; simp only [algebraMap_int_eq,eq_intCast,Int.cast_natCast]; field_simp; (try ring)] at this
  · rw [cf,Pan.mul_coeff_zero hp.deg hp.deg k hk,Pan.mul_coeff_zero hq.deg hq.deg k hk,if_neg (by omega)]; simp
  · rw [cf]
    have b1 := abs_le.mp (Pan.mul_coeff_abs hp.deg hp.coeff_abs hp.coeff_abs k)
    have b2 := abs_le.mp (Pan.mul_coeff_abs hq.deg hq.coeff_abs hq.coeff_abs k)
    rw [abs_le]; norm_num at b1 b2 hL' ⊢; constructor <;> split_ifs <;> linarith [b1.1,b1.2,b2.1,b2.2]
  · rw [show pkz (p*p+q*q-Polynomial.C (L:ℤ)) = pkz p*pkz p+pkz q*pkz q-L by simp only [pkz,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C],CA_eq]
    push_cast; rw [hp.eq,hq.eq]; ring

theorem hstep_is {a h c m : ℕ} {f g : ℝ → ℝ} (hc : c+N0*N0 = Pan.B4+m*2^104) (hm : m ≤ 2^104) (hU : Is a 23 f) (hV : Is h 23 g) :
    Runs (fun _ z k => Pan.red Pan.T4 Pan.M4 104 z (Nat.sub (Nat.add c (Nat.mul N0 (Nat.add a h))) (Nat.mul a h)) k) fun Y =>
      ∃ w, Is Y 23 w ∧ ∀ v : ℝ, |v| ≤ 1 → |w v-((m:ℝ)/2^104-f v*g v)| ≤ ep 104 120 := by
  obtain ⟨p,hp,hpd,hpa⟩ := hU
  obtain ⟨q,hq,hqd,hqa⟩ := hV
  have hm' : (m:ℤ) ≤ 2^104 := by exact_mod_cast hm
  have hm0 : (0:ℤ) ≤ m := Int.natCast_nonneg _
  obtain ⟨M,hM⟩ : ∃ M : ℤ, M = m*2^104 := ⟨_,rfl⟩
  have hMr : (M:ℝ) = m*2^104 := by rw [hM]; push_cast; ring
  have cf : ∀ k, (Polynomial.C M-p*q).coeff k = (if k = 0 then M else 0)-(p*q).coeff k := fun k => by rw [Polynomial.coeff_sub,Polynomial.coeff_C]
  refine (Pan.red_is Pan.rc4 (q := Polynomial.C M-p*q) (fun k hk => ?_) (fun k => ?_) ?_).imp fun Y ⟨w,h1,h2,_⟩ => ⟨w,h1,fun v hv => ?_⟩
  · rw [cf,Pan.mul_coeff_zero hp.deg hq.deg k hk,if_neg (by omega),sub_zero]
  · rw [cf]
    have b1 := abs_le.mp (Pan.mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k)
    rw [hM,abs_le]; norm_num at b1 hm' ⊢; constructor <;> split_ifs <;> linarith [b1.1,b1.2]
  · show ((c+N0*(a+h) : ℕ) : ℤ)-((a*h : ℕ) : ℤ) = _
    have h5 : (c:ℤ) = Pan.B4+m*2^104-N0*N0 := by have := congrArg (Nat.cast : ℕ → ℤ) hc; push_cast at this; linarith
    rw [show pkz (Polynomial.C M-p*q) = M-pkz p*pkz q by simp only [pkz,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [h5,hp.eq,hq.eq,hM]; ring
  · have := h2 v hv
    rwa [show Polynomial.aeval v (Polynomial.C M-p*q)/(2:ℝ)^(104+104) = (m:ℝ)/2^104-f v*g v by
      rw [hpa,hqa,map_sub,map_mul,Polynomial.aeval_C,pow_add]; simp only [algebraMap_int_eq,eq_intCast]; rw [hMr]; field_simp; (try ring)] at this

theorem hexp_is {a : ℕ} {f : ℝ → ℝ} (ha : Is a 23 f) (hf : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1/16) {ρ : ℝ} (hρ : 1/2^104+ep 104 120+ρ/16 ≤ ρ) :
    ∀ {cs : List ℕ} {ws : List ℝ}, List.Forall₂ (EC (1/2^104)) cs ws → ∀ {h : ℕ} {g g' : ℝ → ℝ}, Is h 23 g' → (∀ v : ℝ, |v| ≤ 1 → |g v-g' v| ≤ ρ) →
      Runs (fun _ z k => hexp z a cs h k) fun Y => ∃ c, Is Y 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |hr (f v) ws (g v)-c v| ≤ ρ := by
  intro cs ws hcs
  induction hcs with
  | nil => intro h g g' hh hg; exact Runs.ret ⟨g',hh,hg⟩
  | @cons c w cs ws hc _ ih =>
    intro h g g' hh hg
    obtain ⟨m,h1,h2,h3,-⟩ := hc
    refine (hstep_is h1 h2 ha hh).bind (f := fun h _ z k => hexp z a cs h k) fun Y ⟨w',hw,hw'⟩ => ?_
    refine ih (g := fun v => w-f v*g v) hw fun v hv => ?_
    have k1 := hw' v hv; have k2 := hf v hv; have k3 := hg v hv
    rw [show w-f v*g v-w' v = (w-m/2^104)-f v*(g v-g' v)-(w' v-(m/2^104-f v*g' v)) by ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h3 ?_)) k1).trans (?_ : 1/2^104+ρ/16+ep 104 120 ≤ ρ))
    · rw [abs_mul]; exact (mul_le_mul k2 k3 (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
    · linarith

theorem hr_exp16 {a : ℝ} (ha : |a| ≤ 1/16) : |Real.exp (-a)-hr a expW (1/479001600)| ≤ 3/2^86 := by
  have h := Real.exp_bound (x := -a) (n := 13) (by rw [abs_neg]; linarith) (by norm_num)
  have e : hr a expW (1/479001600) = ∑ m ∈ range 13, (-a)^m/(Nat.factorial m) := by
    simp [hr,expW,sum_range_succ,Nat.factorial]; ring
  rw [e]; refine h.trans ?_
  have h2 : |(-a)|^13 ≤ (1/16)^13 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg]; exact ha) 13
  calc _ ≤ (1/16:ℝ)^13*((Nat.succ 13:ℕ)/((Nat.factorial 13 : ℕ)*(13:ℕ))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]
theorem exp12_is : Is exp12 0 (fun _ => ((2^104/479001600:ℕ):ℝ)/2^104) := by
  have h : ∀ k, (Polynomial.C ((2^104/479001600:ℕ):ℤ)).coeff k = if k = 0 then ((2^104/479001600:ℕ):ℤ) else 0 := fun k => Polynomial.coeff_C
  refine ⟨Polynomial.C ((2^104/479001600:ℕ):ℤ),⟨fun k hk => ?_,fun k => ?_,fun k => ?_,?_⟩,fun k hk => ?_,fun v => ?_⟩
  · rw [h,if_neg (by omega)]
  · rw [h]; split_ifs <;> norm_num
  · rw [h]; split_ifs <;> norm_num
  · rw [pkz,Polynomial.eval_C]; exact_mod_cast (show exp12 = 2^104/479001600+N0 by decide +kernel)
  · rw [h,if_neg (by omega)]
  · rw [Polynomial.aeval_C,algebraMap_int_eq,eq_intCast,Int.cast_natCast]

/-- **`exp (-α)`** -/
theorem exp_is {a : ℕ} {f α : ℝ → ℝ} (ha : Is a 23 f) (hα : ∀ v : ℝ, |v| ≤ 1 → |α v| ≤ 0.06) (hf : ∀ v : ℝ, |v| ≤ 1 → |α v-f v| ≤ 2/3/2^84) :
    Runs (fun _ z k => hexp z a expL exp12 k) fun Y => ∃ c, Is Y 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |exp (-α v)-c v| ≤ 1/2^82 := by
  have hf' : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1/16 := fun v hv => by
    have := abs_sub_abs_le_abs_sub (f v) (α v); rw [abs_sub_comm] at this
    linarith [hα v hv,hf v hv,show (2:ℝ)/3/2^84 ≤ 1/1000 by norm_num]
  refine (hexp_is ha hf' (ρ := 1.61/2^84) (by unfold ep; norm_num) Pan.expL_ok (g := fun _ => 1/479001600) (exp12_is.mono (by norm_num)) fun v _ => by norm_num [abs_le]).imp
    fun Y ⟨c,h1,h2⟩ => ⟨c,h1,fun v hv => ?_⟩
  have k1 := h2 v hv; have k2 := hr_exp16 (hf' v hv); have k3 := hf v hv
  have k4 : |exp (-α v)-exp (-f v)| ≤ 1.1*(2/3/2^84) := by
    have e : exp (-α v)-exp (-f v) = exp (-f v)*(exp (f v-α v)-1) := by rw [mul_sub,← exp_add]; ring_nf
    have l1 : exp (-f v) ≤ 1.07 := by
      have h5 := (abs_le.mp (hf' v hv)).1
      have : exp (-f v) ≤ exp (1/16) := exp_le_exp.mpr (by linarith)
      have h6 := Real.abs_exp_sub_one_sub_id_le (x := 1/16) (by norm_num [abs_le])
      have := (abs_le.mp h6).2; norm_num at this ⊢; linarith
    have l2 : |exp (f v-α v)-1| ≤ 1.02*(2/3/2^84) := by
      have h7 : |f v-α v| ≤ 2/3/2^84 := by rw [abs_sub_comm]; exact k3
      have h8 := Real.abs_exp_sub_one_sub_id_le (x := f v-α v) (h7.trans (by norm_num))
      have h9 : (f v-α v)^2 ≤ 0.02*(2/3/2^84) := by
        rw [← sq_abs,pow_two]; exact mul_le_mul (h7.trans (by norm_num)) h7 (abs_nonneg _) (by norm_num)
      have := abs_add_le (exp (f v-α v)-1-(f v-α v)) (f v-α v)
      rw [sub_add_cancel] at this; linarith
    rw [e,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul l1 l2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e : exp (-α v)-c v = (exp (-α v)-exp (-f v))+(exp (-f v)-hr (f v) expW (1/479001600))+(hr (f v) expW (1/479001600)-c v) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k4 k2)) k1).trans (by norm_num))

/-- **repeated squaring**, error relative to `max 1 f` -/
theorem sqs_is (n : ℕ) : ∀ {U : ℕ} {f g : ℝ → ℝ} {δ : ℝ}, Is U 23 g → 0 ≤ δ → (∀ v : ℝ, |v| ≤ 1 → 0 ≤ f v ∧ |f v-g v| ≤ δ*max 1 (f v)) →
    (2+1/2^40)^n*(δ+ep 104 120) ≤ 1/2^40 →
    Runs (fun _ z k => sqs z n U k) fun Y => ∃ c, Is Y 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f v^(2^n)-c v| ≤ (2+1/2^40)^n*(δ+ep 104 120)*max 1 (f v^(2^n)) := by
  have hep : 0 ≤ ep 104 120 := by unfold ep; positivity
  induction n with
  | zero =>
    intro U f g δ hU hδ hf _
    refine Runs.ret ⟨g,hU,fun v hv => ?_⟩
    have := (hf v hv).2
    rw [pow_zero,pow_zero,pow_one,one_mul]
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (le_max_left _ _)))
  | succ n ih =>
    intro U f g δ hU hδ hf h1
    have h3 : (1:ℝ) ≤ (2+1/2^40)^(n+1) := one_le_pow₀ (by norm_num)
    have hs : δ+ep 104 120 ≤ 1/2^40 := (le_mul_of_one_le_left (by positivity) h3).trans h1
    have hd : δ*δ ≤ 1/2^40*δ := mul_le_mul_of_nonneg_right (by linarith) hδ
    set δ' := 2*δ+δ*δ+ep 104 120 with hδ'
    have hk : (2+1/2^40)^n*(δ'+ep 104 120) ≤ (2+1/2^40)^(n+1)*(δ+ep 104 120) := by
      rw [show (2+1/2^40:ℝ)^(n+1) = (2+1/2^40)^n*(2+1/2^40) from pow_succ _ _,mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 0 ≤ 1/2^40*ep 104 120 := by positivity
      rw [hδ']; linarith
    refine (Pan.mr_is hU hU).bind (f := fun h _ z k => sqs z n h k) fun Y ⟨c,h4,h5⟩ => ?_
    refine (ih (f := fun v => f v*f v) (δ := δ') h4 (by positivity) (fun v hv => ⟨mul_self_nonneg _,?_⟩) (hk.trans h1)).imp fun Y ⟨w,h6,h7⟩ => ⟨w,h6,fun v hv => ?_⟩
    · obtain ⟨p0,p1⟩ := hf v hv
      have p2 := h5 v hv
      have M : max 1 (f v*f v) = max 1 (f v)*max 1 (f v) := by
        rcases le_total (f v) 1 with h | h
        · rw [max_eq_left h,max_eq_left (mul_le_one₀ h p0 h),mul_one]
        · rw [max_eq_right h,max_eq_right (one_le_mul_of_one_le_of_one_le h h)]
      have m1 : 1 ≤ max 1 (f v) := le_max_left _ _
      have m2 : f v ≤ max 1 (f v) := le_max_right _ _
      show |f v*f v-c v| ≤ _
      rw [M]; generalize max 1 (f v) = m at *
      have q := Pan.prod_err p1 p1 (show |f v| ≤ m by rwa [abs_of_nonneg p0]) (show |f v| ≤ m by rwa [abs_of_nonneg p0])
      rw [show f v*f v-c v = (f v*f v-g v*g v)-(c v-g v*g v) by ring]
      refine (abs_sub _ _).trans ((add_le_add q p2).trans ?_)
      have : ep 104 120 ≤ ep 104 120*(m*m) := le_mul_of_one_le_right hep (one_le_mul_of_one_le_of_one_le m1 m1)
      rw [hδ']; linarith
    · have q := h7 v hv
      have e : (f v*f v)^(2^n) = f v^(2^(n+1)) := by rw [← pow_two,← pow_mul,pow_succ']
      rw [e] at q
      exact q.trans (mul_le_mul_of_nonneg_right hk (zero_le_one.trans (le_max_left _ _)))
end PanPlan.A
end
