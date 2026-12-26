/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanAssembly
public import WitsBenchmark.V14TabPiCheck

@[expose] public section

/-! Lane E, part 4: the measured polynomials follow the comparison force, and their derivatives its derivative. General lemmas. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PanPlan.Trace
/-- a polynomial with integer coefficients -/
def lip : List ℤ → ℤ
  | [] => 0
  | _::l => (l.map abs).sum+lip l
def hev (N k : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::l => a*N^l.length+k*hev N k l
def add : List ℤ → List ℤ → List ℤ
  | [],b => b
  | a::l,[] => a::l
  | a::l,b::m => (a+b)::add l m
/-- the digits of `G` without the bias, and the coefficients of the derivative -/
def dl (G : ℕ) : List ℤ := List.ofFn fun n : Fin 24 => ((G/2^(256*n.val)%2^256:ℕ):ℤ)-2^124
def dl' (G : ℕ) : List ℤ := List.ofFn fun n : Fin 23 => ((n.val+1:ℕ):ℤ)*(((G/2^(256*(n.val+1))%2^256:ℕ):ℤ)-2^124)
/-- `|E v| ≤ M` for `|v| ≤ 1` from the values at `k/N` -/
def gridT (N : ℕ) (M : ℤ) (E : List ℤ) : Prop := ∀ k < 2*N+1, 2*(N:ℤ)*(N*|hev N ((k:ℤ)-N) E|) ≤ (2*N*M-lip E)*N^E.length
instance (N : ℕ) (M : ℤ) (E : List ℤ) : Decidable (gridT N M E) := by unfold gridT; infer_instance

noncomputable section
open Real Finset
open Wits.Gaussian.V14.Interpolation (pin)
def ev : List ℤ → ℝ → ℝ
  | [],_ => 0
  | a::l,t => a+t*ev l t
theorem ev_add (a b : List ℤ) (t : ℝ) : ev (add a b) t = ev a t+ev b t := by
  induction a generalizing b with
  | nil => simp [add,ev]
  | cons a l ih =>
    cases b with
    | nil => simp [add,ev]
    | cons b m => simp only [add,ev,ih]; push_cast; ring
theorem ev_ofFn (n : ℕ) (f : Fin n → ℤ) (v : ℝ) : ev (List.ofFn f) v = ∑ i, (f i:ℝ)*v^i.val := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [List.ofFn_succ,ev,ih,Fin.sum_univ_succ,mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring
theorem ev_abs {v : ℝ} (hv : |v| ≤ 1) (l : List ℤ) : |ev l v| ≤ ((l.map abs).sum:ℤ) := by
  induction l with
  | nil => simp [ev]
  | cons a l ih =>
    rw [ev,List.map_cons,List.sum_cons]; push_cast
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (by exact_mod_cast ih)
theorem ev_lip {v w : ℝ} (hv : |v| ≤ 1) (hw : |w| ≤ 1) (l : List ℤ) : |ev l v-ev l w| ≤ |v-w| *(lip l:ℤ) := by
  induction l with
  | nil => simp [ev,lip]
  | cons a l ih =>
    have e : ev (a::l) v-ev (a::l) w = (v-w)*ev l v+w*(ev l v-ev l w) := by rw [ev,ev]; ring
    rw [e,lip]; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast ev_abs hv l) (abs_nonneg _)) ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans ih
theorem hev_eq {N k : ℤ} (hN : (N:ℝ) ≠ 0) (l : List ℤ) : (hev N k l:ℝ)*N = ev l (k/N)*N^l.length := by
  induction l with
  | nil => simp [hev,ev]
  | cons a l ih =>
    rw [hev,ev,List.length_cons,pow_succ]; push_cast
    have : ((a:ℝ)*N^l.length+k*hev N k l)*N = a*N^l.length*N+k*(hev N k l*N) := by ring
    rw [this,ih]
    field_simp
    (try ring)
theorem grid_ok {N : ℕ} {M : ℤ} {E : List ℤ} (hN : 0 < N) (h : gridT N M E) {v : ℝ} (hv : |v| ≤ 1) : |ev E v| ≤ M := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨v₁,v₂⟩ := abs_le.mp hv
  set r := round (v*N) with hr
  have h₁ : |v*N-r| ≤ 1/2 := abs_sub_round _
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₁
  have r₁ : -(N:ℤ) ≤ r := by
    have : (-(N:ℝ)-1:ℝ) < r := by nlinarith
    have : (-(N:ℤ)-1:ℤ) < r := by exact_mod_cast this
    omega
  have r₂ : r ≤ N := by
    have : (r:ℝ) < N+1 := by nlinarith
    have : r < (N:ℤ)+1 := by exact_mod_cast this
    omega
  have h₂ := h (r+N).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega),add_sub_cancel_right] at h₂
  have hw : |(r:ℝ)/N| ≤ 1 := by
    rw [abs_div,abs_of_pos hN',div_le_one hN',abs_le]
    exact ⟨by exact_mod_cast r₁,by exact_mod_cast r₂⟩
  have h₃ : |v-r/N| *(2*N) ≤ 1 := by
    have : v-r/N = (v*N-r)/N := by field_simp
    rw [this,abs_div,abs_of_pos hN']
    have : |v*N-r| /N*(2*N) = 2*|v*N-r| := by field_simp; (try ring)
    rw [this]; linarith
  have h₄ := ev_lip hv hw E
  have h₅ := hev_eq (N := N) (k := r) (by exact_mod_cast hN'.ne') E
  have h₆ : (2*(N:ℝ))*(N*|(hev N r E:ℝ)|) ≤ (2*N*M-lip E)*N^E.length := by exact_mod_cast h₂
  have h₇ : N*|(hev N r E:ℝ)| = |ev E (r/N)| *N^E.length := by
    have := congrArg abs h₅
    push_cast at this
    rw [abs_mul,abs_mul,abs_of_pos hN',abs_of_pos (pow_pos hN' _)] at this
    linarith
  rw [h₇,←mul_assoc] at h₆
  have h₈ := le_of_mul_le_mul_right h₆ (pow_pos hN' _)
  have h₉ : (0:ℝ) ≤ lip E := by
    have : ∀ l : List ℤ, 0 ≤ lip l := fun l => by
      induction l with
      | nil => simp [lip]
      | cons a l ih =>
        rw [lip]
        exact add_nonneg (List.sum_nonneg fun x hx => by obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx; exact abs_nonneg y) ih
    exact_mod_cast this E
  have k₁ := mul_le_mul_of_nonneg_right h₃ h₉
  have k₂ := mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ 2*N by positivity)
  have k₃ : |ev E v| ≤ |ev E (r/N)|+|ev E v-ev E (r/N)| := by
    have := abs_add_le (ev E (r/N)) (ev E v-ev E (r/N))
    rwa [add_sub_cancel] at this
  have k₄ := mul_le_mul_of_nonneg_left k₃ (show (0:ℝ) ≤ 2*N by positivity)
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2*N by positivity)
  linarith

theorem val_ev (G : ℕ) (v : ℝ) : val G v*2^104 = ev (dl G) v := by
  rw [dl,ev_ofFn,val,Finset.sum_range,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [dig,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  generalize ((G/2^(256*n.val)%2^256:ℕ):ℝ) = D
  ring
theorem deriv_ev (G : ℕ) (v : ℝ) : deriv (val G) v*2^104 = ev (dl' G) v := by
  have h : HasDerivAt (val G) (∑ n ∈ range 24, dig G n*(n*v^(n-1))) v := by
    unfold val
    exact HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n v).const_mul _
  rw [h.deriv,dl',ev_ofFn,Finset.sum_range_succ',Finset.sum_range,add_mul,sum_mul]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
  refine sum_congr rfl fun n _ => ?_
  rw [dig,Nat.add_sub_cancel,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  generalize ((G/2^(256*(n.val+1))%2^256:ℕ):ℝ) = D
  ring

/-! ### Sine and cosine -/
def C (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range n, (-1)^k*u^(2*k)/(2*k).factorial
def Sn (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range n, (-1)^k*u^(2*k+1)/(2*k+1).factorial
theorem taylor (n : ℕ) {u : ℝ} (hu : |u| ≤ (2*n+1)/2) : |cos u-C n u| ≤ |u|^(2*n)/(2*n).factorial*2 ∧ |sin u-Sn n u| ≤ |u|^(2*n)/(2*n).factorial*2 := by
  have hs : ∑ m ∈ range (2*n), ((u:ℂ)*Complex.I)^m/m.factorial = (C n u:ℂ)+(Sn n u:ℂ)*Complex.I := by
    clear hu
    induction n with
    | zero => simp [C,Sn]
    | succ n ih =>
      have p : ((u:ℂ)*Complex.I)^(2*n) = (-1)^n*u^(2*n) := by rw [mul_pow,pow_mul Complex.I,Complex.I_sq]; ring
      rw [show 2*(n+1) = 2*n+1+1 by ring,sum_range_succ,sum_range_succ,ih,pow_succ _ (2*n),p,C,C,Sn,Sn,sum_range_succ,sum_range_succ]
      push_cast; ring
  have hn : ‖(u:ℂ)*Complex.I‖ = |u| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have h := Complex.exp_bound' (x := (u:ℂ)*Complex.I) (n := 2*n) (by
    rw [hn,div_le_iff₀ (by positivity)]; push_cast; linarith)
  rw [hs,hn,Complex.exp_mul_I] at h
  have e : Complex.cos u+Complex.sin u*Complex.I-((C n u:ℂ)+(Sn n u:ℂ)*Complex.I) = ((cos u-C n u:ℝ):ℂ)+((sin u-Sn n u:ℝ):ℂ)*Complex.I := by
    push_cast; ring
  rw [e] at h
  constructor
  · have := (Complex.abs_re_le_norm _).trans h
    simpa [Complex.cos_ofReal_re,Complex.sin_ofReal_re] using! this
  · have := (Complex.abs_im_le_norm _).trans h
    simpa [Complex.cos_ofReal_re,Complex.sin_ofReal_re] using! this
theorem cos_near (a b : ℝ) : |cos a-cos b| ≤ |a-b| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := cos) (f' := fun x => -sin x) (C := 1) (x := b) (y := a)
    (fun x _ => (hasDerivAt_cos x).hasDerivWithinAt) (fun x _ => by rw [norm_neg]; exact abs_sin_le_one x) (Set.mem_univ _) (Set.mem_univ _)
  simpa using h
theorem sin_near (a b : ℝ) : |sin a-sin b| ≤ |a-b| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := sin) (f' := fun x => cos x) (C := 1) (x := b) (y := a)
    (fun x _ => (hasDerivAt_sin x).hasDerivWithinAt) (fun x _ => abs_cos_le_one x) (Set.mem_univ _) (Set.mem_univ _)
  simpa using h
/-- anchor values: `u` is a decimal near the angle -/
theorem anchor {a u c s : ℝ} (h : |a-u| ≤ 1e-13) (hu : |u| ≤ 1.6) (hc : |C 10 u-c| ≤ 1e-12) (hs : |Sn 10 u-s| ≤ 1e-12) : |cos a-c| ≤ 1e-11 ∧ |sin a-s| ≤ 1e-11 := by
  obtain ⟨t₁,t₂⟩ := taylor 10 (u := u) (hu.trans (by norm_num))
  have hp : |u|^(2*10)/((2*10).factorial:ℝ)*2 ≤ 1e-13 := by
    have := pow_le_pow_left₀ (abs_nonneg u) hu (2*10)
    have hf : (((2*10).factorial:ℕ):ℝ) = 2432902008176640000 := by norm_num [Nat.factorial]
    rw [hf]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this (by norm_num)) (by norm_num)).trans ?_
    norm_num
  have h₁ := cos_near a u
  have h₂ := sin_near a u
  have h₁ := abs_le.mp (h₁.trans h)
  have h₂ := abs_le.mp (h₂.trans h)
  have t₁ := abs_le.mp (t₁.trans hp)
  have t₂ := abs_le.mp (t₂.trans hp)
  have hc := abs_le.mp hc
  have hs := abs_le.mp hs
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,t₁.1,t₁.2,t₂.1,t₂.2,hc.1,hc.2,hs.1,hs.2]

/-- the eight Taylor coefficients of `K sin (θ+B v)` -/
def coef (K s c b : ℝ) : Fin 8 → ℝ := ![K*s,K*(c*b),-(K*(s*b^2/2)),-(K*(c*b^3/6)),K*(s*b^4/24),K*(c*b^5/120),-(K*(s*b^6/720)),-(K*(c*b^7/5040))]
theorem expand {θ B s c b K v : ℝ} {τ : Fin 8 → ℤ} (hv : |v| ≤ 1) (hs : |sin θ-s| ≤ 1e-11) (hc : |cos θ-c| ≤ 1e-11) (hB : |B-b| ≤ 1e-13) (hb : |b| ≤ 0.13)
    (hK : 0 ≤ K) (hτ : ∀ i, |coef K s c b i-τ i| ≤ 1) : |K*sin (θ+B*v)-ev (List.ofFn τ) v| ≤ K*1e-10+8 := by
  have hbv : |b*v| ≤ 0.13 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hb
  obtain ⟨t₁,t₂⟩ := taylor 4 (u := b*v) (hbv.trans (by norm_num))
  have hp : |b*v|^(2*4)/((2*4).factorial:ℝ)*2 ≤ 1e-11 := by
    have := pow_le_pow_left₀ (abs_nonneg (b*v)) hbv (2*4)
    have hf : (((2*4).factorial:ℕ):ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hf]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this (by norm_num)) (by norm_num)).trans ?_
    norm_num
  have hd : |B*v-b*v| ≤ 1e-13 := by rw [←sub_mul,abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hB
  have c₁ : |cos (B*v)-C 4 (b*v)| ≤ 1.1e-11 := by
    have := abs_sub_le (cos (B*v)) (cos (b*v)) (C 4 (b*v))
    have := cos_near (B*v) (b*v)
    linarith
  have s₁ : |sin (B*v)-Sn 4 (b*v)| ≤ 1.1e-11 := by
    have := abs_sub_le (sin (B*v)) (sin (b*v)) (Sn 4 (b*v))
    have := sin_near (B*v) (b*v)
    linarith
  have hS := abs_sin_le_one θ
  have hC := abs_cos_le_one θ
  have hs' : |s| ≤ 1.1 := by
    have := abs_sub_abs_le_abs_sub s (sin θ)
    rw [abs_sub_comm] at this; linarith
  have hc' : |c| ≤ 1.1 := by
    have := abs_sub_abs_le_abs_sub c (cos θ)
    rw [abs_sub_comm] at this; linarith
  have m₁ : |sin (θ+B*v)-(s*C 4 (b*v)+c*Sn 4 (b*v))| ≤ 1e-10 := by
    have e : sin (θ+B*v)-(s*C 4 (b*v)+c*Sn 4 (b*v)) = ((sin θ-s)*cos (B*v)+s*(cos (B*v)-C 4 (b*v)))+((cos θ-c)*sin (B*v)+c*(sin (B*v)-Sn 4 (b*v))) := by
      rw [sin_add]; ring
    rw [e]
    have p₁ := mul_le_mul hs (abs_cos_le_one (B*v)) (abs_nonneg _) (by norm_num)
    have p₂ := mul_le_mul hs' c₁ (abs_nonneg _) (by norm_num)
    have p₃ := mul_le_mul hc (abs_sin_le_one (B*v)) (abs_nonneg _) (by norm_num)
    have p₄ := mul_le_mul hc' s₁ (abs_nonneg _) (by norm_num)
    rw [←abs_mul] at p₁ p₂ p₃ p₄
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    norm_num at p₁ p₂ p₃ p₄ ⊢
    linarith
  have e₁ : K*(s*C 4 (b*v)+c*Sn 4 (b*v))-ev (List.ofFn τ) v = ∑ i, (coef K s c b i-τ i)*v^i.val := by
    rw [ev_ofFn,←sub_eq_zero]
    simp only [Fin.sum_univ_eight]
    rw [show ((0:Fin 8):ℕ) = 0 from rfl,show ((1:Fin 8):ℕ) = 1 from rfl,show ((2:Fin 8):ℕ) = 2 from rfl,show ((3:Fin 8):ℕ) = 3 from rfl,
      show ((4:Fin 8):ℕ) = 4 from rfl,show ((5:Fin 8):ℕ) = 5 from rfl,show ((6:Fin 8):ℕ) = 6 from rfl,show ((7:Fin 8):ℕ) = 7 from rfl]
    have k (x : ℕ → ℝ) : ∑ i ∈ range 4, x i = x 0+x 1+x 2+x 3 := by simp [sum_range_succ]
    have c₀ : coef K s c b 0 = K*s := rfl
    have c₁ : coef K s c b 1 = K*(c*b) := rfl
    have c₂ : coef K s c b 2 = -(K*(s*b^2/2)) := rfl
    have c₃ : coef K s c b 3 = -(K*(c*b^3/6)) := rfl
    have c₄ : coef K s c b 4 = K*(s*b^4/24) := rfl
    have c₅ : coef K s c b 5 = K*(c*b^5/120) := rfl
    have c₆ : coef K s c b 6 = -(K*(s*b^6/720)) := rfl
    have c₇ : coef K s c b 7 = -(K*(c*b^7/5040)) := rfl
    rw [C,Sn,k,k,c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇]
    norm_num [Nat.factorial]
    ring
  have m₂ : |K*(s*C 4 (b*v)+c*Sn 4 (b*v))-ev (List.ofFn τ) v| ≤ 8 := by
    rw [e₁]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (?_ : _ ≤ (1:ℝ))).trans (by simp))
    rw [abs_mul,abs_pow]
    exact mul_le_one₀ (hτ i) (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) hv)
  have m₃ := mul_le_mul_of_nonneg_left m₁ hK
  rw [←abs_of_nonneg hK,←abs_mul,abs_of_nonneg hK,mul_sub] at m₃
  have := abs_sub_le (K*sin (θ+B*v)) (K*(s*C 4 (b*v)+c*Sn 4 (b*v))) (ev (List.ofFn τ) v)
  linarith

/-! ### The two statements -/
theorem follows_of {x₀ h u s c b : ℝ} {G N : ℕ} {τ : Fin 8 → ℤ} (hu : |π/2*x₀-u| ≤ 1e-13) (hu' : |u| ≤ 1.6) (hs : |C 10 u-s| ≤ 1e-12) (hc : |Sn 10 u-(-c)| ≤ 1e-12)
    (hB : |π/2*h-b| ≤ 1e-13) (hb : |b| ≤ 0.13) (hτ : ∀ i, |coef (2^104*2.24e-7) s c b i-τ i| ≤ 1) (hN : 0 < N)
    (hg : gridT N 20282409000000000000000 (add (dl G) (List.ofFn τ))) : Follows x₀ h G := by
  intro v hv
  obtain ⟨a₁,a₂⟩ := anchor hu hu' hs hc
  have b₁ : |sin (π/2*(1+x₀))-s| ≤ 1e-11 := by rw [show π/2*(1+x₀) = π/2*x₀+π/2 by ring,sin_add_pi_div_two]; exact a₁
  have b₂ : |cos (π/2*(1+x₀))-c| ≤ 1e-11 := by
    rw [show π/2*(1+x₀) = π/2*x₀+π/2 by ring,cos_add_pi_div_two,←abs_neg]; convert a₂ using 2; ring
  have h₁ := expand hv b₁ b₂ hB hb (by norm_num) hτ
  have h₂ := grid_ok hN hg hv
  rw [ev_add,←val_ev] at h₂
  have e : π/2*(1+(x₀+h*v)) = π/2*(1+x₀)+π/2*h*v := by ring
  rw [e]
  have hp : (0:ℝ) < 2^104 := by positivity
  have h₃ : |(val G v+2.24e-7*sin (π/2*(1+x₀)+π/2*h*v))*2^104| ≤ 1e-9*2^104 := by
    have e₂ : (val G v+2.24e-7*sin (π/2*(1+x₀)+π/2*h*v))*2^104 = (val G v*2^104+ev (List.ofFn τ) v)+
      (2^104*2.24e-7*sin (π/2*(1+x₀)+π/2*h*v)-ev (List.ofFn τ) v) := by ring
    rw [e₂]
    refine (abs_add_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
    norm_num
  rw [abs_mul,abs_of_pos hp] at h₃
  exact le_of_mul_le_mul_right h₃ hp

theorem slopes_of {x₀ h u s c b : ℝ} {G N : ℕ} {M : ℤ} {τ : Fin 8 → ℤ} (hu : |π/2*x₀-u| ≤ 1e-13) (hu' : |u| ≤ 1.6) (hs : |C 10 u-s| ≤ 1e-12) (hc : |Sn 10 u-(-c)| ≤ 1e-12)
    (hB : |π/2*h-b| ≤ 1e-13) (hb : |b| ≤ 0.13) (hh : 0 < h) (hh' : h ≤ 0.08) (hτ : ∀ i, |coef (2^104*2.24e-7*b) c (-s) b i-τ i| ≤ 1) (hN : 0 < N)
    (hM : (M:ℝ)+1e14 ≤ 1e-9*2^104*(h*pin/2)) (hb₀ : 0 ≤ b) (hg : gridT N M (add (dl' G) (List.ofFn τ))) : Slopes x₀ h G := by
  intro v hv
  obtain ⟨a₁,a₂⟩ := anchor hu hu' hs hc
  have b₁ : |cos (π/2*(1+x₀)+π/2)-(-s)| ≤ 1e-11 := by
    rw [cos_add_pi_div_two,show π/2*(1+x₀) = π/2*x₀+π/2 by ring,sin_add_pi_div_two,←abs_neg]; convert a₁ using 2; ring
  have b₂ : |sin (π/2*(1+x₀)+π/2)-c| ≤ 1e-11 := by
    rw [sin_add_pi_div_two,show π/2*(1+x₀) = π/2*x₀+π/2 by ring,cos_add_pi_div_two,←abs_neg]; convert a₂ using 2; ring
  have h₁ := expand (K := 2^104*2.24e-7*b) hv b₂ b₁ hB hb (by positivity) hτ
  have h₂ := grid_ok hN hg hv
  rw [ev_add,←deriv_ev] at h₂
  have e : π/2*(1+x₀)+π/2+π/2*h*v = π/2*(1+(x₀+h*v))+π/2 := by ring
  rw [e,sin_add_pi_div_two] at h₁
  set Y := cos (π/2*(1+(x₀+h*v)))
  have hp : (0:ℝ) < 2^104 := by positivity
  have hY : |Y| ≤ 1 := abs_cos_le_one _
  have h₃ : |(deriv (val G) v+2.24e-7*(π/2*h)*Y)*2^104| ≤ 1e-9*2^104*(h*pin/2) := by
    refine le_trans ?_ hM
    have e₂ : (deriv (val G) v+2.24e-7*(π/2*h)*Y)*2^104 = (deriv (val G) v*2^104+ev (List.ofFn τ) v)+
      (2^104*2.24e-7*b*Y-ev (List.ofFn τ) v)+2^104*2.24e-7*((π/2*h-b)*Y) := by ring
    have h₄ : |(π/2*h-b)*Y| ≤ 1e-13 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hY).trans hB
    have h₅ : |2^104*2.24e-7*((π/2*h-b)*Y)| ≤ 2^104*2.24e-7*1e-13 := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^104*2.24e-7)]
      exact mul_le_mul_of_nonneg_left h₄ (by positivity)
    rw [e₂]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₂ h₁)) h₅).trans ?_)
    have hb' := (abs_le.mp hb).2
    norm_num at hb' ⊢
    linarith
  have hr : 0 < 2/(h*pin) := div_pos (by norm_num) (mul_pos hh (by norm_num [pin]))
  have e₃ : deriv (val G) v/h*(2/pin)+2.24e-7*Y*(π/pin) = (deriv (val G) v+2.24e-7*(π/2*h)*Y)*(2/(h*pin)) := by
    have : pin ≠ 0 := by norm_num [pin]
    field_simp; (try ring)
  rw [e₃,abs_mul,abs_of_pos hr]
  rw [abs_mul,abs_of_pos hp] at h₃
  have h₆ : |deriv (val G) v+2.24e-7*(π/2*h)*Y| ≤ 1e-9*(h*pin/2) := le_of_mul_le_mul_right (h₃.trans_eq (by ring)) hp
  refine (mul_le_mul_of_nonneg_right h₆ hr.le).trans_eq ?_
  have hq : pin ≠ 0 := by norm_num [pin]
  have := hh.ne'
  field_simp; (try ring)

theorem wide_of {G N : ℕ} (hN : 0 < N) (hg : gridT N 129807421463370690703 (add (dl' G) [-138082644581660572246232])) (v : ℝ) (hv : |v| ≤ 1) :
    |deriv (val G) v/(1/5)/0.16-2.1275e-7| ≤ 2e-10 := by
  have h₂ := grid_ok hN hg hv
  rw [ev_add,←deriv_ev,ev,ev,mul_zero,add_zero] at h₂
  have h₃ := abs_le.mp h₂
  norm_num at h₃ ⊢
  rw [abs_le]
  constructor <;> linarith [h₃.1,h₃.2]
end
end PanPlan.Trace
