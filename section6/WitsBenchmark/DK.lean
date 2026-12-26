/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DI

@[expose] public section

/-! Lane D, part K: the free cut. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 4000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 norm1 SC K5)

theorem Has.val {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (h : Has U f r) : ∀ v : ℝ, |v| ≤ 1 → |PanD.val U v-f v| ≤ r := (has_val h).2
theorem At.has {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (h : At U f r) : Has U f r := by
  obtain ⟨⟨p,hp⟩,h⟩ := h
  exact ⟨p,hp,fun v hv => by rw [←hp.valD,abs_sub_comm]; exact h v hv⟩

/-- product with a constant -/
theorem mc_ok {q U : ℕ} {κ A B : ℝ} {f : ℝ → ℝ} {r : ℝ} (hq : |(q:ℝ)/2^104-κ| ≤ 1/2^104) (hq' : q ≤ 2^105) (hU : At U f r) (hκ : |κ| ≤ A) (hB : ∀ v : ℝ, |v| ≤ 1 → |val U v| ≤ B)
    (k : ℕ → Bool) : Pan.mc false q U k = false ∨ ∃ V, Pan.mc false q U k = k V ∧ At V (fun v => κ*f v) (A*r+B/2^104+24/2^104) := by
  have hq0 : |(q:ℤ)| ≤ 2^105 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hq'
  rcases red_lin Pan.rc4 false k (((Lin.of hU.1).smul q).mono ((mul_le_mul_of_nonneg_right hq0 (by positivity)).trans (by norm_num)))
    (a:=U*q+B4) (b:=N0*q) (by push_cast; ring) with h | ⟨V,h,h',h₀⟩
  · exact Or.inl h
  refine Or.inr ⟨V,h,h',fun v hv => ?_⟩
  have g := h₀ v hv
  have g₁ := hU.2 v hv
  have g₂ := hB v hv
  (try dsimp only at g ⊢)
  rw [Int.cast_natCast] at g
  have e : val V v-κ*f v = (val V v-(q:ℝ)*(2^104*val U v)/2^(104+104))+(q/2^104-κ)*val U v+κ*(val U v-f v) := by field_simp; (try ring)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g (b:=_) (d:=1/2^104*B) ?_)) (d:=A*r) ?_).trans (le_of_eq (by ring)))
  · rw [abs_mul]; exact mul_le_mul hq g₂ (abs_nonneg _) (by positivity)
  · rw [abs_mul]; exact mul_le_mul hκ g₁ (abs_nonneg _) ((abs_nonneg _).trans hκ)

set_option maxRecDepth 20000 in
theorem CA_eq : ((Pan.CA:ℕ):ℤ) = 2*(N0*N0)+Pan.B15 := by decide +kernel
set_option maxRecDepth 20000 in
theorem arg0_eq (p : ℕ) (k : ℕ → Bool) : Pan.arg false 0 p N0 k = red Pan.T15 Pan.M15 115 false (Nat.sub (p*p+N0*N0+Pan.CA) (N0*((p+N0)*2))) k := by
  unfold Pan.arg; rw [show Nat.shiftLeft (Nat.add p N0) 1 = (p+N0)*2 from Nat.shiftLeft_eq _ _]
  generalize red Pan.T15 Pan.M15 115 false = R; generalize Pan.CA = A; generalize N0 = n; exact congrArg (fun E => R E k) (Nat.sub_zero _)
theorem arg0_ok {p : ℕ} {ζ : ℝ → ℝ} (hp' : At p ζ (1/2^72)) (hζ : ∀ v : ℝ, |v| ≤ 1 → |ζ v| ≤ 2.2) (k : ℕ → Bool) : Pan.arg false 0 p N0 k = false ∨
    ∃ a, Pan.arg false 0 p N0 k = k a ∧ At a (fun v => (ζ v)^2/2048) (1/2^80) := by
  rw [arg0_eq]
  have hE : ((p*p+N0*N0+Pan.CA:ℕ):ℤ)-(N0*((p+N0)*2):ℕ) = ((p:ℤ)-N0)*((p:ℤ)-N0)+Pan.B15 := by
    rw [Nat.cast_add _ Pan.CA,CA_eq]; generalize (Pan.B15:ℤ) = B; push_cast; ring
  rcases red_mul Pan.rc15 false k (((Lin.of hp'.1).mul (Lin.of hp'.1)).mono (by norm_num)) (a:=p*p+N0*N0+Pan.CA) (b:=N0*((p+N0)*2)) hE with h | ⟨a,h,ha,ha'⟩
  · exact Or.inl h
  refine Or.inr ⟨a,h,ha,fun v hv => ?_⟩
  have g := (ha' v hv).trans (show ep 115 128 ≤ 1/2^84 by unfold ep; norm_num)
  have g₁ := hp'.2 v hv
  (try dsimp only at g g₁ ⊢)
  have g₂ := hζ v hv
  have g₃ : |val p v+ζ v| ≤ 5 := by
    have := abs_add_le (val p v-ζ v) (2*(ζ v))
    rw [show val p v-ζ v+2*(ζ v) = val p v+ζ v by ring,abs_mul,abs_two] at this
    have h₁ := g₁.trans (show (1:ℝ)/2^72 ≤ 1/2 by norm_num)
    linarith
  have e : val a v-(ζ v)^2/2048 = (val a v-2^104*val p v*(2^104*val p v)/2^(115+104))+(val p v-ζ v)*(val p v+ζ v)/2048 := by field_simp; (try ring)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add g (d:=1/2^72*5/2048) ?_).trans (by norm_num))
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2048)]
  exact div_le_div_of_nonneg_right (mul_le_mul g₁ g₃ (abs_nonneg _) (by positivity)) (by norm_num)
theorem exp12_near {a : ℝ} (ha : |a| ≤ 1/2^8) : |Pan.hr a Pan.expW (1/479001600)-Real.exp (-a)| ≤ 1/2^100 := by
  have h := Real.exp_bound (x := -a) (n := 13) (by rw [abs_neg]; linarith [show (1:ℝ)/2^8 ≤ 1 by norm_num]) (by norm_num)
  have e : Pan.hr a Pan.expW (1/479001600) = ∑ m ∈ range 13, (-a)^m / (Nat.factorial m) := by
    simp [Pan.hr, Pan.expW, sum_range_succ, Nat.factorial]; ring
  rw [e,abs_sub_comm]; refine h.trans ?_
  have h2 : |(-a)|^13 ≤ (1/2^8)^13 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg]; exact ha) 13
  calc _ ≤ (1/2^8:ℝ)^13 * ((Nat.succ 13:ℕ) / ((Nat.factorial 13 : ℕ) * (13:ℕ))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]
/-- the exponential and the squarings -/
theorem sq10_ok {a : ℕ} {ζ : ℝ → ℝ} (ha : At a (fun v => (ζ v)^2/2048) (1/2^80)) (hζ : ∀ v : ℝ, |v| ≤ 1 → |ζ v| ≤ 2.2) (k : ℕ → Bool) :
    (Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) = false ∨
    ∃ d, (Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) = k d ∧ At d (fun v => Real.exp (-((ζ v)^2/2))) (1/2^60) := by
  have u := ep_n
  have u0 := ep_pos 104 120
  have hq0 : ∀ v : ℝ, |v| ≤ 1 → |(ζ v)^2/2048| ≤ 1/2^8 := fun v hv => by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2048)]
    have : (|ζ v|)^2 ≤ (11/5)^2 := pow_le_pow_left₀ (by positivity) (by linarith [hζ v hv]) 2
    linarith [show ((11:ℝ)/5)^2/2048 ≤ 1/2^8 by norm_num,div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 2048)]
  refine Pan.hexp_ok false (Q:=fun b => b = false ∨ ∃ d, b = k d ∧ At d (fun v => Real.exp (-((ζ v)^2/2))) (1/2^60)) (Or.inl rfl) (ρ:=1/2^78) (δ:=1/2^104)
    ha.has (by positivity) (by norm_num) (fun v hv => (hq0 v hv).trans (by norm_num)) (by norm_num at u ⊢; linarith) (by positivity) Pan.expL_ok
    (Pan.exp12_ok.mono (by norm_num)) (fun v _ => by rw [abs_of_nonneg] <;> norm_num) fun Y hY _ => ?_
  have hY' : Has Y (fun v => Real.exp (-((ζ v)^2/2048))) (1/2^77) := by
    have := hY.at
    refine At.has ⟨this.1,fun v hv => ?_⟩
    exact (abs_sub_le _ _ _).trans ((add_le_add (this.2 v hv) (exp12_near (hq0 v hv))).trans (by norm_num))
  refine Pan.sqs_ok false (Q:=fun b => b = false ∨ ∃ d, b = k d ∧ At d (fun v => Real.exp (-((ζ v)^2/2))) (1/2^60)) (Or.inl rfl) (δ:=1/2^83) u 10 hY' (by positivity)
    (by norm_num) (fun v _ => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by have := sq_nonneg (ζ v); linarith)) fun Z hZ => ?_
  refine Or.inr ⟨Z,rfl,hZ.at.1,fun v hv => ?_⟩
  have := hZ.at.2 v hv
  (try dsimp only at this ⊢)
  rw [←Real.exp_nat_mul,show ((2^10:ℕ):ℝ)*-((ζ v)^2/2048) = -((ζ v)^2/2) by push_cast; ring] at this
  exact this.trans (by norm_num)
theorem K5_near : |(K5:ℝ)/2^104-1/5| ≤ 1/2^104 := by
  have c₁ : |(K5:ℝ)-2^104/5| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K5) (a:=2^104) (b:=5) (by decide +kernel) (by norm_num)
  rw [show (K5:ℝ)/2^104-1/5 = (K5-2^104/5)/2^104 by ring,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104)]
  exact div_le_div_of_nonneg_right c₁ (by positivity)
/-- the density by ten squarings -/
theorem dens_ok {P : ℕ} {ξ : ℝ → ℝ} (hP : Has P ξ (1/2^70)) (hξ : ∀ v : ℝ, |v| ≤ 1 → |ξ v| ≤ 11) (k : ℕ → Bool) :
    (Pan.mc false K5 P fun p => Pan.arg false 0 p N0 fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) = false ∨
    ∃ d, (Pan.mc false K5 P fun p => Pan.arg false 0 p N0 fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) = k d ∧
      At d (fun v => Real.exp (-((ξ v/5)^2/2))) (1/2^60) := by
  have hPv := Has.val hP
  have hPb : ∀ v : ℝ, |v| ≤ 1 → |val P v| ≤ 12 := fun v hv => by
    have := abs_sub_abs_le_abs_sub (val P v) (ξ v)
    have h₁ := (hPv v hv).trans (show (1:ℝ)/2^70 ≤ 1 by norm_num)
    linarith [hξ v hv]
  have hK : K5 ≤ 2^105 := by decide +kernel
  have hA : |(1/5:ℝ)| ≤ 1/5 := le_of_eq (abs_of_pos (by norm_num))
  have hζ : ∀ v : ℝ, |v| ≤ 1 → |ξ v/5| ≤ 2.2 := fun v hv => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 5)]; linarith [hξ v hv]
  rcases mc_ok (A:=1/5) K5_near hK hP.at hA hPb
    (fun p => Pan.arg false 0 p N0 fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) with h | ⟨p,h,hp⟩
  · exact Or.inl h
  rw [h]
  have hp' : At p (fun v => ξ v/5) (1/2^72) := ⟨hp.1,fun v hv => by
    have := hp.2 v hv; (try dsimp only at this ⊢); rw [show 1/5*ξ v = ξ v/5 by ring] at this; exact this.trans (by norm_num)⟩
  rcases arg0_ok hp' hζ (fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h k) with h₁ | ⟨a,h₁,ha⟩
  · exact Or.inl h₁
  rw [h₁]
  exact sq10_ok ha hζ k

/-! ### The velocity of a straight cut -/
theorem dotI_zeros (d : ℕ) : ∀ (cs : List ℤ) (Us : List ℕ) (P N : ℕ) (k : ℕ → ℕ → Bool), (∀ c ∈ cs, c = 0) → Pan.dotI d cs Us P N k = k P N
  | [], _, _, _, _, _ => rfl
  | _::_, [], _, _, _, _ => rfl
  | c::cs, U::Us, P, N, k, h => by
    have hc : c = Int.ofNat 0 := h c List.mem_cons_self
    subst hc
    have e : Pan.dotI d (Int.ofNat 0::cs) (U::Us) P N k = fc (Nat.div (Nat.shiftLeft 0 104) d) fun c =>
          fc (Nat.add P (Nat.mul U c)) fun P => fc (Nat.add N (Nat.mul N0 c)) fun N => Pan.dotI d cs Us P N k := rfl
    rw [e,fc_eq,fc_eq,fc_eq]
    have z : Nat.div (Nat.shiftLeft 0 104) d = 0 := by rw [show Nat.shiftLeft 0 104 = 0 from by rw [show Nat.shiftLeft 0 104 = 0*2^104 from Nat.shiftLeft_eq _ _,zero_mul]]; exact Nat.zero_div d
    rw [z]
    exact dotI_zeros d cs Us P N k fun c hc => h c (List.mem_cons_of_mem _ hc)
theorem dotI_two (d : ℕ) (c₀ c₁ : ℤ) (cs : List ℤ) (U₀ U₁ : ℕ) (Us : List ℕ) (P N : ℕ) (k : ℕ → ℕ → Bool) (h : ∀ c ∈ cs, c = 0) :
    Pan.dotI d (c₀::c₁::cs) (U₀::U₁::Us) P N k = Pan.dotI d [c₀,c₁] [U₀,U₁] P N k := by
  have e : ∀ (c : ℤ) (cs : List ℤ) (U : ℕ) (Us : List ℕ) (P N : ℕ), ∃ P' N', ∀ (cs : List ℤ) (Us : List ℕ), Pan.dotI d (c::cs) (U::Us) P N k = Pan.dotI d cs Us P' N' k := by
    intro c _ U _ P N
    cases c with
    | ofNat c => 
      refine ⟨Nat.add P (Nat.mul U (Nat.div (Nat.shiftLeft c 104) d)),Nat.add N (Nat.mul N0 (Nat.div (Nat.shiftLeft c 104) d)),fun cs Us => ?_⟩
      have e : Pan.dotI d (Int.ofNat c::cs) (U::Us) P N k = fc (Nat.div (Nat.shiftLeft c 104) d) fun c =>
          fc (Nat.add P (Nat.mul U c)) fun P => fc (Nat.add N (Nat.mul N0 c)) fun N => Pan.dotI d cs Us P N k := rfl
      rw [e,fc_eq,fc_eq,fc_eq]
    | negSucc c => 
      refine ⟨Nat.add P (Nat.mul N0 (Nat.div (Nat.shiftLeft (Nat.succ c) 104) d)),Nat.add N (Nat.mul U (Nat.div (Nat.shiftLeft (Nat.succ c) 104) d)),fun cs Us => ?_⟩
      have e : Pan.dotI d (Int.negSucc c::cs) (U::Us) P N k = fc (Nat.div (Nat.shiftLeft (Nat.succ c) 104) d) fun c =>
          fc (Nat.add P (Nat.mul N0 c)) fun P => fc (Nat.add N (Nat.mul U c)) fun N => Pan.dotI d cs Us P N k := rfl
      rw [e,fc_eq,fc_eq,fc_eq]
  obtain ⟨P₁,N₁,h₁⟩ := e c₀ [] U₀ [] P N
  obtain ⟨P₂,N₂,h₂⟩ := e c₁ [] U₁ [] P₁ N₁
  rw [h₁,h₁,h₂,h₂,dotI_zeros d cs Us _ _ k h]; rfl
theorem vel_ok {c₀ c₁ : ℤ} {cs : List ℤ} (h : ∀ c ∈ cs, c = 0) (h₀ : |c₀| ≤ 8*SC) (h₁ : |c₁| ≤ 2*SC) (Us : List ℕ) (k : ℕ → Bool) :
    Pan.comb false (N0::Pan.one::Us) 0 0 (c₀::c₁::cs) k = false ∨ ∃ w, Pan.comb false (N0::Pan.one::Us) 0 0 (c₀::c₁::cs) k = k w ∧ At w (fun _ => (c₁:ℝ)/SC) (1/2^82) := by
  have E : Pan.comb false (N0::Pan.one::Us) 0 0 (c₀::c₁::cs) k = Pan.comb false [N0,Pan.one] 0 0 [c₀,c₁] k := dotI_two _ _ _ _ _ _ _ _ _ _ h
  rw [E]
  have hN : Has N0 (fun _ => 0) 0 := (pn_N0.has).congr fun v _ => (val_N0 v).symm
  have hs : (0:ℝ) < SC := by norm_num [show SC = 800000000000000000000 from rfl]
  have ic1 : ∀ c : ℤ, ∀ n : ℕ, |c| ≤ n*SC → |Pan.ic SC c| ≤ (n+1)*2^104 := by
    intro c n hc
    have a := Pan.ic_err SC (by decide +kernel) c
    have b : |(c:ℝ)/SC| ≤ n := by
      rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]; exact_mod_cast hc
    have c' : |((Pan.ic SC c:ℤ):ℝ)/2^104| ≤ (n:ℝ)+1 := by
      have := abs_sub_abs_le_abs_sub (((Pan.ic SC c:ℤ):ℝ)/2^104) ((c:ℝ)/SC)
      rw [abs_sub_comm] at a
      have := a.trans (show (1:ℝ)/2^104 ≤ 1 by norm_num)
      linarith
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104),div_le_iff₀ (by positivity)] at c'
    exact_mod_cast c'
  rcases Pan.comb_ok false (r:=0) le_rfl [c₀,c₁] (Us:=[N0,Pan.one]) (fs:=[fun _ => 0,fun _ => 1]) (.cons ⟨hN,fun v _ => by simp⟩ (.cons ⟨Pan.one_ok,fun v _ => by simp⟩ .nil)) (by
      have a := ic1 c₀ 8 (by exact_mod_cast h₀)
      have b := ic1 c₁ 2 (by exact_mod_cast h₁)
      show ([c₀,c₁].map fun c => |Pan.ic SC c|).sum ≤ _
      rw [List.map_cons,List.map_cons,List.map_nil,List.sum_cons,List.sum_cons,List.sum_nil]
      push_cast at a b; linarith [show ((8:ℤ)+1)*2^104+((2+1)*2^104+0) ≤ 2^129 by norm_num]) k with h | ⟨w,h,hw⟩
  · exact Or.inl h
  refine Or.inr ⟨w,h,hw.at.1,fun v hv => ?_⟩
  have := hw.at.2 v hv
  simp only [Pan.lc] at this
  rw [show (c₀:ℝ)/SC*0+((c₁:ℝ)/SC*1+0) = c₁/SC by ring] at this
  refine this.trans ?_
  have u := ep_n
  norm_num at u ⊢; linarith

/-! ### The difference of the prices: no truncation -/
/-- if the difference were truncated, the product test would force the first factor to be nearly constant -/
theorem no_trunc {f : ℕ} (hf : PN f) (hv : 1/2^50 ≤ |val f 1-val f 0|) (k : ℕ → Bool) : Pan.mrw false f 0 k = false := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨ν,n₀,n₁,n₂,-⟩ := lin_N0
  have hν : ∀ j < 24, ν.coeff j = 2^124 := by
    -- the coefficients are determined by the number
    have hz : ∑ i ∈ range 24, (ν.coeff i-2^124)*(2^256)^i = 0 := by
      simp only [sub_mul,sum_sub_distrib]
      rw [←N0_sum,n₂,pkz,Pan.eval_eq (n:=24) (by norm_num) n₀]; ring
    intro j hj
    have := digits_zero (B:=2^256) (by positivity) 24 _ (fun i _ => lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (n₁ i) (le_of_eq (abs_of_pos (by positivity))))) (by norm_num)) hz j hj
    linarith
  have e₁ : ((Pan.C4w:ℕ):ℤ) = N0*N0+Pan.B4w := by decide +kernel
  have hE : ((Nat.sub (Nat.add (Nat.mul f 0) Pan.C4w) (Nat.mul N0 (Nat.add f 0)):ℕ):ℤ) = pkz (-(p*ν))+Pan.B4w := by
    have h₁ : pkz (-(p*ν))+Pan.B4w = ((f*0+Pan.C4w:ℕ):ℤ)-(N0*(f+0):ℕ) := by
      rw [Nat.cast_add,e₁]; simp only [pkz,eval_neg,eval_mul]
      have a : eval (2^256) p = (f:ℤ)-N0 := by have := hp.eq; rw [pkz] at this; linarith
      have b : eval (2^256) ν = (N0:ℤ) := n₂.symm
      rw [a,b]; push_cast; ring
    have h₂ := Pan.bias_pos Pan.rc4w.hB (q:=-(p*ν)) (fun k hk => by rw [coeff_neg,Pan.mul_coeff_zero hp.deg n₀ k hk,neg_zero])
      (fun k => by rw [coeff_neg,abs_neg]; exact (Pan.mul_coeff_abs hp.deg hp.coeff_abs n₁ k).trans (by norm_num))
    rw [h₁] at h₂ ⊢
    exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp h₂)
  rcases Pan.red_ok Pan.rc4w.hT Pan.rc4w.hM Pan.rc4w.hB Pan.rc4w.hs Pan.rc4w.ht (z:=false) (k:=k) (fun k hk => by rw [coeff_neg,Pan.mul_coeff_zero hp.deg n₀ k hk,neg_zero])
      (fun k => by rw [coeff_neg,abs_neg]; exact (Pan.mul_coeff_abs hp.deg hp.coeff_abs n₁ k).trans (by norm_num)) hE with h | ⟨U,q,-,-,-,h⟩
  · exact h
  exfalso
  have h₁ := h 24 le_rfl
  have h₂ : (p*ν).coeff 24 = 2^124*∑ i ∈ range 23, p.coeff (i+1) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i*ν.coeff j),sum_range_succ,hp.deg 24 le_rfl,zero_mul,add_zero,
      show 24 = 23+1 from rfl,sum_range_succ',Nat.sub_zero,n₀ (23+1) le_rfl,mul_zero,add_zero,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi; rw [hν _ (by omega)]; ring
  rw [coeff_neg,abs_neg,h₂,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^124)] at h₁
  have h₃ : |∑ i ∈ range 23, p.coeff (i+1)| ≤ 2^12 := by
    have : (2:ℤ)^136 = 2^124*2^12 := by norm_num
    rw [this] at h₁; exact le_of_mul_le_mul_left h₁ (by positivity)
  have h₄ : val f 1-val f 0 = (∑ i ∈ range 23, p.coeff (i+1):ℤ)/2^104 := by
    rw [hp.valD,hp.valD,Pan.aeval_eq (n:=24) (by norm_num) hp.deg,Pan.aeval_eq (n:=24) (by norm_num) hp.deg,sum_range_succ',sum_range_succ' _ 23]
    push_cast; simp; ring
  rw [h₄,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104),le_div_iff₀ (by positivity)] at hv
  have h₅ : |((∑ i ∈ range 23, p.coeff (i+1):ℤ):ℝ)| ≤ 2^12 := by exact_mod_cast h₃
  have := hv.trans h₅
  norm_num at this
/-- a product with a difference of two packed numbers -/
theorem mrw_diff {f a b : ℕ} (hf : PN f) (ha : PN a) (hb : PN b) (hv : 1/2^50 ≤ |val f 1-val f 0|) (k : ℕ → Bool) :
    Pan.mrw false f (Nat.sub (Nat.add a N0) b) k = false ∨ ∃ U, Pan.mrw false f (Nat.sub (Nat.add a N0) b) k = k U ∧ At U (fun v => val f v*(val a v-val b v)) (1/2^67) := by
  by_cases hab : b ≤ a+N0
  · have hU : ((Nat.sub (Nat.add a N0) b:ℕ):ℤ) = a+N0-b := by rw [show Nat.sub (Nat.add a N0) b = a+N0-b from rfl,Nat.cast_sub hab]; push_cast; ring
    generalize Nat.sub (Nat.add a N0) b = J at *
    have e₁ : ((Pan.C4w:ℕ):ℤ) = N0*N0+Pan.B4w := by decide +kernel
    have l := (Lin.of hf).mul ((Lin.of ha).add ((Lin.of hb).smul (-1)))
    rcases red_mul Pan.rc4w false k (l.mono (by norm_num)) (a:=f*J+Pan.C4w) (b:=N0*(f+J)) (by
      rw [Nat.cast_add,e₁]; push_cast; rw [hU]; ring) with h | ⟨U,h,h',h₀⟩
    · exact Or.inl h
    refine Or.inr ⟨U,h,h',fun v hv => ?_⟩
    refine le_of_eq_of_le (congrArg abs ?_) ((h₀ v hv).trans ep_v)
    push_cast; field_simp; (try ring)
  · left
    rw [show Nat.sub (Nat.add a N0) b = 0 from Nat.sub_eq_zero_of_le (Nat.le_of_not_le hab)]
    exact no_trunc hf hv k
/-- a number with small digits is packed -/
theorem pn_small {G : ℕ} (h : G < 2^6144) (hd : ∀ n < 24, |dig G n| ≤ 1) : PN G := by
  set d : ℕ → ℤ := fun i => ((G/2^(256*i)%2^256:ℕ):ℤ)-2^124 with hd'
  have hb : ∀ i < 24, |d i| ≤ 2^104 := fun i hi => by
    have := hd i hi
    unfold dig at this
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104),div_le_iff₀ (by positivity),one_mul] at this
    simp only [hd']; exact_mod_cast this
  have hc : ∀ k, (∑ i ∈ range 24, C (d i)*X^i:ℤ[X]).coeff k = if k < 24 then d k else 0 := by
    intro k; simp [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine ⟨∑ i ∈ range 24, C (d i)*X^i,fun k hk => by rw [hc,if_neg (by omega)],fun k => ?_,fun k => ?_,?_⟩
  · rw [hc]; split_ifs with hk
    · have := (abs_le.mp (hb k hk)).1; linarith [show (2:ℤ)^104 ≤ 2^124 by norm_num]
    · norm_num
  · rw [hc]; split_ifs with hk
    · have := (abs_le.mp (hb k hk)).2; linarith [show (2:ℤ)^104 < 2^124 by norm_num]
    · norm_num
  · rw [N0_sum]
    simp only [pkz,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    rw [←sum_add_distrib]
    have := digits_sum (B:=2^256) (by positivity) 24 G (by rw [←pow_mul]; exact h)
    conv_lhs => rw [this]
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ => by simp only [hd']; rw [Nat.cast_mul,Nat.cast_pow,←pow_mul 2 256 i]; push_cast; ring

/-- the chain of tests of the free cut -/
noncomputable def chW (P kr e G J : ℕ) (w : ℕ) : Bool :=
  Pan.mc false K5 P fun p => Pan.arg false 0 p N0 fun a => Pan.hexp false a Pan.expL Pan.exp12 fun h => Pan.sqs false 10 h fun d =>
    Pan.mrw false d w fun f => Pan.mrw false f J fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)
theorem freeG_eq (x : ℕ) (Ts : List ℕ) (cut : List ℤ) (p kr e G J : ℕ) : ∃ Us, Pan.freeG x Ts cut p kr e G J = Pan.comb false (N0::Pan.one::Us) 0 0 cut (chW p kr e G J) := by
  refine ⟨Pan.ders x (List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) Ts) Pan.one N0 [],?_⟩
  unfold Pan.freeG
  exact fL_eq _ _ _
/-- **the free cut** -/
theorem freeG_ok {x P kr e G a b : ℕ} {Ts : List ℕ} {c₀ c₁ : ℤ} {cs : List ℤ} {ξ : ℝ → ℝ} {κ : ℝ} (h : ∀ c ∈ cs, c = 0) (h₀ : |c₀| ≤ 8*SC) (h₁ : |c₁| ≤ 2*SC)
    (hP : Has P ξ (1/2^70)) (hξ : ∀ v : ℝ, |v| ≤ 1 → |ξ v| ≤ 11) (hkr : |(kr:ℝ)/2^104-κ| ≤ 1/2^104) (hκ : 0 ≤ κ ∧ κ ≤ 1)
    (ha : PN a) (hb : PN b) (hJ : ∀ v : ℝ, |v| ≤ 1 → |val a v-val b v| ≤ 2^9)
    (hv : 1/2^40 ≤ |Real.exp (-((ξ 1/5)^2/2))*(c₁/SC)-Real.exp (-((ξ 0/5)^2/2))*(c₁/SC)|) (hG : G < 2^6144) (hG' : ∀ n < 24, |dig G n| ≤ 1e-6)
    (ht : Pan.freeG x Ts (c₀::c₁::cs) P kr e G (Nat.sub (Nat.add a N0) b) = true) {v : ℝ} (hv' : |v| ≤ 1) :
    |κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))-val G v| ≤ e/2^104+1/2^47 := by
  obtain ⟨Us,hU⟩ := freeG_eq x Ts (c₀::c₁::cs) P kr e G (Nat.sub (Nat.add a N0) b)
  rw [hU] at ht
  rcases vel_ok h h₀ h₁ Us (chW P kr e G (Nat.sub (Nat.add a N0) b)) with h₂ | ⟨w,h₂,hw⟩
  · rw [h₂] at ht; exact absurd ht Bool.false_ne_true
  rw [h₂] at ht
  unfold chW at ht
  rcases dens_ok hP hξ (fun d => Pan.mrw false d w fun f => Pan.mrw false f (Nat.sub (Nat.add a N0) b) fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)) with h₃ | ⟨d,h₃,hd⟩
  · exact absurd (h₃.symm.trans ht) Bool.false_ne_true
  replace ht := h₃.symm.trans ht
  have hω : |(c₁:ℝ)/SC| ≤ 2 := by
    have hs : (0:ℝ) < SC := by norm_num [show SC = 800000000000000000000 from rfl]
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]; exact_mod_cast h₁
  have hE : ∀ u : ℝ, |Real.exp (-((ξ u/5)^2/2))| ≤ 1 := fun u => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by have := sq_nonneg (ξ u/5); linarith)
  have e₁ : ((Pan.C4w:ℕ):ℤ) = N0*N0+Pan.B4w := by decide +kernel
  -- density times velocity
  have hf : ∃ f, At f (fun v => Real.exp (-((ξ v/5)^2/2))*(c₁/SC)) (1/2^58) ∧ (Pan.mrw false f (Nat.sub (Nat.add a N0) b) fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)) = true := by
    rcases red_mul Pan.rc4w false (fun f => Pan.mrw false f (Nat.sub (Nat.add a N0) b) fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G))
      (((Lin.of hd.1).mul (Lin.of hw.1)).mono (by norm_num)) (a:=d*w+Pan.C4w) (b:=N0*(d+w)) (by rw [Nat.cast_add,e₁]; push_cast; ring) with h₄ | ⟨f,h₄,hf,hf'⟩
    · have : Pan.mrw false d w (fun f => Pan.mrw false f (Nat.sub (Nat.add a N0) b) fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)) = false := h₄
      rw [this] at ht; exact absurd ht Bool.false_ne_true
    refine ⟨f,⟨hf,fun u hu => ?_⟩,h₄.symm.trans ht⟩
    have g := (hf' u hu).trans ep_v
    have g₁ := hd.2 u hu
    have g₂ := hw.2 u hu
    (try dsimp only at g g₁ g₂ ⊢)
    have g₃ : |val w u| ≤ 3 := by
      have := abs_sub_abs_le_abs_sub (val w u) ((c₁:ℝ)/SC)
      have := g₂.trans (show (1:ℝ)/2^82 ≤ 1 by norm_num)
      linarith
    have ee : val f u-Real.exp (-((ξ u/5)^2/2))*(c₁/SC) = (val f u-2^104*val d u*(2^104*val w u)/2^(104+104))+(val d u-Real.exp (-((ξ u/5)^2/2)))*val w u
        +Real.exp (-((ξ u/5)^2/2))*(val w u-c₁/SC) := by field_simp; (try ring)
    rw [ee]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g (d:=1/2^60*3) ?_)) (d:=1*(1/2^82)) ?_).trans (by norm_num))
    · rw [abs_mul]; exact mul_le_mul g₁ g₃ (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul (hE u) g₂ (abs_nonneg _) (by norm_num)
  obtain ⟨f,hf,ht⟩ := hf
  have hvar : 1/2^50 ≤ |val f 1-val f 0| := by
    have g₁ := hf.2 1 (by norm_num)
    have g₂ := hf.2 0 (by norm_num)
    (try dsimp only at g₁ g₂)
    generalize Real.exp (-((ξ 1/5)^2/2))*((c₁:ℝ)/SC) = A at *
    generalize Real.exp (-((ξ 0/5)^2/2))*((c₁:ℝ)/SC) = B at *
    have : |A-B| ≤ |val f 1-val f 0|+(1/2^58+1/2^58) := by
      rw [show A-B = (val f 1-val f 0)+(-(val f 1-A)+(val f 0-B)) by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add ?_ g₂)))
      rw [abs_neg]; exact g₁
    have h' := hv.trans this
    norm_num at h' ⊢; linarith
  rcases mrw_diff hf.1 ha hb hvar (fun f => Pan.mc false kr f fun f => norm1 e (Nat.sub (Nat.add f N0) G)) with h₅ | ⟨U,h₅,hU⟩
  · exact absurd (h₅.symm.trans ht) Bool.false_ne_true
  replace ht := h₅.symm.trans ht
  have hfb : ∀ u : ℝ, |u| ≤ 1 → |val f u| ≤ 3 := fun u hu => by
    have g₁ := hf.2 u hu
    (try dsimp only at g₁)
    have := abs_sub_abs_le_abs_sub (val f u) (Real.exp (-((ξ u/5)^2/2))*(c₁/SC))
    have g₂ : |Real.exp (-((ξ u/5)^2/2))*((c₁:ℝ)/SC)| ≤ 1*2 := by rw [abs_mul]; exact mul_le_mul (hE u) hω (abs_nonneg _) (by norm_num)
    have := g₁.trans (show (1:ℝ)/2^58 ≤ 1 by norm_num)
    linarith
  have hUb : ∀ u : ℝ, |u| ≤ 1 → |val U u| ≤ 2^11 := fun u hu => by
    have g₁ := hU.2 u hu
    (try dsimp only at g₁)
    have := abs_sub_abs_le_abs_sub (val U u) (val f u*(val a u-val b u))
    have g₂ : |val f u*(val a u-val b u)| ≤ 3*2^9 := by rw [abs_mul]; exact mul_le_mul (hfb u hu) (hJ u hu) (abs_nonneg _) (by norm_num)
    have := g₁.trans (show (1:ℝ)/2^67 ≤ 1 by norm_num)
    first | linarith | (norm_num only at g₂ ⊢; linarith)
  have hkr' : kr ≤ 2^105 := by
    have a₁ := (abs_le.mp hkr).2
    have a₂ : (kr:ℝ)/2^104 ≤ 1+1/2^104 := by linarith [hκ.2]
    rw [div_le_iff₀ (by positivity)] at a₂
    have : (kr:ℝ) ≤ 2^105 := a₂.trans (by norm_num)
    exact_mod_cast this
  rcases mc_ok (A:=1) (B:=2^11) hkr hkr' hU (by rw [abs_of_nonneg hκ.1]; exact hκ.2) hUb (fun f => norm1 e (Nat.sub (Nat.add f N0) G)) with h₆ | ⟨F,h₆,hF⟩
  · exact absurd (h₆.symm.trans ht) Bool.false_ne_true
  replace ht := h₆.symm.trans ht
  have hGp := pn_small hG fun n hn => (hG' n hn).trans (by norm_num)
  have g₁ := hF.2 v hv'
  have g₂ := hf.2 v hv'
  have g₃ := hJ v hv'
  (try dsimp only at g₁ g₂)
  -- main estimate for the last value
  have m₁ : |val F v-κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))| ≤ 1/2^47 := by
    have ee : val F v-κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v)) = (val F v-κ*(val f v*(val a v-val b v)))
        +κ*((val f v-Real.exp (-((ξ v/5)^2/2))*(c₁/SC))*(val a v-val b v)) := by ring
    rw [ee]
    refine (abs_add_le _ _).trans ((add_le_add g₁ (d:=1*(1/2^58*2^9)) ?_).trans (by norm_num))
    rw [abs_mul,abs_mul,abs_of_nonneg hκ.1]
    exact mul_le_mul hκ.2 (mul_le_mul g₂ g₃ (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
  have m₂ : |val F v-val G v| ≤ e/2^104 := by
    refine jump_norm hF.1 hGp hv' ?_ ht
    have q₁ : |val F v| ≤ 2^12 := by
      have t := abs_sub_abs_le_abs_sub (val F v) (κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v)))
      have t₁ := m₁.trans (show (1:ℝ)/2^47 ≤ 1 by norm_num)
      have t₂ : |κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))| ≤ 1*(1*2*2^9) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hκ.1]
        exact mul_le_mul hκ.2 (mul_le_mul (mul_le_mul (hE v) hω (abs_nonneg _) (by norm_num)) g₃ (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
      first | linarith | (norm_num only at t₂ ⊢; linarith)
    have q₂ : |val G v| ≤ 1 := by
      unfold val
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (1e-6:ℝ)) fun n hn => ?_).trans (by rw [sum_const,card_range]; norm_num))
      rw [abs_mul]
      exact (mul_le_mul (hG' n (mem_range.mp hn)) (ev_bound hv' n) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    exact (abs_sub _ _).trans ((add_le_add q₁ q₂).trans (by norm_num))
  rw [show κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))-val G v = (val F v-val G v)-(val F v-κ*(Real.exp (-((ξ v/5)^2/2))*(c₁/SC)*(val a v-val b v))) by ring]
  exact (abs_sub _ _).trans (add_le_add m₂ m₁)
end PanD
