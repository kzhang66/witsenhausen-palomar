/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19Good

@[expose] public section

/-! Sums over the rows of a segment. -/
namespace W19
open Finset
set_option autoImplicit false
variable {P : Panel} {M : Marks P.S.L} {D : Data}

section
variable (P : Panel) (D : Data) (Y J : ℤ → ℝ)
noncomputable def sC (j : ℤ) (i m : ℕ) : ℝ :=
  siteC (siteK D (Y j) i) (Y j-D.U i) (D.mean (Y j)-(Y j-D.U i)) m
noncomputable def sP (j : ℤ) (c i : ℕ) : ℝ := D.speed (Y j) (J j) (cutAt P c) c i
noncomputable def sR (j : ℤ) (i : ℕ) (β : ℝ) : ℝ :=
  |siteV D (Y j) i β - ∑ m ∈ range (P.MT+1), sC D Y j i m*(4*β)^m|
end

/-- What the totals of `n` rows say. -/
structure TotalOK (P : Panel) (M : Marks P.S.L) (D : Data) (Y J : ℤ → ℝ) (g : Seg) (e e' : ℕ) (n : ℕ)
    (A : Total) : Prop where
  site : Fam g.site.length A.site (fun a T => ∀ i, g.site[a]? = some i →
    Fam P.U T (fun c l => Fam (P.MT+1) l (fun m q => Mem P.S M e
      (∑ k ∈ range n, sC D Y (g.j0+(k:ℤ)) i m*sP P D Y J (g.j0+(k:ℤ)) c i) q)))
  rem : Fam g.site.length A.rem (fun a T => ∀ i, g.site[a]? = some i →
    Fam P.U T (fun c r => ∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
      (∑ k ∈ range n, sR P D Y (g.j0+(k:ℤ)) i β*|sP P D Y J (g.j0+(k:ℤ)) c i|)*2^56 ≤ (r:ℕ)))
  ends : Fam g.obs.length A.ends (fun a E => ∀ x, g.obs[a]? = some x →
    Fam P.U E.1 (fun c q => Mem P.S M e (∑ k ∈ range n, priceV D (Y (g.j0+(k:ℤ))) x.1 x.2*
      sP P D Y J (g.j0+(k:ℤ)) c (endAt x.1 x.2)) q) ∧
    Mem P.S M e' (∑ k ∈ range n, gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) x.1 x.2) E.2)

variable {Y J : ℤ → ℝ} {g : Seg}

theorem total_start (P : Panel) (M : Marks P.S.L) (D : Data) (Y J : ℤ → ℝ) (g : Seg) :
    TotalOK P M D Y J g (56+56) 56 0 (Total.start P g) := by
  refine ⟨?_,?_,?_⟩
  · refine (Fam.self g.site).map _ fun a i _ _ i' _ => ?_
    refine (Fam.range P.U).map _ fun c _ _ _ => ?_
    refine (Fam.range (P.MT+1)).map _ fun m _ _ _ => ?_
    simpa using zeroQ_ok P.S M (56+56)
  · refine (Fam.self g.site).map _ fun a i _ _ i' _ => ?_
    refine (Fam.range P.U).map _ fun c _ _ _ b β _ _ _ => ?_
    simp
  · refine (Fam.self g.obs).map _ fun a x _ _ x' _ => ⟨?_,?_⟩
    · refine (Fam.range P.U).map _ fun c _ _ _ => ?_
      simpa using zeroQ_ok P.S M (56+56)
    · simpa using zeroQ_ok P.S M 56

theorem add_ok {n : ℕ} {A : Total} {R : RowOut} (h : TotalOK P M D Y J g (56+56) 56 n A)
    (hR : RowGood P M D g (Y (g.j0+(n:ℤ))) (J (g.j0+(n:ℤ))) R) :
    TotalOK P M D Y J g (56+56) 56 (n+1) (A.add R) := by
  have z₁ : Fam g.site.length (R.site.zip R.speed) (fun a p => ∀ i, g.site[a]? = some i →
      Fam (P.MT+1) p.1 (fun m q => Mem P.S M 56 (sC D Y (g.j0+(n:ℤ)) i m) q) ∧
      Fam P.U p.2 (fun c q => Mem P.S M 56 (sP P D Y J (g.j0+(n:ℤ)) c i) q)) :=
    hR.site.zip hR.speed Prod.mk fun a x y _ hx hy i hi => ⟨hx i hi,hy i hi⟩
  have z₂ : Fam g.site.length (R.rem.zip R.speed) (fun a p => ∀ i, g.site[a]? = some i →
      (∀ b β : ℝ, 0 ≤ b → b*2^56 ≤ (cellAt P i).bz → |β| ≤ b →
        sR P D Y (g.j0+(n:ℤ)) i β*2^56 ≤ p.1) ∧
      Fam P.U p.2 (fun c q => Mem P.S M 56 (sP P D Y J (g.j0+(n:ℤ)) c i) q)) :=
    hR.rem.zip hR.speed Prod.mk fun a x y _ hx hy i hi => ⟨hx i hi,hy i hi⟩
  refine ⟨?_,?_,?_⟩
  · refine h.site.zip z₁ _ fun a T p _ hT hp i hi => ?_
    refine (hT i hi).zip (hp i hi).2 _ fun c t s _ ht hs => ?_
    refine ht.zip (hp i hi).1 _ fun m x l _ hx hl => ?_
    rw [sum_range_succ]
    exact hx.add (hl.mulRaw hs)
  · refine h.rem.zip z₂ _ fun a T p _ hT hp i hi => ?_
    refine (hT i hi).zip (hp i hi).2 _ fun c r s _ hr hs b β hb₀ hb hβ => ?_
    rw [sum_range_succ,add_mul]
    have h₁ := up_mul (by unfold sR; positivity) (abs_nonneg _) ((hp i hi).1 b β hb₀ hb hβ) hs.abs
    have h₂ := hr b β hb₀ hb hβ
    push_cast at h₁ ⊢
    linarith
  · refine h.ends.zip hR.ends _ fun a T p _ hT hp x hx => ⟨?_,?_⟩
    · refine (hT x hx).1.zip (hp x hx).2.1 _ fun c t s _ ht hs => ?_
      rw [sum_range_succ]
      exact ht.add ((hp x hx).1.mulRaw hs)
    · rw [sum_range_succ]
      exact (hT x hx).2.add (hp x hx).2.2

theorem run_succ (P : Panel) (g : Seg) (n : ℕ) (j : ℤ) (A : Total) :
    run P g (n+1) j A = run P g n (j+1) (A.add (rowEval P g j)) := by
  rw [run,RowOut.force_eq,Total.force_eq]

theorem run_flag (P : Panel) (g : Seg) (n : ℕ) (j : ℤ) (A : Total) (h : (run P g n j A).ok = true) :
    A.ok = true ∧ ∀ k < n, (rowEval P g (j+(k:ℤ))).ok = true := by
  induction n generalizing j A with
  | zero => exact ⟨h,fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    rw [run_succ] at h
    obtain ⟨h₁,h₂⟩ := ih (j+1) _ h
    have h₃ : (A.ok && (rowEval P g j).ok) = true := h₁
    rw [Bool.and_eq_true] at h₃
    refine ⟨h₃.1,fun k hk => ?_⟩
    cases k with
    | zero => simpa using h₃.2
    | succ k =>
      have := h₂ k (Nat.lt_of_succ_lt_succ hk)
      rwa [show j+((k+1:ℕ):ℤ) = j+1+(k:ℤ) by push_cast; ring]

/-- The rows of a segment, one by one. -/
structure Rows (P : Panel) (M : Marks P.S.L) (Y J : ℤ → ℝ) : Prop where
  y : ∀ j, Mem P.S M 56 (Y j) (shiftRow P j).1
  jac : ∀ j, Mem P.S M 56 (J j) (shiftRow P j).2



end W19
