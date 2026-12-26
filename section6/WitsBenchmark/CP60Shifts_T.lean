/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP59Receivers
public import WitsBenchmark.CP58ArcAll_T
public import WitsBenchmark.V14OuterRays
public import WitsBenchmark.V14OuterPressure
public import WitsBenchmark.V14OuterRankAdvance_M
public import WitsBenchmark.V14OuterNominalStart

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Ranking
open Debit Debit.Fill Debit.Fill.WideLift Parameters Remote Rows
variable {p : Parameters} {T h f g : ℝ → ℝ} {θ I j : ℝ} {c d : Fin 14 → ℝ}
  {x : Fin 13 → ℝ} {v : Bool → ℝ}
variable {a z b r U l u w b' V a' z' r' : ℝ}

structure Start (p : Parameters) (T h : ℝ → ℝ) (θ I : ℝ) (x : Fin 13 → ℝ)
    (n : Twelve.Panel) (j : ℝ) : Prop where
  begin : 0 ≤ θ
  finish : θ ≤ 3.356
  price : I+1.1e-16+pen θ ≤ j
  shifted : Twelve.Moved x (Arc.argument θ)
  first : ∃ (a z b r U l u b' V a' z' r' : ℝ),
    Side T h (-l) u (-V) U a 6.8 12.5 11 91 2.02 2.02 r z b 44 ∧
    Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 6.8 12.5 11 91 2.02 2.02 r' z' b' 44 ∧
    Bounds a z b r U 34.5 36.08 27.55 ∧ Bounds a' z' b' r' V 31.22 31.89 23.65 ∧
    Twelve.Eligible p x (Arc.argument θ) (both T z a b U z' a' b' V) ∧
    variation p 44 (Twelve.piecewise n x (Arc.argument θ)) (both T z a b U z' a' b' V)
      j (Align.portion p θ x false) (Align.portion p θ x true) 1.35 1e-11 1e-12
  next : ∃ (a z b r U l u w b' : ℝ) (f g : ℝ → ℝ),
    Side T h (-l) u (-l) U a 6.8 12.5 11 91 2.02 0 r z b 44 ∧
    Strip p (flipLaw T) (flipLaw h) f g w b' ∧ f w ≤ g w ∧ g w ≤ l ∧
    Bounds a z b r U 34.5 40.18 31.37 ∧
    Twelve.Eligible p x (Arc.argument θ) (asym T z a b U w b' (f w) (g w)) ∧
    variation p 44 (Twelve.piecewise n x (Arc.argument θ))
      (asym T z a b U w b' (f w) (g w)) j (Align.portion p θ x false)
        (Align.portion p θ x true) 1.35 1e-11 1e-12

theorem Start.energy {n : Twelve.Panel} (s : Start p T h θ I x n j)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h) (hi : p.optimum ≤ I) :
    |θ-phase| < 0.021 ∧ ∃ q, Switches.energy (Align.portion p θ x false)
      (Align.portion p θ x true) q < 2.125e-11 := by
  have hθ : |θ-phase| < 0.12 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := s.first
    exact stage12 h₁ h₂ h₃ h₄ ht hk hp hi s.price s.begin s.finish x n s.shifted h₅ h₆
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := s.next
  have hx := stage12_next h₁ h₂ ht h₃ h₄ h₅ hp hi s.price hθ.le s.finish x n s.shifted h₆ h₇
  exact ⟨hx.1,_,hx.2⟩

end Ranking
end Wits.Gaussian.V14.Outer
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Ranking
open V13 Debit Debit.Fill Debit.Fill.WideLift Parameters Remote Rows
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T h : ℝ → ℝ} {θ : ℝ} {c d : Fin 14 → ℝ}
  {x : Fin 13 → ℝ} {u : Bool → ℝ} {n : Twelve.Panel}

/-- Both endpoint extensions use the same trial, displacement, and price.
    No Hessian, variation or directional hypothesis is retained here. -/
structure StartGeometry (p : Parameters) (T h : ℝ → ℝ) (θ : ℝ) (x : Fin 13 → ℝ) : Prop where
  begin : 0 ≤ θ
  finish : θ ≤ 3.356
  shifted : Twelve.Moved x (Arc.argument θ)
  first : ∃ (a z b r U l u b' V a' z' r' : ℝ),
    Side T h (-l) u (-V) U a 6.8 12.5 11 91 2.02 2.02 r z b 44 ∧
    Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 6.8 12.5 11 91 2.02 2.02 r' z' b' 44 ∧
    Bounds a z b r U 34.5 36.08 27.55 ∧ Bounds a' z' b' r' V 31.22 31.89 23.65 ∧
    Twelve.Eligible p x (Arc.argument θ) (both T z a b U z' a' b' V)
  next : |θ-phase| < 0.12 → ∃ (a z b r U l u w b' : ℝ) (f g : ℝ → ℝ),
    Side T h (-l) u (-l) U a 6.8 12.5 11 91 2.02 0 r z b 44 ∧
    Strip p (flipLaw T) (flipLaw h) f g w b' ∧ f w ≤ g w ∧ g w ≤ l ∧
    Bounds a z b r U 34.5 40.18 31.37 ∧
    Twelve.Eligible p x (Arc.argument θ) (asym T z a b U w b' (f w) (g w))

def arcCredit (p : Parameters) (θ : ℝ) (x : Fin 13 → ℝ) (n : Twelve.Panel) :=
  TrialCost.credit p 44 (Twelve.piecewise n x (Arc.argument θ)) (p.optimum+1.1e-16+pen θ)
    (Align.portion p θ x false) (Align.portion p θ x true) 1.35 1e-11 1e-12

theorem StartGeometry.start (g : StartGeometry p T h θ x) (hi : arcCredit p θ x n)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h) :
    Start p T h θ p.optimum x n (p.optimum+1.1e-16+pen θ) := by
  have hv (S : ℝ → ℝ) (he : Twelve.Eligible p x (Arc.argument θ) S) :
      variation p 44 (Twelve.piecewise n x (Arc.argument θ)) S
        (p.optimum+1.1e-16+pen θ) (Align.portion p θ x false)
        (Align.portion p θ x true) 1.35 1e-11 1e-12 := by
    obtain ⟨_,hdata⟩ := Twelve.eligible_data g.begin g.finish g.shifted he n
    exact TrialCost.lift_test (by norm_num) hdata hi
  obtain ⟨a,z,b,r,U,l,v,b',V,a',z',r',h₁,h₂,h₃,h₄,h₅⟩ := g.first
  have h₆ := hv _ h₅
  have hθ := stage12 h₁ h₂ h₃ h₄ ht hk hp le_rfl le_rfl g.begin g.finish x n g.shifted h₅ h₆
  refine ⟨g.begin,g.finish,le_rfl,g.shifted,⟨a,z,b,r,U,l,v,b',V,a',z',r',h₁,h₂,h₃,h₄,h₅,h₆⟩,?_⟩
  obtain ⟨a,z,b,r,U,l,v,w,b',f,k,h₁,h₂,h₃,h₄,h₅,h₆⟩ := g.next hθ
  exact ⟨a,z,b,r,U,l,v,w,b',f,k,h₁,h₂,h₃,h₄,h₅,h₆,hv _ h₆⟩

theorem StartGeometry.changed (g : StartGeometry p T h θ x) (hi : arcCredit p θ x n)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hc : Align.Capture c θ) (hh : ∀ i, c (Align.wideCut i) = x (Fill.slot i)) :
    |θ-phase| ≤ 0.021 ∧ Align.Changed c θ := by
  obtain ⟨hθ,_,he⟩ := (g.start hi hp hk ht).energy hp hk ht le_rfl
  exact ⟨hθ.le,hc.changed hp hh hθ.le g.finish he⟩

end Wits.Gaussian.V14.Outer.Ranking
end
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
def Short (v : Fin 8 → ℝ) := ∀ i, |v i| ≤ (Rows.Twelve.velocity i:ℝ)/1000

def shortCuts (θ : ℝ) (i : Fin 8) := Arc.location (Rows.Twelve.free i) (Arc.argument θ)
namespace Trial
def short (θ : ℝ) := fun i => Arc.location i (Arc.argument θ)
def delta12 (θ : ℝ) (x : Fin 13 → ℝ) (j : Fin 8) := x (Rows.Twelve.free j)-shortCuts θ j

set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
open Central Parameters
theorem short_ends (θ : ℝ) : short θ 0 = -44 ∧ short θ 12 = 44 := by
  change evaluate (Arc.argument θ) ordinate 0 ((-35200000000000000000000:ℤ)::List.replicate 20 0) = -44 ∧
    evaluate (Arc.argument θ) ordinate 0 ((35200000000000000000000:ℤ)::List.replicate 20 0) = 44
  constructor <;> rw [evaluate,zero_tail,cheb] <;> norm_num [ordinate,scale]

end Trial
end Wits.Gaussian.V14.Outer.Debit.Moving
end
noncomputable section
namespace Wits.Gaussian.V14.Outer.Ranking
open Parameters Remote Debit Debit.Fill Rows
structure EarlySides (p : Parameters) (T h : ℝ → ℝ) (θ : ℝ) (x : Fin 13 → ℝ) : Prop where
  first : ∃ (a z b r U l u b' V a' z' r' : ℝ),
    Side T h (-l) u (-V) U a 6.8 12.5 11 91 2.02 2.02 r z b 44 ∧
    Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 6.8 12.5 11 91 2.02 2.02 r' z' b' 44 ∧
    Bounds a z b r U 34.5 36.08 27.55 ∧ Bounds a' z' b' r' V 31.22 31.89 23.65 ∧
    Twelve.Eligible p x (Arc.argument θ) (both T z a b U z' a' b' V)
  next : |θ-phase| < 0.12 → ∃ (a z b r U l u w b' : ℝ) (f g : ℝ → ℝ),
    Side T h (-l) u (-l) U a 6.8 12.5 11 91 2.02 0 r z b 44 ∧
    Strip p (flipLaw T) (flipLaw h) f g w b' ∧ f w ≤ g w ∧ g w ≤ l ∧
    Bounds a z b r U 34.5 40.18 31.37 ∧
    Twelve.Eligible p x (Arc.argument θ) (asym T z a b U w b' (f w) (g w))

end Wits.Gaussian.V14.Outer.Ranking
end
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
variable {T : ℝ → ℝ} {θ : ℝ}
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
def initialCuts (θ : ℝ) (c : Fin 14 → ℝ) (i : Fin 13) :=
  if 2 ≤ i.val ∧ i.val ≤ 10 then c i.succ else Moving.Trial.short θ i

theorem initialShared (θ : ℝ) (c : Fin 14 → ℝ) (i : Fin 8) :
    c (Fill.Align.wideCut i) = initialCuts θ c (Fill.slot i) := by
  have hh : ∀ j, 2 ≤ (Fill.slot j).val ∧ (Fill.slot j).val ≤ 10 := by decide +kernel
  rw [initialCuts,if_pos (hh i)]
  rfl

theorem initialMoved (ht : T ∈ classical.canonical)
    (hv : Moving.Short (Moving.Trial.delta12 θ (initialCuts θ (grid ht θ)))) :
    Outer.Rows.Twelve.Moved (initialCuts θ (grid ht θ)) (Outer.Arc.argument θ) := by
  have he := Moving.Trial.short_ends θ
  refine ⟨he.1,he.2,?_⟩
  intro i
  have h : ∀ j : Fin 13, 0 ≤ Outer.Rows.Twelve.radius j ∧
      (2 ≤ j.val ∧ j.val ≤ 10 → j=6 ∨ ∃ k, j = Outer.Rows.Twelve.free k ∧
          (Outer.Rows.Twelve.velocity k:ℤ) ≤ Outer.Rows.Twelve.radius j) := by decide +kernel
  by_cases ha : 2 ≤ i.val ∧ i.val ≤ 10
  · rcases (h i).2 ha with hi|⟨k,hi,hk⟩
    · subst i
      have hh : initialCuts θ (grid ht θ) 6 = grid ht θ 7 := rfl
      rw [hh,grid_anchor,(Fill.Align.pinned θ).1,sub_self,abs_zero]
      exact div_nonneg (by exact_mod_cast (h 6).1) (by norm_num)
    subst i
    exact (hv k).trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num))
  rw [initialCuts,if_neg ha,Moving.Trial.short,sub_self,abs_zero]
  exact div_nonneg (by exact_mod_cast (h i).1) (by norm_num)

def FirstSides := ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → θ ≤ 3.348 →
  let x := initialCuts θ (grid ht θ)
  Moving.Short (Moving.Trial.delta12 θ x) ∧ EarlySides classical T (classical.fit T) θ x

end Wits.Gaussian.V14.InnerPaper.Near
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ} {x : Fin 13 → ℝ}
  {n : Outer.Rows.Twelve.Panel}

/-- The two ends both realize upper comparison policies with the true posterior.
    No tests on the actual competitor appear in the nominal credit. -/
theorem comparison_of_sides (ht : T ∈ classical.canonical)
    (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hi : credit12 θ x n) (he : EarlySides classical T (classical.fit T) θ x)
    (hs : ∀ i, c (Fill.Align.wideCut i) = x (Fill.slot i)) :
    Comparison12 θ c := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  refine ⟨x,n,hx,hs,hi,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅⟩ := he.first
    exact ⟨_,h₅,Fill.first_extension h₁ h₂ h₃ h₄ (canonical_policy ht) hk rfl⟩
  intro hθ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he.next hθ
  exact ⟨_,h₆,Fill.second_extension h₁ h₂ (canonical_policy ht) h₃ h₄ h₅ rfl⟩

theorem comparison_initial (ht : T ∈ classical.canonical)
    (hv : Moving.Short (Moving.Trial.delta12 θ (initialCuts θ (grid ht θ))))
    (he : EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ)))
    (hi : credit12 θ (initialCuts θ (grid ht θ)) n) :
    Comparison12 θ (grid ht θ) :=
  comparison_of_sides ht (initialMoved ht hv) hi he (initialShared θ (grid ht θ))


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end

noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Trace Gain MatrixProof Outer.Ranking
def rankFifth (V : ℝ → ℝ) (a p q : ℝ) :=
  atCut p a q (Outer.intervalMean classical V a p) (Outer.intervalMean classical V p q)



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
end
section
-- WarmBars.lean
section
/-! Affine bounds for the eight physical switches around a nearest cut.
All inequalities use integer comparisons against the original rank table.
The distance to the preceding mean is half the gap plus the imbalance. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}

structure Band where
  lo : ℕ
  hi : ℕ
  rl : ℕ
  rh : ℕ
  da : ℕ
  db : ℕ
  dc : ℕ
  dd : ℕ
  ga : ℕ
  gb : ℕ
  gc : ℕ
  gd : ℕ

def post : Band := ⟨0,3348,6490,6770,3184200,15400,3328600,6900,6000000,0,7000000,0⟩
def near : Band := ⟨0,6740,5000,10000,3184200,15400,4000000,0,6000000,0,7000000,0⟩
def l1 : Band := ⟨3100,6740,6560,6880,3180870,16300,3295150,17200,6410100,22400,6528980,18400⟩
def l2 : Band := ⟨9660,13630,6770,7240,3119820,24200,3205520,27800,6246680,43200,6314930,44500⟩
def l3 : Band := ⟨16430,20870,7120,7770,3042330,29400,3110360,34300,6005890,59600,6063520,61400⟩
def l4 : Band := ⟨23550,28640,5000,11000,2968160,32500,3244480,31900,5784860,69200,5905820,69700⟩
def r1 : Band := ⟨6490,10120,6650,7040,3147010,21500,3261050,22300,6329140,34800,6438210,32100⟩
def r2 : Band := ⟨13140,17160,6940,7490,3082120,27000,3151950,31800,6130850,52100,6184610,54200⟩
def r3 : Band := ⟨20080,24650,7320,8080,3012940,30800,3137780,34000,5886480,65300,5965630,66500⟩
def r4 : Band := ⟨27400,32730,5000,11000,3013560,30900,3023390,39700,5792370,68900,5773650,74400⟩
def bands := [post,near,l1,l2,l3,l4,r1,r2,r3,r4]

def check (u : Band) (r : Outer.Ranking.Entry) :=
  if u.lo*80 ≤ 1000*(r.index+1) ∧ 1000*r.index ≤ u.hi*80 then
    decide (Outer.Ranking.Den*(u.rl*1000) ≤ r.rl ∧ r.rh ≤ Outer.Ranking.Den*(u.rh*1000) ∧
      Outer.Ranking.Den*(80*(u.da+1000000)+u.db*(r.index+1)) ≤
        Outer.Ranking.Den*(80*1000*(2100+r.first))+80*r.el ∧
      Outer.Ranking.Den*(80*1000*(2101+r.last))+80*r.eh ≤
        Outer.Ranking.Den*(80*(u.dc+1000000)+u.dd*r.index) ∧
      80*u.ga+u.gb*(r.index+1) ≤ 80*2000*(2100+r.first) ∧
      80*2000*(2101+r.last) ≤ 80*u.gc+u.gd*r.index)
  else true

def initial (r : Outer.Ranking.Entry) :=
  if r.index ≤ 267 then
    decide (Outer.Ranking.Den*3199900 ≤ r.dl ∧
      80*r.dh + Outer.Ranking.Den*(7400*(r.index+1)) ≤ Outer.Ranking.Den*(80*3311000) ∧
      r.lh ≤ Outer.Ranking.Den*6740000)
  else true

def checkAll (r : Outer.Ranking.Entry) := initial r && bands.all (fun u => check u r)


structure Measurement (u : Band) (s : Outer.Ranking.State) : Prop where
  forward : u.rl ≤ 1000*s.R ∧ 1000*s.R ≤ u.rh
  distance : u.da + u.db*s.c ≤ 1000000*(s.g/2+s.e) ∧
    1000000*(s.g/2+s.e) ≤ u.dc + u.dd*s.c
  separation : u.ga + u.gb*s.c ≤ 1000000*s.g ∧ 1000000*s.g ≤ u.gc + u.gd*s.c

theorem den_pos : (0:ℝ) < Outer.Ranking.Den := by unfold Outer.Ranking.Den; positivity



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmMotionRows.lean
section
/-! Each switch has two adjacent packet means. The packet shared by
consecutive rows is counted once, via the separation at the intermediate
switch. The test on each nominal coordinate uses the phase ellipse. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}

variable {u v m n : ℝ}




def line (i j : ℤ) : List ℤ :=
  [80000000000000000*i+1317849849407312664*j,1317849849407312664*j]

theorem line_eq (i j : ℤ) (θ : ℝ) :
    Outer.curve (line i j) (Outer.Arc.argument θ) = (i + 10*(j:ℝ)*θ)/10000 := by
  simp only [line,Outer.curve,Outer.evaluate,Outer.cheb,Outer.ordinate,Outer.scale,
    Outer.Arc.argument,Nat.reduceAdd]
  push_cast
  ring

theorem compare (k : Fin 13) (i j e : ℤ) (ht : θ ∈ Icc (0:ℝ) 3.348)
    (hc : Outer.lower Outer.phaseA 10454 (-e) (Outer.minus (Outer.Arc.cuts k) (line i j)) = true ∧
      Outer.lower Outer.phaseA 10454 (-e) (Outer.minus (line i j) (Outer.Arc.cuts k)) = true)
    {x r : ℝ} (hb : |10000*x-((i:ℝ)+10*j*θ)| ≤ 10000*r-e) :
    |x-Moving.Trial.short θ k| ≤ r := by
  have he := Outer.phase_ellipse ht.1 (ht.2.trans (by norm_num))
  change |Outer.Arc.argument θ| ≤ _ at he
  have h₁ := Outer.lower12 he hc.1
  have h₂ := Outer.lower12 he hc.2
  rw [line_eq,Int.cast_neg] at h₁ h₂
  change |x-Outer.curve (Outer.Arc.cuts k) (Outer.Arc.argument θ)| ≤ r
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp hb).1,(abs_le.mp hb).2]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmFour.lean
section
/-! Propagate the adjacent means through four rows in each direction. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmPhysical.lean
section
/-! Apply the row calculation to the true adjacent switches of every
oriented representative. Reflection of the mean is measure-theoretic. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}




def SidesOnly := ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ →
    EarlySides classical T (classical.fit T) θ (initialCuts θ (grid ht θ))


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end

section
-- WarmMeanProbe.lean
section
/-! Affine enclosures for the means on the complete intervals. On a
positive source interval the Gaussian mean shifts towards its left end.
This permits wider negative deviations on the outer cells. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}


structure TraceBand (p q m A : ℝ) : Prop where
  width : q-p ≤ 8.35
  lower : A - 0.34 ≤ m
  refined : 9 ≤ p ∨ A - 0.21 ≤ m
  upper : m ≤ A + 0.20

theorem nominal_mean (k : Fin 12) (i j e : ℤ) (ht : θ ∈ Icc (0:ℝ) 3.348)
    (hc : Outer.lower Outer.phaseA 10454 (-e)
      (Outer.minus (Outer.Arc.constant k) (line i j)) = true ∧
      Outer.lower Outer.phaseA 10454 (-e)
      (Outer.minus (line i j) (Outer.Arc.constant k)) = true) :
    |10000*Outer.Arc.value k (Outer.Arc.argument θ)-((i:ℝ)+10*j*θ)| ≤ e := by
  have he := Outer.phase_ellipse ht.1 (ht.2.trans (by norm_num))
  change |Outer.Arc.argument θ| ≤ _ at he
  have h₁ := Outer.lower12 he hc.1
  have h₂ := Outer.lower12 he hc.2
  rw [line_eq,Int.cast_neg] at h₁ h₂
  rw [Outer.Arc.value,abs_le]
  constructor <;> linarith only [h₁,h₂]

variable {f : ℝ → ℝ} {A : ℝ}

theorem TraceBand.values (h : TraceBand p q (Outer.intervalMean classical f p q) A)
    (hp : p < q) (hf : Outer.Branch f p q) {x : ℝ} (hx : x ∈ Icc p q) :
    |f x-A| ≤ 0.57 := by
  have hl := mean_ge_start hp hf
  have hu := mean_le_end hp hf
  have h₁ := hf.difference le_rfl hx.2 hx.1
  have h₂ := hf.difference hx.1 le_rfl hx.2
  rw [abs_le]
  refine ⟨?_,by linarith only [hl,h.upper,h₁.2,h.width,hx.2]⟩
  rcases h.refined with hs|hs
  · have hm : Outer.intervalMean classical f p q ≤ f p + 0.042*(25/p) := by
      apply Outer.mean_upper rfl (by linarith only [hs]) hp (hf.integrable classical)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      linarith only [(hf.difference le_rfl hy.2 hy.1.le).2]
    have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) hs
    linarith only [hm,hb,h₁.1,h.lower]
  linarith only [hs,hu,h₂.2,h.width,hx.1]

theorem TraceBand.diameter {m : ℝ} (h : TraceBand p q m A)
    (hf : Outer.Branch f p q) {x y : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) :
    f x - f y ≤ 0.42 := by
  have h₁ := (hf.difference hx.1 le_rfl hx.2).1
  have h₂ := (hf.difference le_rfl hy.2 hy.1).1
  have h₃ := (hf.difference le_rfl le_rfl (hx.1.trans hx.2)).2
  linarith only [h₁,h₂,h₃,h.width]

theorem TraceBand.core (h : TraceBand p q (Outer.intervalMean classical f p q) A)
    (hp : p < q) (hf : Outer.Branch f p q) (ht : EqOn T f (Ioo p q)) :
    Outer.Rows.Core (Outer.Rows.cellLaw classical p q) T A := by
  refine ⟨?_,f '' Ioo p q,?_,?_⟩
  · filter_upwards [Outer.Rows.cell_ae classical p q] with x hx
    rw [ht hx]
    exact h.values hp hf (Ioo_subset_Icc_self hx)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact h.diameter hf (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
  filter_upwards [Outer.Rows.cell_ae classical p q] with x hx
  exact ⟨x,hx,(ht hx).symm⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmBoth.lean
section
/-! Interval estimates with shared packet means on each side of the pin. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end
-- WarmActual.lean
section
/-! Row means and the last switch ranges on the actual common grid. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ a b p q x : ℝ}

variable {c : Fin 14 → ℝ}

def RangeAt (p q m A : ℝ) (back : Bool) :=
  if back then TraceBand (-q) (-p) (-m) (-A) else TraceBand p q m A

def Means (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) :=
  ∀ i : Fin 12, 2 ≤ i.val → i.val ≤ 9 →
    let a := c i.castSucc.succ
    let b := c i.succ.succ
    RangeAt a b (Outer.intervalMean classical T a b) (Outer.Arc.value i (Outer.Arc.argument θ))
      (decide (i.val < 6))

structure Outside (θ : ℝ) (c : Fin 14 → ℝ) : Prop where
  incoming : -c 3 ∈ Icc (23.65:ℝ) 28.40
  outgoing : c 11 ∈ Icc (27.55:ℝ) 32.47
  near : |θ-phase| ≤ 0.12 → 31.37 ≤ c 11



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Travel

end
end

end
