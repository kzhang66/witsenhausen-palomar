/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRayPlan

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def extent (s j : Nat) : Nat :=
  if s=108 then if j<195 then 2 else 0 else
  if s=109 then if j<196 then 2 else 0 else
  if s=110 then if j<198 then 2 else 0 else
  if s=111 then if j<195 then 4 else if j<199 then 2 else 0 else
  if s=112 then if j<197 then 4 else if j<200 then 2 else 0 else
  if s=113 then if j<195 then 6 else if j<198 then 4 else if j<201 then 2 else 0 else
  if s=114 then if j<196 then 6 else if j<199 then 4 else if j<202 then 2 else 0 else
  if s=115 then if j<195 then 8 else if j<197 then 6 else if j<200 then 4 else if j<204 then 2 else 0 else
  if s=116 then if j<196 then 8 else if j<198 then 6 else if j<201 then 4 else if j<205 then 2 else 0 else
  if s=117 then if j<195 then 12 else if j<197 then 8 else if j<200 then 6 else if j<203 then 4 else if j<206 then 2 else 0 else
  if s=118 then if j<196 then 12 else if j<198 then 8 else if j<201 then 6 else if j<204 then 4 else if j<208 then 2 else 0 else
  if s=119 then if j<197 then 12 else if j<199 then 8 else if j<202 then 6 else if j<205 then 4 else if j<209 then 2 else 0 else
  if s=120 then if j<195 then 16 else if j<198 then 12 else if j<200 then 8 else if j<203 then 6 else if j<206 then 4 else if j<210 then 2 else 0 else
  if s=121 then if j<196 then 16 else if j<200 then 12 else if j<202 then 8 else if j<204 then 6 else if j<208 then 4 else if j<211 then 2 else 0 else
  if s=122 then if j<195 then 20 else if j<197 then 16 else if j<201 then 12 else if j<203 then 8 else if j<206 then 6 else if j<209 then 4 else if j<213 then 2 else 0 else
  if s=123 then if j<196 then 20 else if j<198 then 16 else if j<202 then 12 else if j<204 then 8 else if j<207 then 6 else if j<210 then 4 else if j<214 then 2 else 0 else
  0

def middle (s j : Nat) := (15*s+7*j+1880)/10

def Check (s t j : Nat) :=
  let m := middle s j
  let d := if j < 194 then 0 else extent s j
  Strong (start s) (start s+250) (trialQ j) (length (start s+250)) (trialV s j 0) t (m-d) (m+d)

instance (s t j : Nat) : Decidable (Check s t j) := by
  unfold Check
  infer_instance

def Beyond (s : Nat) := Range (Check s 5450) 194 (stop s)
def Before (s : Nat) := Range (Check s 7000) 131 194

theorem beyond {s b : Nat} (he : b=stop s)
    (h : Range (Check s 5450) 194 b) : Beyond s := by
  unfold Beyond
  rwa [←he]

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
