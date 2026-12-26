/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayChecks

@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem passes_far (i : Bool) : okFar i = true := by cases i <;> decide +kernel
theorem passes_last (i : Bool) : okLast i = true := by cases i <;> decide +kernel
theorem passes_false_0 : scan (fun n => okNear false (0+n)) 10 = true := by decide +kernel
theorem passes_false_1 : scan (fun n => okNear false (10+n)) 10 = true := by decide +kernel
theorem passes_false_2 : scan (fun n => okNear false (20+n)) 10 = true := by decide +kernel
theorem passes_false_3 : scan (fun n => okNear false (30+n)) 10 = true := by decide +kernel
theorem passes_false_4 : scan (fun n => okNear false (40+n)) 10 = true := by decide +kernel
theorem passes_false_5 : scan (fun n => okNear false (50+n)) 10 = true := by decide +kernel
theorem passes_false_6 : scan (fun n => okNear false (60+n)) 10 = true := by decide +kernel
theorem passes_false_7 : scan (fun n => okNear false (70+n)) 10 = true := by decide +kernel
theorem passes_false_8 : scan (fun n => okNear false (80+n)) 10 = true := by decide +kernel
theorem passes_true_0 : scan (fun n => okNear true (0+n)) 10 = true := by decide +kernel
theorem passes_true_1 : scan (fun n => okNear true (10+n)) 10 = true := by decide +kernel
theorem passes_true_2 : scan (fun n => okNear true (20+n)) 10 = true := by decide +kernel
theorem passes_true_3 : scan (fun n => okNear true (30+n)) 10 = true := by decide +kernel
theorem passes_true_4 : scan (fun n => okNear true (40+n)) 10 = true := by decide +kernel
theorem passes_true_5 : scan (fun n => okNear true (50+n)) 10 = true := by decide +kernel
theorem passes_true_6 : scan (fun n => okNear true (60+n)) 10 = true := by decide +kernel
theorem passes_true_7 : scan (fun n => okNear true (70+n)) 10 = true := by decide +kernel
theorem passes_true_8 : scan (fun n => okNear true (80+n)) 10 = true := by decide +kernel

theorem passes_near (i : Bool) {j : ℕ} (hj : j < 90) : okNear i j = true := by
  let k := j/10
  have hk : k < 9 := by unfold k; omega
  have he : scan (fun n => okNear i (10*k+n)) 10 = true := by
    cases i
    · match k with
      | 0 => exact passes_false_0
      | 1 => exact passes_false_1
      | 2 => exact passes_false_2
      | 3 => exact passes_false_3
      | 4 => exact passes_false_4
      | 5 => exact passes_false_5
      | 6 => exact passes_false_6
      | 7 => exact passes_false_7
      | 8 => exact passes_false_8
      | k+9 => omega
    · match k with
      | 0 => exact passes_true_0
      | 1 => exact passes_true_1
      | 2 => exact passes_true_2
      | 3 => exact passes_true_3
      | 4 => exact passes_true_4
      | 5 => exact passes_true_5
      | 6 => exact passes_true_6
      | 7 => exact passes_true_7
      | 8 => exact passes_true_8
      | k+9 => omega
  have hh := scan_elim he (show j%10 < 10 by omega)
  change okNear i (10*k+j%10) = true at hh
  rwa [show 10*k+j%10=j by unfold k; omega] at hh
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
