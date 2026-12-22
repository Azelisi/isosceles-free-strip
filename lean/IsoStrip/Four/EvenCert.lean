import IsoStrip.Four.EvenDefs

/-! # Four rows, even `n`: the finite search, run by the kernel -/

namespace IsoStrip
namespace Four

set_option maxRecDepth 100000

theorem shapesE0_ok : shapesE0.all (shStep 0 cpSh shapesE1 1) = true := by decide +kernel
theorem shapesE1_ok : shapesE1.all (shStep 0 cpSh shapesE0 0) = true := by decide +kernel

def rootE (c : ℕ) : Bool :=
  stepK 0 14 0 0 0 1 c (near [] c) (cpW 1 [c]) fun j sl' ag' => explore 0 14 cpW (leaf shapesE0) 35 1 [c] j sl' ag'

theorem rootE0 : rootE 0 = true := by decide +kernel
theorem rootE1 : rootE 1 = true := by decide +kernel
theorem rootE2 : rootE 2 = true := by decide +kernel
theorem rootE3 : rootE 3 = true := by decide +kernel
theorem rootE4 : rootE 4 = true := by decide +kernel
theorem rootE5 : rootE 5 = true := by decide +kernel
theorem rootE6 : rootE 6 = true := by decide +kernel
theorem rootE7 : rootE 7 = true := by decide +kernel
theorem rootE8 : rootE 8 = true := by decide +kernel
theorem rootE9 : rootE 9 = true := by decide +kernel
theorem rootE10 : rootE 10 = true := by decide +kernel
theorem rootE11 : rootE 11 = true := by decide +kernel
theorem rootE12 : rootE 12 = true := by decide +kernel
theorem rootE13 : rootE 13 = true := by decide +kernel
theorem rootE14 : rootE 14 = true := by decide +kernel
theorem rootE15 : rootE 15 = true := by decide +kernel

theorem exploreE_root : explore 0 14 cpW (leaf shapesE0) 36 0 [] 0 0 0 = true := by
  show (List.range 16).all rootE = true
  simp only [List.all_eq_true, List.mem_range]
  intro c hc
  interval_cases c
  exacts [rootE0, rootE1, rootE2, rootE3, rootE4, rootE5, rootE6, rootE7, rootE8, rootE9, rootE10, rootE11, rootE12, rootE13, rootE14, rootE15]

end Four
end IsoStrip
