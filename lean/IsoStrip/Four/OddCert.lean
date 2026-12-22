import IsoStrip.Four.OddDefs

/-! # Four rows, odd `n`: the finite search, run by the kernel -/

namespace IsoStrip
namespace Four

set_option maxRecDepth 100000

def noW (_ : ℕ) (_ : List ℕ) : Bool := false
def noSh (_ : List ℕ) (_ _ : ℕ) (_ : List ℕ) (_ : ℕ) : Bool := false

theorem shapes0_ok : shapes0.all (shStep 1 noSh shapes1 1) = true := by decide +kernel
theorem shapes1_ok : shapes1.all (shStep 1 noSh shapes0 0) = true := by decide +kernel

def root (c : ℕ) : Bool :=
  stepK 1 14 0 0 0 1 c (near [] c) (noW 1 [c]) fun j sl' ag' => explore 1 14 noW (leaf shapes0) 35 1 [c] j sl' ag'

theorem root0 : root 0 = true := by decide +kernel
theorem root1 : root 1 = true := by decide +kernel
theorem root2 : root 2 = true := by decide +kernel
theorem root3 : root 3 = true := by decide +kernel
theorem root4 : root 4 = true := by decide +kernel
theorem root5 : root 5 = true := by decide +kernel
theorem root6 : root 6 = true := by decide +kernel
theorem root7 : root 7 = true := by decide +kernel
theorem root8 : root 8 = true := by decide +kernel
theorem root9 : root 9 = true := by decide +kernel
theorem root10 : root 10 = true := by decide +kernel
theorem root11 : root 11 = true := by decide +kernel
theorem root12 : root 12 = true := by decide +kernel
theorem root13 : root 13 = true := by decide +kernel
theorem root14 : root 14 = true := by decide +kernel
theorem root15 : root 15 = true := by decide +kernel

theorem explore_root : explore 1 14 noW (leaf shapes0) 36 0 [] 0 0 0 = true := by
  show (List.range 16).all root = true
  simp only [List.all_eq_true, List.mem_range]
  intro c hc
  interval_cases c
  exacts [root0, root1, root2, root3, root4, root5, root6, root7, root8, root9, root10, root11, root12, root13, root14, root15]

end Four
end IsoStrip
