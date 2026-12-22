import IsoStrip.Effective
import Mathlib.Data.List.GetD

/-!
# Computability for general families (the last statement of thm:general)

Formulas of Presburger arithmetic `(ℕ, +, <)` are given as words (`code φ : List Tok`, Polish notation). There are primitive
recursive functions that take the word of a formula `φ`, the number `s`, the number `k` of rows (and `n`), and give the values
`T (fam s φ) n k`, a threshold, a period, and the limiting excess of the family `fam s φ` that `φ` defines.

No quantifier elimination is needed: the parameters of the back-and-forth lemma are found by recursion on the formula, and its
bounded form bounds the quantifiers.
-/

open Finset

namespace IsoStrip
namespace Formula

open Periodic Back Effective

/-! ### Syntax and semantics -/

/-- `((a, c), (b, e))` stands for `∑ a i * x i + c < ∑ b i * x i + e`. -/
abbrev Atom := (List ℕ × ℕ) × (List ℕ × ℕ)

inductive Fm
  | lt (a : Atom)
  | not (φ : Fm)
  | and (φ ψ : Fm)
  | ex (φ : Fm)

def dot (a v : List ℕ) : ℕ := ∑ i ∈ range v.length, a.getD i 0 * v.getD i 0

def Atom.Holds (a : Atom) (v : List ℕ) : Prop := dot a.1.1 v + a.1.2 < dot a.2.1 v + a.2.2

/-- Truth in `(ℕ, +, <)`. The variables are `x 0, x 1, …`; a quantifier under which there are `d` variables binds `x d`. -/
def Fm.Holds : Fm → List ℕ → Prop
  | .lt a, v => a.Holds v
  | .not φ, v => ¬ φ.Holds v
  | .and φ ψ, v => φ.Holds v ∧ ψ.Holds v
  | .ex φ, v => ∃ x : ℕ, φ.Holds (v ++ [x])

/-- Symbols: atoms, `¬` (0), `∧` (1), `∃` (2). -/
abbrev Tok := Atom ⊕ ℕ

/-- The word of a formula. -/
def Fm.code : Fm → List Tok
  | .lt a => [.inl a]
  | .not φ => φ.code ++ [.inr 0]
  | .and φ ψ => φ.code ++ (ψ.code ++ [.inr 1])
  | .ex φ => φ.code ++ [.inr 2]

/-! ### Parameters -/

def size (v : List ℕ) : ℕ := ∑ i ∈ range v.length, v.getD i 0

lemma getD_le_size (v : List ℕ) (i : ℕ) : v.getD i 0 ≤ size v := by
  by_cases h : i < v.length
  · exact single_le_sum (f := fun i => v.getD i 0) (fun _ _ => Nat.zero_le _) (mem_range.2 h)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

lemma getD_append_lt {v : List ℕ} {x i : ℕ} (h : i < v.length) : (v ++ [x]).getD i 0 = v.getD i 0 := List.getD_append _ _ _ _ h

lemma getD_append_last (v : List ℕ) (x : ℕ) : (v ++ [x]).getD v.length 0 = x := by simp

lemma size_append (v : List ℕ) (x : ℕ) : size (v ++ [x]) = size v + x := by
  unfold size
  rw [List.length_append, List.length_singleton, sum_range_succ, getD_append_last]
  congr 1
  exact sum_congr rfl fun i hi => getD_append_lt (mem_range.1 hi)

def atomDep (a : Atom) : ℕ × ℕ × ℕ := (size a.1.1 + size a.2.1 + 1, a.1.2 + a.2.2 + 1, 1)

/-- The truth of `φ` depends only on the atoms with these parameters. -/
def Fm.dep : Fm → ℕ × ℕ × ℕ
  | .lt a => atomDep a
  | .not φ => φ.dep
  | .and φ ψ => (φ.dep.1 + ψ.dep.1, φ.dep.2.1 + ψ.dep.2.1, φ.dep.2.2 * ψ.dep.2.2)
  | .ex φ => up φ.dep

lemma dep_pos (φ : Fm) : 1 ≤ φ.dep.1 ∧ 1 ≤ φ.dep.2.1 ∧ 1 ≤ φ.dep.2.2 := by
  induction φ with
  | lt a => simp [Fm.dep, atomDep]
  | not φ ih => exact ih
  | and φ ψ h1 h2 => exact ⟨by simp only [Fm.dep]; omega, by simp only [Fm.dep]; omega, Nat.mul_pos h1.2.2 h2.2.2⟩
  | ex φ ih => exact ⟨(up_pos ⟨ih.1, ih.2.2⟩).1, ih.2.1.trans le_up.2.1, (up_pos ⟨ih.1, ih.2.2⟩).2⟩

/-- A list as an integer vector. -/
def vec (d : ℕ) (v : List ℕ) : Fin d → ℤ := fun i => (v.getD i 0 : ℤ)

lemma vec_append {d : ℕ} {v : List ℕ} (h : v.length = d) (x : ℕ) : vec (d + 1) (v ++ [x]) = Fin.snoc (vec d v) (x : ℤ) := by
  subst h
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]; simp [vec]
  · rw [Fin.snoc_castSucc]
    simp only [vec, Fin.val_castSucc]
    rw [getD_append_lt i.2]

lemma dot_cast {d : ℕ} {v : List ℕ} (h : v.length = d) (a : List ℕ) : (dot a v : ℤ) = ∑ i : Fin d, (a.getD i 0 : ℤ) * vec d v i := by
  unfold dot
  rw [h, sum_range]; push_cast; rfl

lemma atom_lin {d : ℕ} {v : List ℕ} (h : v.length = d) (a : Atom) :
    a.Holds v ↔ 0 < lin (fun i : Fin d => (a.2.1.getD i 0 : ℤ) - a.1.1.getD i 0) ((a.2.2 : ℤ) - a.1.2) (vec d v) := by
  have : lin (fun i : Fin d => (a.2.1.getD i 0 : ℤ) - a.1.1.getD i 0) ((a.2.2 : ℤ) - a.1.2) (vec d v) =
      ((dot a.2.1 v : ℤ) + a.2.2) - ((dot a.1.1 v : ℤ) + a.1.2) := by
    rw [lin_sub, dot_cast h, dot_cast h]; rfl
  rw [this, sub_pos, Atom.Holds]
  exact_mod_cast Iff.rfl

lemma nonneg_partner {d : ℕ} {q : ℕ × ℕ × ℕ} (hA : 1 ≤ q.1) (hC : 1 ≤ q.2.1) {v w : Fin d → ℤ} {x : ℕ} {y : ℤ}
    (h : E q (Fin.snoc v (x : ℤ) : Fin (d + 1) → ℤ) (Fin.snoc w y)) : 0 ≤ y := by
  have := E_pos h hA (Fin.last d) (c := 1) (by rw [abs_one]; exact_mod_cast hC)
  rw [Fin.snoc_last, Fin.snoc_last] at this
  omega

/-- The truth of a formula depends only on the atoms with the parameters `φ.dep`. -/
theorem holds_congr (φ : Fm) : ∀ (d : ℕ) (v w : List ℕ), v.length = d → w.length = d → E φ.dep (vec d v) (vec d w) →
    (φ.Holds v ↔ φ.Holds w) := by
  induction φ with
  | lt a =>
    intro d v w hv hw h
    simp only [Fm.Holds]
    rw [atom_lin hv, atom_lin hw]
    refine h.pos _ _ (fun i => ?_) ?_
    · have := getD_le_size a.1.1 i; have := getD_le_size a.2.1 i
      simp only [Fm.dep, atomDep]; push_cast
      exact abs_le.2 ⟨by omega, by omega⟩
    · simp only [Fm.dep, atomDep]; push_cast
      exact abs_le.2 ⟨by omega, by omega⟩
  | not φ ih => intro d v w hv hw h; exact not_congr (ih d v w hv hw h)
  | and φ ψ h1 h2 =>
    intro d v w hv hw h
    exact and_congr (h1 d v w hv hw (E_mono h ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Dvd.intro _ rfl⟩))
      (h2 d v w hv hw (E_mono h ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Dvd.intro_left _ rfl⟩))
  | ex φ ih =>
    have one : ∀ (d : ℕ) (v w : List ℕ), v.length = d → w.length = d → E (Fm.ex φ).dep (vec d v) (vec d w) →
        (Fm.ex φ).Holds v → (Fm.ex φ).Holds w := by
      rintro d v w hv hw h ⟨x, hx⟩
      obtain ⟨p1, p2, p3⟩ := dep_pos φ
      obtain ⟨y, hy⟩ := back p1 p3 h x
      obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_partner p1 p2 hy)
      refine ⟨y, (ih (d + 1) (v ++ [x]) (w ++ [y]) (by simp [hv]) (by simp [hw]) ?_).1 hx⟩
      rw [vec_append hv, vec_append hw]; exact hy
    exact fun d v w hv hw h => ⟨one d v w hv hw h, one d w v hw hv h.symm⟩

/-! ### Bounded quantifiers -/

/-- The range of the quantifier under which there are `l` variables. -/
def rng (R U l : ℕ) : ℕ := R * (U * (R + 1) ^ l)

/-- Truth with bounded quantifiers. -/
def Fm.HB (R U : ℕ) : Fm → List ℕ → Prop
  | .lt a, v => a.Holds v
  | .not φ, v => ¬ φ.HB R U v
  | .and φ ψ, v => φ.HB R U v ∧ ψ.HB R U v
  | .ex φ, v => ∃ x < rng R U v.length + 1, φ.HB R U (v ++ [x])

lemma sum_vec {d : ℕ} {v : List ℕ} (h : v.length = d) : ∑ i, |vec d v i| = size v := by
  unfold size vec
  rw [h, sum_range]; push_cast
  exact sum_congr rfl fun i _ => Nat.abs_cast _

theorem HB_iff {R U : ℕ} (φ : Fm) : ∀ v : List ℕ, φ.dep.1 ≤ R → φ.dep.2.1 ≤ R → size v + 1 ≤ U * (R + 1) ^ v.length →
    (φ.HB R U v ↔ φ.Holds v) := by
  induction φ with
  | lt a => intro v _ _ _; exact Iff.rfl
  | not φ ih => intro v h1 h2 h; exact not_congr (ih v h1 h2 h)
  | and φ ψ i1 i2 =>
    intro v h1 h2 h
    simp only [Fm.dep] at h1 h2
    exact and_congr (i1 v (by omega) (by omega) h) (i2 v (by omega) (by omega) h)
  | ex φ ih =>
    intro v h1 h2 h
    obtain ⟨p1, p2, p3⟩ := dep_pos φ
    have l1 : φ.dep.1 ≤ R := le_up.1.trans h1
    have l2 : φ.dep.2.1 ≤ R := le_up.2.1.trans h2
    have inv : ∀ x, x ≤ rng R U v.length → size (v ++ [x]) + 1 ≤ U * (R + 1) ^ (v ++ [x]).length := by
      intro x hx
      rw [size_append, List.length_append, List.length_singleton, pow_succ]
      unfold rng at hx
      calc size v + x + 1 = (size v + 1) + x := by ring
        _ ≤ U * (R + 1) ^ v.length + R * (U * (R + 1) ^ v.length) := add_le_add h hx
        _ = _ := by ring
    constructor
    · rintro ⟨x, hx, hφ⟩
      exact ⟨x, (ih _ l1 l2 (inv x (by omega))).1 hφ⟩
    · rintro ⟨x, hφ⟩
      have hE : E (Fm.ex φ).dep (vec v.length v) (vec v.length v) := ⟨fun _ _ _ _ => Iff.rfl, fun _ => by simp⟩
      obtain ⟨y, hy, hb⟩ := back_bdd p1 p3 hE x
      obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_partner p1 p2 hy)
      rw [sum_vec rfl, Nat.abs_cast] at hb
      have hb' : y ≤ φ.dep.1.factorial * φ.dep.1 * size v + (φ.dep.1.factorial * φ.dep.2.1 + 1) + φ.dep.1.factorial * φ.dep.2.2 := by
        exact_mod_cast hb
      have hy' : y ≤ rng R U v.length := by
        have e1 : φ.dep.1.factorial * φ.dep.1 ≤ R := by simp only [Fm.dep, up] at h1; omega
        have e2 : (φ.dep.1.factorial * φ.dep.2.1 + 1) + φ.dep.1.factorial * φ.dep.2.2 ≤ R := by simp only [Fm.dep, up] at h2; omega
        have e3 := Nat.mul_le_mul_right (size v) e1
        have e4 := Nat.mul_le_mul_left R h
        unfold rng
        rw [Nat.mul_add, mul_one] at e4
        omega
      refine ⟨y, by omega, (ih _ l1 l2 (inv y hy')).2 ?_⟩
      refine (holds_congr φ (v.length + 1) (v ++ [x]) (v ++ [y]) (by simp) (by simp) ?_).1 hφ
      rw [vec_append rfl, vec_append rfl]; exact hy

/-! ### Recursion on words -/

section machine

variable {σ : Type*} [Inhabited σ]

def step (fa : Atom → σ) (fn fe : σ → σ) (fc : σ × σ → σ) (st : List σ) (t : Tok) : List σ :=
  Sum.casesOn t (fun a => fa a :: st) fun i =>
    if i = 0 then fn st.headI :: st.tail else if i = 1 then fc (st.tail.headI, st.headI) :: st.tail.tail else fe st.headI :: st.tail

/-- Evaluation of a word with a stack. -/
def run (fa : Atom → σ) (fn fe : σ → σ) (fc : σ × σ → σ) (w : List Tok) : σ := (w.foldl (step fa fn fe fc) []).headI

/-- The same recursion on formulas. -/
def Fm.val (fa : Atom → σ) (fn fe : σ → σ) (fc : σ × σ → σ) : Fm → σ
  | .lt a => fa a
  | .not φ => fn (φ.val fa fn fe fc)
  | .and φ ψ => fc (φ.val fa fn fe fc, ψ.val fa fn fe fc)
  | .ex φ => fe (φ.val fa fn fe fc)

lemma foldl_code (fa : Atom → σ) (fn fe : σ → σ) (fc : σ × σ → σ) (φ : Fm) :
    ∀ st, φ.code.foldl (step fa fn fe fc) st = φ.val fa fn fe fc :: st := by
  induction φ with
  | lt a => intro st; rfl
  | not φ ih => intro st; rw [Fm.code, List.foldl_append, ih]; rfl
  | and φ ψ h1 h2 => intro st; rw [Fm.code, List.foldl_append, h1, List.foldl_append, h2]; rfl
  | ex φ ih => intro st; rw [Fm.code, List.foldl_append, ih]; rfl

lemma run_code (fa : Atom → σ) (fn fe : σ → σ) (fc : σ × σ → σ) (φ : Fm) : run fa fn fe fc φ.code = φ.val fa fn fe fc := by
  rw [run, foldl_code]; rfl

lemma run_prim {α : Type*} [Primcodable α] [Primcodable σ] {fa : α → Atom → σ} {fn fe : α → σ → σ} {fc : α → σ × σ → σ}
    {w : α → List Tok} (ha : Primrec₂ fa) (hn : Primrec₂ fn) (he : Primrec₂ fe) (hc : Primrec₂ fc) (hw : Primrec w) :
    Primrec fun x => run (fa x) (fn x) (fe x) (fc x) (w x) := by
  refine Primrec.list_headI.comp (Primrec.list_foldl hw (Primrec.const []) (h := fun x p => step (fa x) (fn x) (fe x) (fc x) p.1 p.2) ?_)
  have hx : Primrec fun p : α × List σ × Tok => p.1 := Primrec.fst
  have hs : Primrec fun p : α × List σ × Tok => p.2.1 := Primrec.fst.comp Primrec.snd
  have ht : Primrec fun p : α × List σ × Tok => p.2.2 := Primrec.snd.comp Primrec.snd
  refine Primrec.sumCasesOn ht ?_ ?_
  · exact Primrec.list_cons.comp (ha.comp (hx.comp Primrec.fst) Primrec.snd) (hs.comp Primrec.fst)
  · have hx' := hx.comp (Primrec.fst (β := ℕ))
    have hs' := hs.comp (Primrec.fst (β := ℕ))
    have hh := Primrec.list_headI.comp hs'
    have htl := Primrec.list_tail.comp hs'
    exact Primrec.ite (pEq Primrec.snd (pC 0)) (Primrec.list_cons.comp (hn.comp hx' hh) htl)
      (Primrec.ite (pEq Primrec.snd (pC 1))
        (Primrec.list_cons.comp (hc.comp hx' ((Primrec.list_headI.comp htl).pair hh)) (Primrec.list_tail.comp htl))
        (Primrec.list_cons.comp (he.comp hx' hh) htl))

end machine

lemma size_prim : Primrec size := pSum Primrec.list_length ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd)

lemma dot_prim : Primrec₂ dot :=
  pSum (Primrec.list_length.comp Primrec.snd)
    (pMul ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma atom_prim : PrimrecRel Atom.Holds := by
  have a1 : Primrec fun p : Atom × List ℕ => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have a2 : Primrec fun p : Atom × List ℕ => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have a3 : Primrec fun p : Atom × List ℕ => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have a4 : Primrec fun p : Atom × List ℕ => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.nat_lt.comp (pAdd (dot_prim.comp a1 Primrec.snd) a2) (pAdd (dot_prim.comp a3 Primrec.snd) a4)

/-- The parameters as a function of the word. -/
def depW (w : List Tok) : ℕ × ℕ × ℕ :=
  run atomDep (fun q => q) up (fun p => (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2)) w

lemma depW_code (φ : Fm) : depW φ.code = φ.dep := by
  rw [depW, run_code]
  induction φ with
  | lt a => rfl
  | not φ ih => exact ih
  | and φ ψ h1 h2 => simp only [Fm.val, Fm.dep, h1, h2]
  | ex φ ih => simp only [Fm.val, Fm.dep, ih]

lemma depW_prim : Primrec depW := by
  have ha : Primrec atomDep := by
    have a1 : Primrec fun p : Atom => p.1.1 := Primrec.fst.comp Primrec.fst
    have a2 : Primrec fun p : Atom => p.1.2 := Primrec.snd.comp Primrec.fst
    have a3 : Primrec fun p : Atom => p.2.1 := Primrec.fst.comp Primrec.snd
    have a4 : Primrec fun p : Atom => p.2.2 := Primrec.snd.comp Primrec.snd
    exact (pAdd (pAdd (size_prim.comp a1) (size_prim.comp a3)) (pC 1)).pair ((pAdd (pAdd a2 a4) (pC 1)).pair (pC 1))
  have hc : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => ((p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2) : ℕ × ℕ × ℕ) := by
    have f : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => p.1 := Primrec.fst
    have g : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => p.2 := Primrec.snd
    exact (pAdd (Primrec.fst.comp f) (Primrec.fst.comp g)).pair
      ((pAdd (Primrec.fst.comp (Primrec.snd.comp f)) (Primrec.fst.comp (Primrec.snd.comp g))).pair
        (pMul (Primrec.snd.comp (Primrec.snd.comp f)) (Primrec.snd.comp (Primrec.snd.comp g))))
  exact run_prim (α := List Tok) (fa := fun _ => atomDep) (fn := fun _ q => q) (fe := fun _ => up)
    (fc := fun _ p => (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2)) (w := id)
    (ha.comp Primrec.snd) Primrec.snd (up_prim.comp Primrec.snd) (hc.comp Primrec.snd) Primrec.id

/-! ### Tables of satisfying assignments -/

/-- All lists of length at most `D` with entries at most `N`. -/
def envs (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | D + 1 => [] :: (envs N D).flatMap fun v => (List.range (N + 1)).map fun x => v ++ [x]

lemma mem_envs {N : ℕ} : ∀ {D : ℕ} {v : List ℕ}, v ∈ envs N D ↔ v.length ≤ D ∧ ∀ x ∈ v, x ≤ N := by
  intro D
  induction D with
  | zero =>
    intro v
    simp only [envs, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp, fun h => h.1⟩
  | succ D ih =>
    intro v
    simp only [envs, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | ⟨u, hu, x, hx, rfl⟩)
      · simp
      · obtain ⟨h1, h2⟩ := ih.1 hu
        refine ⟨by simpa using h1, fun z hz => ?_⟩
        rcases List.mem_append.1 hz with hz | hz
        · exact h2 z hz
        · rw [List.mem_singleton.1 hz]; omega
    · rintro ⟨h1, h2⟩
      rcases List.eq_nil_or_concat v with rfl | ⟨u, x, rfl⟩
      · exact Or.inl rfl
      · rw [List.concat_eq_append] at h1 h2 ⊢
        refine Or.inr ⟨u, ih.2 ⟨by simpa using h1, fun z hz => h2 z (by simp [hz])⟩, x, ?_, rfl⟩
        have := h2 x (by simp); omega

lemma envs_prim : Primrec₂ envs := by
  have hg : Primrec₂ fun (N : ℕ) (p : ℕ × List (List ℕ)) => ([] : List ℕ) :: p.2.flatMap fun v => (List.range (N + 1)).map fun x => v ++ [x] := by
    refine Primrec.list_cons.comp (Primrec.const []) (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_)
    refine Primrec.list_map (Primrec.list_range.comp (pAdd (Primrec.fst.comp Primrec.fst) (pC 1))) ?_
    exact Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine (Primrec.nat_rec (Primrec.const [[]]) hg).of_eq fun N D => ?_
  dsimp only
  induction D with
  | zero => rfl
  | succ D ih => simp only [envs]; rw [← ih]

/-- Parameters of a table: the list of assignments and `R`, `U`. -/
abbrev Tp := List (List ℕ) × ℕ × ℕ

open Classical in
noncomputable def tabW (e : Tp) (w : List Tok) : List (List ℕ) :=
  run (fun a => e.1.filter fun v => a.Holds v) (fun t => e.1.filter fun v => ¬ v ∈ t)
    (fun t => e.1.filter fun v => ∃ x ∈ List.range (rng e.2.1 e.2.2 v.length + 1), v ++ [x] ∈ t)
    (fun p => e.1.filter fun v => v ∈ p.1 ∧ v ∈ p.2) w

lemma tabW_spec {N D R U : ℕ} (hN : ∀ l ≤ D, rng R U l ≤ N) (φ : Fm) :
    ∀ v ∈ envs N D, v.length + φ.code.length ≤ D → (v ∈ tabW (envs N D, R, U) φ.code ↔ φ.HB R U v) := by
  classical
  unfold tabW
  rw [run_code]
  induction φ with
  | lt a => intro v hv _; simp only [Fm.val, List.mem_filter, hv, true_and, decide_eq_true_eq]; rfl
  | not φ ih =>
    intro v hv h
    rw [Fm.code, List.length_append] at h
    simp only [Fm.val, List.mem_filter, hv, true_and, decide_eq_true_eq]
    exact not_congr (ih v hv (by omega))
  | and φ ψ h1 h2 =>
    intro v hv h
    rw [Fm.code, List.length_append, List.length_append] at h
    simp only [Fm.val, List.mem_filter, hv, true_and, decide_eq_true_eq]
    exact and_congr (h1 v hv (by omega)) (h2 v hv (by omega))
  | ex φ ih =>
    intro v hv h
    rw [Fm.code, List.length_append, List.length_singleton] at h
    simp only [List.mem_range] at ih
    simp only [Fm.val, List.mem_filter, hv, true_and, decide_eq_true_eq, List.mem_range]
    refine exists_congr fun x => and_congr_right fun hx => ih (v ++ [x]) ?_ (by rw [List.length_append, List.length_singleton]; omega)
    obtain ⟨a, b⟩ := mem_envs.1 hv
    refine mem_envs.2 ⟨by rw [List.length_append, List.length_singleton]; omega, fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact b z hz
    · rw [List.mem_singleton.1 hz]; have := hN v.length (by omega); omega

lemma mem_prim : PrimrecRel fun (v : List ℕ) (t : List (List ℕ)) => v ∈ t := by
  have h : PrimrecRel fun (t : List (List ℕ)) (v : List ℕ) => ∃ a ∈ t, a = v :=
    PrimrecRel.exists_mem_list (R := fun a v : List ℕ => a = v) Primrec.eq
  exact (h.comp Primrec.snd Primrec.fst).of_eq fun p => by simp

lemma filter_prim {α : Type*} [Primcodable α] {f : α → List (List ℕ)} (hf : Primrec f) {p : List ℕ → α → Prop} (hp : PrimrecRel p)
    [∀ a, DecidablePred fun v => p v a] : Primrec fun a => (f a).filter fun v => p v a := by
  classical
  exact ((PrimrecRel.listFilter hp).comp hf Primrec.id).of_eq fun a => by simp only [id]

lemma rng_prim {α : Type*} [Primcodable α] {R U l : α → ℕ} (hR : Primrec R) (hU : Primrec U) (hl : Primrec l) :
    Primrec fun a => rng (R a) (U a) (l a) := pMul hR (pMul hU (pPow (pAdd hR (pC 1)) hl))

lemma tabW_prim : Primrec₂ tabW := by
  classical
  have e1 : Primrec fun p : (Tp × List Tok) × List (List ℕ) => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  refine run_prim (w := fun x : Tp × List Tok => x.2)
    (fa := fun x a => x.1.1.filter fun v => a.Holds v)
    (fn := fun x t => x.1.1.filter fun v => ¬ v ∈ t)
    (fe := fun x t => x.1.1.filter fun v => ∃ y ∈ List.range (rng x.1.2.1 x.1.2.2 v.length + 1), v ++ [y] ∈ t)
    (fc := fun x p => x.1.1.filter fun v => v ∈ p.1 ∧ v ∈ p.2) ?_ ?_ ?_ ?_ Primrec.snd
  · exact filter_prim (α := (Tp × List Tok) × Atom) (p := fun v x => x.2.Holds v) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (atom_prim.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  · exact filter_prim (α := (Tp × List Tok) × List (List ℕ)) (p := fun v x => ¬ v ∈ x.2) e1
      (mem_prim.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).not
  · refine filter_prim (α := (Tp × List Tok) × List (List ℕ))
      (p := fun v x => ∃ y ∈ List.range (rng x.1.1.2.1 x.1.1.2.2 v.length + 1), v ++ [y] ∈ x.2) e1 ?_
    have hx : Primrec fun p : List ℕ × (Tp × List Tok) × List (List ℕ) => p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hr := pAdd (rng_prim (Primrec.fst.comp (Primrec.snd.comp hx)) (Primrec.snd.comp (Primrec.snd.comp hx))
      (Primrec.list_length.comp (Primrec.fst (β := (Tp × List Tok) × List (List ℕ))))) (pC 1)
    refine (pExists (R := fun y p => p.1 ++ [y] ∈ p.2.2) hr ?_).of_eq fun p => by simp
    exact mem_prim.comp (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd) Primrec.fst) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  · exact filter_prim (α := (Tp × List Tok) × List (List ℕ) × List (List ℕ)) (p := fun v x => v ∈ x.2.1 ∧ v ∈ x.2.2)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      ((mem_prim.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).and
        (mem_prim.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

/-! ### Evaluation of a word -/

/-- `U` is a bound for the assignment, `D` for the number of variables. -/
def EvalW (w : List Tok) (v : List ℕ) : Prop :=
  v ∈ tabW (envs (rng ((depW w).1 + (depW w).2.1) (size v + 1) (v.length + w.length) + size v) (v.length + w.length),
    (depW w).1 + (depW w).2.1, size v + 1) w

theorem evalW_code (φ : Fm) (v : List ℕ) : EvalW φ.code v ↔ φ.Holds v := by
  unfold EvalW
  rw [depW_code]
  obtain ⟨R, hR⟩ : ∃ R, φ.dep.1 + φ.dep.2.1 = R := ⟨_, rfl⟩
  rw [hR]
  have hN : ∀ l ≤ v.length + φ.code.length, rng R (size v + 1) l ≤ rng R (size v + 1) (v.length + φ.code.length) + size v :=
    fun l hl => le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hl)))
  have hv : v ∈ envs (rng R (size v + 1) (v.length + φ.code.length) + size v) (v.length + φ.code.length) := by
    refine mem_envs.2 ⟨Nat.le_add_right _ _, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := getD_le_size v i
    rw [List.getD_eq_getElem _ _ hi] at this
    omega
  rw [tabW_spec hN φ v hv le_rfl]
  exact HB_iff φ v (by omega) (by omega) (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))

theorem evalW_prim : PrimrecRel EvalW := by
  have hw : Primrec fun p : List Tok × List ℕ => p.1 := Primrec.fst
  have hv : Primrec fun p : List Tok × List ℕ => p.2 := Primrec.snd
  have hd := depW_prim.comp hw
  have hR := pAdd (Primrec.fst.comp hd) (Primrec.fst.comp (Primrec.snd.comp hd))
  have hS := size_prim.comp hv
  have hU := pAdd hS (pC 1)
  have hD := pAdd (Primrec.list_length.comp hv) (Primrec.list_length.comp hw)
  exact mem_prim.comp hv (tabW_prim.comp ((envs_prim.comp (pAdd (rng_prim hR hU hD) hS) hD).pair (hR.pair hU)) hw)

/-! ### Families -/

/-- The assignment of a tuple: first the columns, then the rows. -/
def env {s : ℕ} (P : Fin s → Pt) : List ℕ := (List.ofFn fun i => (P i).1.toNat) ++ List.ofFn fun i => (P i).2.toNat

/-- The family defined by `φ`: tuples of `s` points with coordinates in `ℕ`, with the columns as the variables `x 0, …, x (s-1)`
and the rows as the variables `x s, …, x (2s-1)`. -/
def fam (s : ℕ) (φ : Fm) : (Fin s → Pt) → Prop := fun P => (∀ i, 0 ≤ (P i).1 ∧ 0 ≤ (P i).2) ∧ φ.Holds (env P)

lemma vec_env {s : ℕ} (a b : Fin s → ℕ) :
    vec (s + s) (List.ofFn a ++ List.ofFn b) = Fin.append (fun i => (a i : ℤ)) fun i => (b i : ℤ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    simp only [vec, Fin.val_castAdd]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp
  · rw [Fin.append_right]
    simp only [vec, Fin.val_natAdd]
    rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp

def qq (p : ℕ × ℕ × ℕ) (s k : ℕ) : ℕ × ℕ × ℕ := (p.1, p.2.1 + s * (p.1 * k), p.2.2)

theorem fam_stable (s k : ℕ) (φ : Fm) : Stable (qq φ.dep s k) k (fam s φ) := by
  rintro r hr v w hv hw h ⟨_, hF⟩
  refine ⟨fun i => ⟨by have := hw i; dsimp only; omega, (hr i).1⟩, ?_⟩
  refine (holds_congr φ (s + s) _ _ (by simp [env]) (by simp [env]) ?_).1 hF
  unfold env
  rw [vec_env, vec_env]
  have ev : (fun i => (((v i).toNat : ℕ) : ℤ)) = v := funext fun i => Int.toNat_of_nonneg (by have := hv i; omega)
  have ew : (fun i => (((w i).toNat : ℕ) : ℤ)) = w := funext fun i => Int.toNat_of_nonneg (by have := hw i; omega)
  have er : (fun i => (((r i).toNat : ℕ) : ℤ)) = r := funext fun i => Int.toNat_of_nonneg (hr i).1
  simp only [ev, ew, er]
  have key : ∀ (a : Fin (s + s) → ℤ) (c : ℤ) (u : Fin s → ℤ), lin a c (Fin.append u r) =
      lin (fun i => a (Fin.castAdd s i)) (c + ∑ i, a (Fin.natAdd s i) * r i) u := by
    intro a c u
    simp only [lin, Fin.sum_univ_add, Fin.append_left, Fin.append_right]; ring
  refine ⟨fun a c ha hc => ?_, fun i => ?_⟩
  · rw [key, key]
    refine h.pos _ _ (fun i => ha _) ?_
    refine (abs_add_le _ _).trans ?_
    simp only [qq]; push_cast
    refine add_le_add hc ((abs_sum_le_sum_abs _ _).trans ?_)
    calc ∑ i, |a (Fin.natAdd s i) * r i| ≤ ∑ _i : Fin s, (φ.dep.1 : ℤ) * k := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hr i).1]
          exact mul_le_mul (ha _) (hr i).2.le (hr i).1 (by positivity)
      _ = _ := by simp
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact h.mod i
    · rw [Fin.append_right, Fin.append_right, sub_self]; exact dvd_zero _

/-! ### The values -/

/-- The parameters: the word and `s`. -/
abbrev Inp := List Tok × ℕ

def envL (k : ℕ) (L : List ℕ) : List ℕ := (L.map fun i => i / k + 1) ++ L.map fun i => i % k

/-- The set with mask `m` contains no member of the family. -/
def GoodF (x : Inp) (m n k : ℕ) : Prop :=
  ∀ L ∈ envs (n * k) x.2, L.length = x.2 → (∀ i ∈ L, i < n * k ∧ m / 2 ^ i % 2 = 1) → ¬ EvalW x.1 (envL k L)

lemma env_pt {s : ℕ} (k : ℕ) (g : Fin s → ℕ) : env (fun i => pt k (g i)) = envL k (List.ofFn g) := by
  unfold env envL
  rw [List.map_ofFn, List.map_ofFn]
  rfl

lemma goodF_iff (φ : Fm) (s m n k : ℕ) : GoodF (φ.code, s) m n k ↔ Free (fam s φ) (cells m n k : Set Pt) := by
  constructor
  · rintro h P hP ⟨-, hφ⟩
    have : ∀ i, ∃ j, pt k j = P i := fun i => by
      obtain ⟨j, -, hj⟩ := pt_mem.1 (cells_strip _ (mem_coe.1 (hP i))); exact ⟨j, hj⟩
    choose g hg using this
    obtain rfl : (fun i => pt k (g i)) = P := funext hg
    have hc : ∀ i ∈ List.ofFn g, i < n * k ∧ m / 2 ^ i % 2 = 1 := by
      intro i hi
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hi
      exact pt_cells.1 (mem_coe.1 (hP j))
    refine h (List.ofFn g) (mem_envs.2 ⟨by simp, fun i hi => (hc i hi).1.le⟩) (by simp) hc ?_
    rw [evalW_code, ← env_pt]; exact hφ
  · intro h L _ hL hc hφ
    dsimp only at hL
    obtain ⟨g, rfl⟩ : ∃ g : Fin s → ℕ, List.ofFn g = L := by subst hL; exact ⟨L.get, List.ofFn_get L⟩
    rw [evalW_code, ← env_pt] at hφ
    refine h (fun i => pt k (g i)) (fun i => mem_coe.2 (pt_cells.2 (hc _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)))) ⟨fun i => ?_, hφ⟩
    exact ⟨by simp only [pt]; positivity, by simp only [pt]; positivity⟩

def HasF (x : Inp) (n k c : ℕ) : Prop := ∃ m < 2 ^ (n * k), cnt m (n * k) = c ∧ GoodF x m n k

open Classical in
/-- The value as a function of the word, `s`, `n` and `k`. -/
noncomputable def TW (x : Inp) (y : ℕ × ℕ) : ℕ := Nat.findGreatest (fun c => HasF x y.1 y.2 c) (y.1 * y.2)

theorem TW_eq (φ : Fm) (s n k : ℕ) : TW (φ.code, s) (n, k) = T (fam s φ) n k := by
  classical
  unfold TW
  dsimp only
  apply le_antisymm
  · obtain ⟨c, hc⟩ : ∃ c, Nat.findGreatest (fun c => HasF (φ.code, s) n k c) (n * k) = c := ⟨_, rfl⟩
    rw [hc]
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨m, _, h1, h2⟩ := Nat.findGreatest_of_ne_zero hc h0.ne'
      rw [← h1, ← card_cells]
      exact le_T cells_strip ((goodF_iff φ s m n k).1 h2)
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_filter, mem_powerset] at hS
    have hs := mem_strip.1 hS.1
    obtain ⟨m, hm, rfl⟩ := exists_mask hs
    refine Nat.le_findGreatest ?_ ⟨m, hm, (card_cells m n k).symm, (goodF_iff φ s m n k).2 hS.2⟩
    have := card_le_card hS.1
    rw [card_product, Int.card_Icc, Int.card_Ico] at this
    simpa using this

lemma envL_prim : Primrec₂ envL := by
  have hk : Primrec fun p : (ℕ × List ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  exact Primrec.list_append.comp (Primrec.list_map Primrec.snd (pAdd (pDiv Primrec.snd hk) (pC 1)))
    (Primrec.list_map Primrec.snd (pMod Primrec.snd hk))

lemma goodF_prim : PrimrecPred fun p : ℕ × (Inp × ℕ × ℕ) × ℕ => GoodF p.2.1.1 p.1 p.2.1.2.1 p.2.1.2.2 := by
  have hm : Primrec fun p : ℕ × (Inp × ℕ × ℕ) × ℕ => p.1 := Primrec.fst
  have hx : Primrec fun p : ℕ × (Inp × ℕ × ℕ) × ℕ => p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hy : Primrec fun p : ℕ × (Inp × ℕ × ℕ) × ℕ => p.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs := Primrec.snd.comp hx
  have hk := Primrec.snd.comp hy
  have hN := pMul (Primrec.fst.comp hy) hk
  have hbit : PrimrecRel fun (i : ℕ) (q : List ℕ × ℕ × (Inp × ℕ × ℕ) × ℕ) =>
      i < q.2.2.1.2.1 * q.2.2.1.2.2 ∧ q.2.1 / 2 ^ i % 2 = 1 := by
    have hq : Primrec fun p : ℕ × List ℕ × ℕ × (Inp × ℕ × ℕ) × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
    exact (Primrec.nat_lt.comp Primrec.fst (hN.comp hq)).and
      (pEq (pMod (pDiv (hm.comp hq) (pPow (pC 2) Primrec.fst)) (pC 2)) (pC 1))
  have hall : PrimrecPred fun q : List ℕ × ℕ × (Inp × ℕ × ℕ) × ℕ =>
      ∀ i ∈ q.1, i < q.2.2.1.2.1 * q.2.2.1.2.2 ∧ q.2.1 / 2 ^ i % 2 = 1 :=
    (PrimrecRel.forall_mem_list hbit).comp Primrec.fst Primrec.id
  have hR : PrimrecRel fun (L : List ℕ) (p : ℕ × (Inp × ℕ × ℕ) × ℕ) => L.length = p.2.1.1.2 →
      (∀ i ∈ L, i < p.2.1.2.1 * p.2.1.2.2 ∧ p.1 / 2 ^ i % 2 = 1) → ¬ EvalW p.2.1.1.1 (envL p.2.1.2.2 L) := by
    refine pImp (pEq (Primrec.list_length.comp Primrec.fst) (hs.comp Primrec.snd)) (pImp hall ?_)
    exact (evalW_prim.comp ((Primrec.fst.comp hx).comp Primrec.snd) (envL_prim.comp (hk.comp Primrec.snd) Primrec.fst)).not
  exact (PrimrecRel.forall_mem_list hR).comp (envs_prim.comp hN hs) Primrec.id

theorem TW_prim : Primrec₂ TW := by
  classical
  have h : PrimrecRel fun (z : Inp × ℕ × ℕ) (c : ℕ) => HasF z.1 z.2.1 z.2.2 c := by
    unfold HasF
    have hN : Primrec fun p : (Inp × ℕ × ℕ) × ℕ => p.1.2.1 * p.1.2.2 :=
      pMul (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    refine pExists (pPow (pC 2) hN) (PrimrecPred.and (pEq (pSum (hN.comp Primrec.snd) ?_) (Primrec.snd.comp Primrec.snd)) goodF_prim)
    exact pMod (pDiv (Primrec.fst.comp Primrec.fst) (pPow (pC 2) Primrec.snd)) (pC 2)
  exact Primrec.nat_findGreatest (pMul (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) h

/-! ### Threshold, period, limiting excess -/

def parW (x : Inp) (k : ℕ) : ℕ × ℕ × ℕ := par k (Ck k) x.2 (qq (depW x.1) x.2 k)

lemma parW_prim : Primrec₂ parW := by
  have hd : Primrec fun p : Inp × ℕ => depW p.1.1 := depW_prim.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec fun p : Inp × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hk : Primrec fun p : Inp × ℕ => p.2 := Primrec.snd
  have h1 := Primrec.fst.comp hd
  have hq : Primrec fun p : Inp × ℕ => qq (depW p.1.1) p.1.2 p.2 :=
    h1.pair ((pAdd (Primrec.fst.comp (Primrec.snd.comp hd)) (pMul hs (pMul h1 hk))).pair (Primrec.snd.comp (Primrec.snd.comp hd)))
  have h := par_prim.comp ((hk.pair hs).pair hq)
  dsimp only at h
  unfold parW
  exact h

def NW (x : Inp) (k : ℕ) : ℕ := (parW x k).2.1 + 1
def PW (x : Inp) (k : ℕ) : ℕ := (parW x k).2.2

open Classical in
noncomputable def EW (x : Inp) (k : ℕ) : ℕ :=
  Nat.findGreatest (fun c => ∃ i < PW x k, TW x (NW x k + i, k) = NW x k + i + c) (2 * (k * k) * Ck k)

lemma proj_prim {f : Inp → ℕ → ℕ × ℕ × ℕ} (hf : Primrec₂ f) :
    Primrec₂ (fun x k => (f x k).2.1 + 1) ∧ Primrec₂ fun x k => (f x k).2.2 :=
  ⟨pAdd (Primrec.fst.comp (Primrec.snd.comp hf)) (pC 1), Primrec.snd.comp (Primrec.snd.comp hf)⟩

lemma NW_prim : Primrec₂ NW := (proj_prim parW_prim).1
lemma PW_prim : Primrec₂ PW := (proj_prim parW_prim).2

lemma EW_prim : Primrec₂ EW := by
  classical
  have hR : PrimrecRel fun (z : Inp × ℕ) (c : ℕ) => ∃ i < PW z.1 z.2, TW z.1 (NW z.1 z.2 + i, z.2) = NW z.1 z.2 + i + c := by
    refine pExists (PW_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) ?_
    have hz : Primrec fun p : ℕ × (Inp × ℕ) × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
    have hn : Primrec fun p : ℕ × (Inp × ℕ) × ℕ => NW p.2.1.1 p.2.1.2 + p.1 := pAdd (NW_prim.comp (Primrec.fst.comp hz) (Primrec.snd.comp hz)) Primrec.fst
    exact pEq (TW_prim.comp (Primrec.fst.comp hz) (hn.pair (Primrec.snd.comp hz))) (pAdd hn (Primrec.snd.comp Primrec.snd))
  exact Primrec.nat_findGreatest (pMul (pMul (pC 2) (pMul Primrec.snd Primrec.snd)) (Ck_prim.comp Primrec.snd)) hR

/-- **Computability for general families** (the last statement of thm:general). There are primitive recursive functions
`t`, `N`, `P`, `e` that take the word of a formula `φ` and the number `s` of points, such that `t` gives all values of `T` for the
family defined by `φ`. If this family contains all triangles of type (α) and some row contains no member of it, then `N` and `P`
give a threshold and a period, and `e` gives the limiting excess. -/
theorem general_effective : ∃ (t : List Tok × ℕ → ℕ × ℕ → ℕ) (N P e : List Tok × ℕ → ℕ → ℕ),
    Primrec₂ t ∧ Primrec₂ N ∧ Primrec₂ P ∧ Primrec₂ e ∧ ∀ (φ : Fm) (s k : ℕ),
      (∀ n, t (φ.code, s) (n, k) = T (fam s φ) n k) ∧
      (HasAlpha k (fam s φ) → FreeRow k (fam s φ) →
        1 ≤ P (φ.code, s) k ∧
        (∀ n, N (φ.code, s) k ≤ n → T (fam s φ) (n + P (φ.code, s) k) k = T (fam s φ) n k + P (φ.code, s) k) ∧
        (∃ n0, ∀ n, n0 ≤ n → T (fam s φ) n k ≤ n + e (φ.code, s) k) ∧
        ∀ m, ∃ n, m ≤ n ∧ T (fam s φ) n k = n + e (φ.code, s) k) := by
  classical
  refine ⟨TW, NW, PW, EW, TW_prim, NW_prim, PW_prim, EW_prim, fun φ s k => ⟨fun n => TW_eq φ s n k, fun hα hr => ?_⟩⟩
  have hC : Doubling (2 * (k * k) + 1) (Ck k) := doubling_Cb (by omega)
  have hM : 1 ≤ (qq φ.dep s k).2.2 := (dep_pos φ).2.2
  have hP : 1 ≤ PW (φ.code, s) k := by unfold PW parW; rw [depW_code]; exact par_pos hM
  have hper : ∀ n, NW (φ.code, s) k ≤ n → T (fam s φ) (n + PW (φ.code, s) k) k = T (fam s φ) n k + PW (φ.code, s) k := by
    unfold NW PW parW
    rw [depW_code]
    exact fun n hn => periodic hC hM hα hr (fam_stable s k φ) hn
  have hb := T_le hC hα hr
  refine ⟨hP, hper, ?_⟩
  unfold EW
  simp only [TW_eq]
  generalize 2 * (k * k) * Ck k = C at hb ⊢
  generalize NW (φ.code, s) k = N at hper ⊢
  generalize PW (φ.code, s) k = P at hper hP ⊢
  exact limit_excess (t := fun n => T (fam s φ) n k) hP hb hper

/-! ### An example: the triangles of type (α) -/

/-- `x 0 < x 1`, `x 0 + x 1 = 2 * x 2`, `x 3 = x 4`, `x 3 ≠ x 5`. -/
def alphaFm : Fm :=
  .and (.lt (([1], 0), ([0, 1], 0))) (.and (.not (.lt (([1, 1], 0), ([0, 0, 2], 0)))) (.and (.not (.lt (([0, 0, 2], 0), ([1, 1], 0))))
    (.and (.not (.lt (([0, 0, 0, 1], 0), ([0, 0, 0, 0, 1], 0)))) (.and (.not (.lt (([0, 0, 0, 0, 1], 0), ([0, 0, 0, 1], 0))))
      (.not (.and (.not (.lt (([0, 0, 0, 1], 0), ([0, 0, 0, 0, 0, 1], 0)))) (.not (.lt (([0, 0, 0, 0, 0, 1], 0), ([0, 0, 0, 1], 0))))))))))

lemma alphaFm_iff (P : Fin 3 → Pt) : fam 3 alphaFm P ↔ (∀ i, 0 ≤ (P i).1 ∧ 0 ≤ (P i).2) ∧
    (P 0).1 < (P 1).1 ∧ (P 0).1 + (P 1).1 = 2 * (P 2).1 ∧ (P 0).2 = (P 1).2 ∧ (P 0).2 ≠ (P 2).2 := by
  refine and_congr_right fun h => ?_
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [alphaFm, Fm.Holds, Atom.Holds, dot, env, List.ofFn_succ, sum_range_succ]
  omega

/-- The hypotheses of `general_effective` hold for this family. -/
theorem alphaFm_hyp {k : ℕ} (hk : 1 ≤ k) : HasAlpha k (fam 3 alphaFm) ∧ FreeRow k (fam 3 alphaFm) := by
  refine ⟨fun a b m y y' ha hb hab hm hy y0 _ y0' _ => ?_, 0, le_rfl, by exact_mod_cast hk, fun P hP h => ?_⟩
  · rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨![(a, y), (b, y), (m, y')], (alphaFm_iff _).2 ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
      · fin_cases i <;> simp <;> omega
      · simp; omega
      · fin_cases i <;> simp
    · refine ⟨![(b, y), (a, y), (m, y')], (alphaFm_iff _).2 ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
      · fin_cases i <;> simp <;> omega
      · simp; omega
      · fin_cases i <;> simp
  · exact ((alphaFm_iff P).1 h).2.2.2.2 ((hP 0).trans (hP 2).symm)

end Formula
end IsoStrip
