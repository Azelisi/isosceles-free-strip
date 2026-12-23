import IsoStrip.Bounded.Blocks
import IsoStrip.Periodic.Back

/-!
# Eventual periodicity of the excess, for general forbidden families (Paper B, Theorems 11 and 13)

A family is a predicate `F` on `s`-tuples of points. It is `Stable q k` if, for fixed rows in `[0,k)`, its truth depends only on
the inequalities and congruences with the parameters `q` satisfied by the columns. Presburger definable families are stable.
If `F` contains all triangles of type (α) and some row contains no member of `F`, then `T F n k - n` is eventually periodic in
`n`, with an explicit threshold and an explicit period.
-/

open Finset

namespace IsoStrip
namespace Periodic

open Blocks Back

/-! ### Reading off atoms -/

variable {d : ℕ} {q : ℕ × ℕ × ℕ} {v w : Fin d → ℤ}

lemma E_sub (h : E q v w) (hA : 1 ≤ q.1) (a b : Fin d) {c : ℤ} (hc : |c| ≤ q.2.1) :
    0 < v a - v b + c ↔ 0 < w a - w b + c := by
  have key : ∀ u : Fin d → ℤ, lin (fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)) c u = u a - u b + c := by
    intro u; simp [lin, sub_mul, sum_sub_distrib]
  have := h.pos (fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)) c (fun i => by
    have : (1 : ℤ) ≤ q.1 := by exact_mod_cast hA
    refine le_trans ?_ this
    split_ifs <;> simp) hc
  rwa [key, key] at this

lemma E_pos (h : E q v w) (hA : 1 ≤ q.1) (a : Fin d) {c : ℤ} (hc : |c| ≤ q.2.1) : 0 < v a + c ↔ 0 < w a + c := by
  have key : ∀ u : Fin d → ℤ, lin (fun i => if i = a then 1 else 0) c u = u a + c := by
    intro u; simp [lin]
  have := h.pos (fun i => if i = a then 1 else 0) c (fun i => by
    have : (1 : ℤ) ≤ q.1 := by exact_mod_cast hA
    refine le_trans ?_ this
    split_ifs <;> simp) hc
  rwa [key, key] at this

lemma E_neg (h : E q v w) (hA : 1 ≤ q.1) (a : Fin d) {c : ℤ} (hc : |c| ≤ q.2.1) : 0 < -v a + c ↔ 0 < -w a + c := by
  have key : ∀ u : Fin d → ℤ, lin (fun i => if i = a then -1 else 0) c u = -u a + c := by
    intro u; simp [lin]
  have := h.pos (fun i => if i = a then -1 else 0) c (fun i => by
    have : (1 : ℤ) ≤ q.1 := by exact_mod_cast hA
    refine le_trans ?_ this
    split_ifs <;> simp) hc
  rwa [key, key] at this

lemma E_right {m : ℕ} {x y : Fin m → ℤ} (h : E q (Fin.append v x) (Fin.append w y)) : E q x y := by
  refine ⟨fun a c ha hc => ?_, fun i => ?_⟩
  · have key : ∀ (u : Fin d → ℤ) (z : Fin m → ℤ), lin (Fin.append (fun _ => 0) a) c (Fin.append u z) = lin a c z := by
      intro u z; simp [lin, Fin.sum_univ_add]
    have := h.pos (Fin.append (fun _ => 0) a) c (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp
      · simpa using ha i) hc
    rwa [key, key] at this
  · have := h.mod (Fin.natAdd d i)
    simpa using this

lemma E_mono {q' : ℕ × ℕ × ℕ} (h : E q v w) (hq : q'.1 ≤ q.1 ∧ q'.2.1 ≤ q.2.1 ∧ q'.2.2 ∣ q.2.2) : E q' v w :=
  Eqv.mono h hq.1 hq.2.1 hq.2.2

/-! ### Families -/

variable {s : ℕ}

/-- No member of `F` has all its points in `S`. -/
def Free (F : (Fin s → Pt) → Prop) (S : Set Pt) : Prop := ∀ P : Fin s → Pt, (∀ i, P i ∈ S) → ¬ F P

/-- For fixed rows in `[0,k)` the truth of `F` depends only on the atoms with parameters `q`. -/
def Stable (q : ℕ × ℕ × ℕ) (k : ℕ) (F : (Fin s → Pt) → Prop) : Prop :=
  ∀ r : Fin s → ℤ, (∀ i, 0 ≤ r i ∧ r i < k) → ∀ v w : Fin s → ℤ, (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ w i) → E q v w →
    F (fun i => (v i, r i)) → F (fun i => (w i, r i))

/-- `F` contains all triangles of type (α) in the columns `≥ 1` and the rows `[0,k)`. -/
def HasAlpha (k : ℕ) (F : (Fin s → Pt) → Prop) : Prop :=
  ∀ a b m y y' : ℤ, 1 ≤ a → 1 ≤ b → a ≠ b → a + b = 2 * m → y' ≠ y → 0 ≤ y → y < k → 0 ≤ y' → y' < k →
    ∃ P : Fin s → Pt, F P ∧ ∀ i, P i = (a, y) ∨ P i = (b, y) ∨ P i = (m, y')

lemma alphaFree_of_free {k n : ℕ} {F : (Fin s → Pt) → Prop} (hF : HasAlpha k F) {S : Set Pt} (hS : ∀ P ∈ S, InStrip n k P)
    (h : Free F S) : AlphaFree S := by
  intro a b m y y' hab hm hy ha hb hc
  have h1 := hS _ ha
  have h2 := hS _ hc
  have h3 := hS _ hb
  simp only [InStrip] at h1 h2 h3
  obtain ⟨P, hP, hP'⟩ := hF a b m y y' h1.1 h3.1 hab hm hy h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2
  refine h P (fun i => ?_) hP
  rcases hP' i with e | e | e <;> rw [e] <;> assumption

/-! ### Sums over blocks -/

lemma sum_blocks (f : ℤ → ℤ) (t : ℕ → ℤ) (B : ℕ) (ht : ∀ i < B, t i ≤ t (i + 1)) :
    t 0 ≤ t B ∧ ∑ x ∈ Ioc (t 0) (t B), f x = ∑ i ∈ range B, ∑ x ∈ Ioc (t i) (t (i + 1)), f x := by
  induction B with
  | zero => simp
  | succ B ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => ht i (by omega)
    have h3 := ht B (by omega)
    refine ⟨h1.trans h3, ?_⟩
    rw [sum_range_succ, ← h2, ← sum_union (disjoint_left.2 fun x hx hx' => by rw [mem_Ioc] at hx hx'; omega)]
    congr 1
    ext x; simp only [mem_union, mem_Ioc]; omega

/-- The points of `S` in column `x`. -/
def colc (k : ℕ) (S : Finset Pt) (x : ℤ) : ℕ := #((Ico 0 (k : ℤ)).filter fun y => (x, y) ∈ S)

lemma card_eq_sum {n k : ℕ} {S : Finset Pt} (hS : ∀ P ∈ S, InStrip n k P) :
    (#S : ℤ) - n = ∑ x ∈ Ioc 0 (n : ℤ), ((colc k S x : ℤ) - 1) := by
  classical
  have h1 : #S = ∑ x ∈ Ioc 0 (n : ℤ), colc k S x := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Ioc 0 (n : ℤ)) fun P hP => by
      have := hS P hP; simp only [InStrip] at this
      simp only [coe_Ioc, Set.mem_Ioc]; omega]
    refine sum_congr rfl fun x _ => ?_
    unfold colc
    refine card_nbij' (fun P => P.2) (fun y => (x, y)) (fun P hP => ?_) (fun y hy => ?_) (fun P hP => ?_) fun y _ => rfl
    · simp only [coe_filter, Set.mem_ofPred_eq] at hP ⊢
      have := hS P hP.1; simp only [InStrip] at this
      refine ⟨mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      rw [← hP.2]; exact hP.1
    · simp only [coe_filter, Set.mem_ofPred_eq] at hy ⊢
      exact ⟨hy.2, trivial⟩
    · simp only [coe_filter, Set.mem_ofPred_eq] at hP
      exact Prod.ext hP.2.symm rfl
  rw [sum_sub_distrib, h1]
  simp

lemma colc_single {n k : ℕ} {S : Finset Pt} (hS : ∀ P ∈ S, InStrip n k P) {x : ℤ} (h : Single (S : Set Pt) x) : colc k S x = 1 := by
  obtain ⟨y, h1, h2⟩ := h
  refine card_eq_one.2 ⟨y, ?_⟩
  ext z
  rw [mem_filter, mem_singleton, mem_Ico]
  refine ⟨fun hz => h2 z (mem_coe.2 hz.2), ?_⟩
  rintro rfl
  have := hS _ (mem_coe.1 h1); simp only [InStrip] at this
  exact ⟨by omega, mem_coe.1 h1⟩

/-! ### The transfer -/

theorem transfer {k n n' B p : ℕ} {F : (Fin s → Pt) → Prop} (hA : 1 ≤ q.1) (hC : 1 ≤ q.2.1) (hM : 1 ≤ q.2.2) (hp : p ∣ q.2.2)
    (hF : Stable q k F) {S : Finset Pt} (hSin : ∀ P ∈ S, InStrip n k P) (hS : Free F (S : Set Pt)) {t : ℕ → ℤ}
    (ht : Div (S : Set Pt) B p n t)
    (hn : E (up^[B + 1] (up^[s + 1] q)) (fun _ : Fin 1 => (n : ℤ)) (fun _ : Fin 1 => (n' : ℤ))) :
    ∃ S' : Finset Pt, (∀ P ∈ S', InStrip n' k P) ∧ Free F (S' : Set Pt) ∧ (#S' : ℤ) - n' = #S - n := by
  classical
  have hq : 1 ≤ q.1 ∧ 1 ≤ q.2.2 := ⟨hA, hM⟩
  obtain ⟨y, hy⟩ := back_iter (up_iter_pos hq (s + 1)) (B + 1) hn fun i => t i
  obtain ⟨V, hV⟩ : ∃ V, Fin.append (fun _ : Fin 1 => (n : ℤ)) (fun i : Fin (B + 1) => t i) = V := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', Fin.append (fun _ : Fin 1 => (n' : ℤ)) y = V' := ⟨_, rfl⟩
  rw [hV, hV'] at hy
  have h0 : E q V V' := E_mono hy (le_up_iter _)
  have hs : E (up^[s] q) V V' := E_mono hy (by rw [Function.iterate_succ_apply']; exact le_up)
  have h1 : E (up^[1] q) V V' := E_mono hy (by rw [Function.iterate_succ_apply]; exact le_up_iter _)
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℤ, ∀ i : Fin (B + 1), t' i = y i :=
    ⟨fun i => if h : i < B + 1 then y ⟨i, h⟩ else 0, fun i => by simp [i.2]⟩
  -- the coordinates of `V` and `V'`
  let J : ℕ → Fin (1 + (B + 1)) := fun i => if h : i < B + 1 then Fin.natAdd 1 ⟨i, h⟩ else Fin.castAdd (B + 1) 0
  have JV : ∀ i ≤ B, V (J i) = t i := fun i hi => by
    have : i < B + 1 := by omega
    simp only [J, this, dite_true, ← hV, Fin.append_right]
  have JV' : ∀ i ≤ B, V' (J i) = t' i := fun i hi => by
    have h : i < B + 1 := by omega
    simp only [J, h, dite_true, ← hV', Fin.append_right]
    exact (ht' ⟨i, h⟩).symm
  have NV : V (Fin.castAdd (B + 1) 0) = n := by rw [← hV, Fin.append_left]
  have NV' : V' (Fin.castAdd (B + 1) 0) = n' := by rw [← hV', Fin.append_left]
  have c0 : |(0 : ℤ)| ≤ q.2.1 := by simp
  have c1 : |(1 : ℤ)| ≤ q.2.1 := by rw [abs_one]; exact_mod_cast hC
  have cm : |(-1 : ℤ)| ≤ q.2.1 := by rw [abs_neg]; exact c1
  have t0 : t' 0 = 0 := by
    have a1 := E_pos h0 hA (J 0) c0
    have a2 := E_neg h0 hA (J 0) c0
    rw [JV 0 (by omega), JV' 0 (by omega), ht.zero] at a1 a2
    omega
  have tB : t' B = n' := by
    have a1 := E_sub h0 hA (J B) (Fin.castAdd (B + 1) 0) c0
    have a2 := E_sub h0 hA (Fin.castAdd (B + 1) 0) (J B) c0
    rw [JV B le_rfl, JV' B le_rfl, NV, NV', ht.last] at a1 a2
    omega
  have tm : ∀ i < B, t' i ≤ t' (i + 1) := fun i hi => by
    have a1 := E_sub h0 hA (J i) (J (i + 1)) c0
    rw [JV i hi.le, JV' i hi.le, JV (i + 1) hi, JV' (i + 1) hi] at a1
    have := ht.mono i
    omega
  have t1 : ∀ i < B, t (i + 1) = t i + 1 → t' (i + 1) = t' i + 1 := fun i hi h => by
    have a1 := E_sub h0 hA (J (i + 1)) (J i) cm
    have a2 := E_sub h0 hA (J i) (J (i + 1)) c1
    rw [JV i hi.le, JV' i hi.le, JV (i + 1) hi, JV' (i + 1) hi] at a1 a2
    have b1 := E_sub h0 hA (J (i + 1)) (J i) c0
    rw [JV i hi.le, JV' i hi.le, JV (i + 1) hi, JV' (i + 1) hi] at b1
    omega
  have mono' : ∀ j ≤ B, ∀ i ≤ j, t' i ≤ t' j := by
    intro j
    induction j with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
    | succ j ih =>
      intro hj i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact le_rfl
      · exact (ih (by omega) i (by omega)).trans (tm j (by omega))
  -- partners of tuples of columns
  have partner : ∀ m, E (up^[m] q) V V' → ∀ (x' : Fin m → ℤ) (i : Fin m → ℕ), (∀ j, i j < B ∧ t' (i j) < x' j ∧ x' j ≤ t' (i j + 1)) →
      ∃ x : Fin m → ℤ, E q x x' ∧ ∀ j, t (i j) < x j ∧ x j ≤ t (i j + 1) ∧ (p : ℤ) ∣ x j - x' j := by
    intro m hm x' i hi
    obtain ⟨x, hx⟩ := back_iter hq m hm.symm x'
    have hx := Eqv.symm hx
    refine ⟨x, E_right hx, fun j => ?_⟩
    obtain ⟨i1, i2, i3⟩ := hi j
    have a1 := E_sub hx hA (Fin.natAdd _ j) (Fin.castAdd m (J (i j))) c0
    have a2 := E_sub hx hA (Fin.castAdd m (J (i j + 1))) (Fin.natAdd _ j) c1
    simp only [Fin.append_left, Fin.append_right] at a1 a2
    rw [JV _ i1.le, JV' _ i1.le] at a1
    rw [JV (i j + 1) i1, JV' (i j + 1) i1] at a2
    have a3 := (E_right hx).mod j
    exact ⟨by omega, by omega, (Int.natCast_dvd_natCast.2 hp).trans a3⟩
  let M : ℤ → ℤ → Prop := fun x' z => ∃ i < B, t' i < x' ∧ x' ≤ t' (i + 1) ∧ ∃ x, t i < x ∧ x ≤ t (i + 1) ∧ (p : ℤ) ∣ x - x' ∧ (x, z) ∈ S
  have hM' : ∀ i < B, ∀ x' x z, t' i < x' → x' ≤ t' (i + 1) → t i < x → x ≤ t (i + 1) → (p : ℤ) ∣ x - x' → (M x' z ↔ (x, z) ∈ S) := by
    intro i hi x' x z a1 a2 b1 b2 hx
    refine ⟨?_, fun h => ⟨i, hi, a1, a2, x, b1, b2, hx, h⟩⟩
    rintro ⟨j, hj, a1', a2', u, u1, u2, hu, h⟩
    obtain rfl : j = i := by
      rcases Nat.lt_trichotomy j i with h | h | h
      · have := mono' i hi.le (j + 1) h; omega
      · exact h
      · have := mono' j hj.le (i + 1) h; omega
    refine mem_coe.1 (ht.peri j hj u x z u1 u2 b1 b2 ?_ (mem_coe.2 h))
    have := dvd_sub hu hx
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨S', hS'⟩ : ∃ S', ((Ioc 0 (n' : ℤ)) ×ˢ (Ico 0 (k : ℤ))).filter (fun P => M P.1 P.2) = S' := ⟨_, rfl⟩
  have mS' : ∀ x' z : ℤ, 0 < x' → x' ≤ n' → ((x', z) ∈ S' ↔ M x' z) := by
    intro x' z a1 a2
    rw [← hS', mem_filter, mem_product, mem_Ioc, mem_Ico]
    refine ⟨fun h => h.2, fun h => ⟨⟨⟨a1, a2⟩, ?_⟩, h⟩⟩
    obtain ⟨_, _, _, _, x, _, _, _, hx⟩ := h
    have := hSin _ hx; simp only [InStrip] at this; exact this.2.2
  have inS' : ∀ P ∈ S', InStrip n' k P := by
    intro P hP
    rw [← hS', mem_filter, mem_product, mem_Ioc, mem_Ico] at hP
    simp only [InStrip]; omega
  refine ⟨S', inS', fun P hP hFP => ?_, ?_⟩
  · -- members of `F` are pulled back
    have hP' : ∀ j, M (P j).1 (P j).2 := fun j => by
      have := inS' _ (mem_coe.1 (hP j)); simp only [InStrip] at this
      exact (mS' _ _ (by omega) (by omega)).1 (mem_coe.1 (hP j))
    choose i i1 i2 i3 x0 x1 x2 x3 x4 using hP'
    obtain ⟨x, hx, hx'⟩ := partner s hs (fun j => (P j).1) i fun j => ⟨i1 j, i2 j, i3 j⟩
    have hxS : ∀ j, (x j, (P j).2) ∈ S := fun j =>
      (hM' (i j) (i1 j) _ _ _ (i2 j) (i3 j) (hx' j).1 (hx' j).2.1 (hx' j).2.2).1 ⟨i j, i1 j, i2 j, i3 j, x0 j, x1 j, x2 j, x3 j, x4 j⟩
    refine hS (fun j => (x j, (P j).2)) (fun j => mem_coe.2 (hxS j)) ?_
    refine hF (fun j => (P j).2) (fun j => ?_) (fun j => (P j).1) x (fun j => ?_) (fun j => ?_) hx.symm hFP
    · have := inS' _ (mem_coe.1 (hP j)); simp only [InStrip] at this; exact this.2.2
    · have := inS' _ (mem_coe.1 (hP j)); simp only [InStrip] at this; exact this.1
    · have := hSin _ (hxS j); simp only [InStrip] at this; exact this.1
  · have e1 := (sum_blocks (fun x => (colc k S' x : ℤ) - 1) t' B tm).2
    have e2 := (sum_blocks (fun x => (colc k S x : ℤ) - 1) t B fun i _ => ht.mono i).2
    rw [t0, tB] at e1
    rw [ht.zero, ht.last] at e2
    rw [card_eq_sum inS', card_eq_sum hSin, e1, e2]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have r1 : 0 ≤ t' i := by rw [← t0]; exact mono' i hi.le 0 (Nat.zero_le _)
    have r2 : t' (i + 1) ≤ n' := by rw [← tB]; exact mono' B le_rfl _ hi
    have part : ∀ x', t' i < x' → x' ≤ t' (i + 1) → ∃ x, t i < x ∧ x ≤ t (i + 1) ∧ ∀ z, (x', z) ∈ S' ↔ (x, z) ∈ S := by
      intro x' a1 a2
      obtain ⟨x, -, hx⟩ := partner 1 h1 (fun _ => x') (fun _ => i) fun _ => ⟨hi, a1, a2⟩
      obtain ⟨b1, b2, b3⟩ := hx 0
      exact ⟨x 0, b1, b2, fun z => (mS' x' z (by omega) (by omega)).trans (hM' i hi _ _ _ a1 a2 b1 b2 b3)⟩
    rcases ht.kind i hi with h | h
    · have h' := t1 i hi h
      have e : ∀ a : ℤ, Ioc a (a + 1) = {a + 1} := fun a => by ext z; rw [mem_Ioc, mem_singleton]; omega
      rw [h, h', e, e, sum_singleton, sum_singleton]
      obtain ⟨x, b1, b2, b3⟩ := part (t' i + 1) (by omega) (by omega)
      obtain rfl : x = t i + 1 := by omega
      unfold colc; simp only [b3]
    · rw [sum_eq_zero, sum_eq_zero]
      · intro x hx
        rw [mem_Ioc] at hx
        rw [colc_single hSin (h x hx.1 hx.2)]; simp
      · intro x' hx'
        rw [mem_Ioc] at hx'
        obtain ⟨x, b1, b2, b3⟩ := part x' hx'.1 hx'.2
        obtain ⟨z, z1, z2⟩ := h x b1 b2
        rw [colc_single inS' ⟨z, mem_coe.2 ((b3 z).2 (mem_coe.1 z1)), fun z' hz' => z2 z' (mem_coe.2 ((b3 z').1 (mem_coe.1 hz')))⟩]
        simp

/-! ### The maximum -/

open Classical in
/-- The largest size of an `F`-free subset of the strip `[1,n] × [0,k)`. -/
noncomputable def T (F : (Fin s → Pt) → Prop) (n k : ℕ) : ℕ :=
  (((Icc 1 (n : ℤ)) ×ˢ (Ico 0 (k : ℤ))).powerset.filter fun S : Finset Pt => Free F (S : Set Pt)).sup card

/-- Some row contains no member of `F`. -/
def FreeRow (k : ℕ) (F : (Fin s → Pt) → Prop) : Prop :=
  ∃ y : ℤ, 0 ≤ y ∧ y < k ∧ ∀ P : Fin s → Pt, (∀ i, (P i).2 = y) → ¬ F P

variable {F : (Fin s → Pt) → Prop} {k : ℕ}

lemma mem_strip {n k : ℕ} {S : Finset Pt} : S ⊆ (Icc 1 (n : ℤ)) ×ˢ (Ico 0 (k : ℤ)) ↔ ∀ P ∈ S, InStrip n k P := by
  refine forall₂_congr fun P _ => ?_
  rw [mem_product, mem_Icc, mem_Ico, InStrip, and_assoc]

lemma le_T {n : ℕ} {S : Finset Pt} (h1 : ∀ P ∈ S, InStrip n k P) (h2 : Free F (S : Set Pt)) : #S ≤ T F n k := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 (mem_strip.2 h1), h2⟩)

lemma le_T_row (hr : FreeRow k F) (n : ℕ) : n ≤ T F n k := by
  classical
  obtain ⟨y, y0, y1, hy⟩ := hr
  have : #((Icc 1 (n : ℤ)).image fun x => (x, y)) = n := by
    rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]; simp
  refine this.symm.le.trans (le_T (fun P hP => ?_) fun P hP => hy P fun i => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
    rw [mem_Icc] at hx; exact ⟨hx.1, hx.2, y0, y1⟩
  · obtain ⟨x, _, hx⟩ := mem_image.1 (mem_coe.1 (hP i))
    rw [← hx]

lemma exists_T (hr : FreeRow k F) (n : ℕ) : ∃ S : Finset Pt, (∀ P ∈ S, InStrip n k P) ∧ Free F (S : Set Pt) ∧ #S = T F n k := by
  classical
  obtain ⟨y, y0, y1, hy⟩ := hr
  obtain ⟨S, h1, h2⟩ := exists_mem_eq_sup
    (((Icc 1 (n : ℤ)) ×ˢ (Ico 0 (k : ℤ))).powerset.filter fun S : Finset Pt => Free F (S : Set Pt))
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun P hP => hy P fun i => absurd (hP i) (by simp)⟩⟩ card
  rw [mem_filter, mem_powerset, mem_strip] at h1
  exact ⟨S, h1.1, h1.2, h2.symm⟩

/-- The parameters: threshold `(par k C0 s q).2.1` and period `(par k C0 s q).2.2`. -/
def par (k C0 s : ℕ) (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  up^[num k C0 + 1] (up^[s + 1] (q.1 + 1, q.2.1 + 1, per k * q.2.2))

theorem T_le {C0 : ℕ} (hC0 : Doubling (2 * (k * k) + 1) C0) (hα : HasAlpha k F) (hr : FreeRow k F) (n : ℕ) :
    n ≤ T F n k ∧ T F n k ≤ n + 2 * (k * k) * C0 := by
  obtain ⟨S, h1, h2, h3⟩ := exists_T hr n
  exact ⟨le_T_row hr n, h3 ▸ (alpha_bound hC0 n S h1 (alphaFree_of_free hα h1 h2)).1⟩

lemma par_pos {C0 : ℕ} (hM : 1 ≤ q.2.2) : 1 ≤ (par k C0 s q).2.2 :=
  (up_iter_pos (up_iter_pos (q := (q.1 + 1, q.2.1 + 1, per k * q.2.2)) ⟨Nat.succ_pos _, Nat.mul_pos (per_pos k) hM⟩ _) _).2

lemma T_mono_excess {C0 : ℕ} (hC0 : Doubling (2 * (k * k) + 1) C0) (hM : 1 ≤ q.2.2) (hα : HasAlpha k F) (hr : FreeRow k F)
    (hF : Stable q k F) {n n' : ℕ} (hn : (par k C0 s q).2.1 < n) (hn' : (par k C0 s q).2.1 < n')
    (hmod : ((par k C0 s q).2.2 : ℤ) ∣ (n : ℤ) - n') : (T F n k : ℤ) - n ≤ T F n' k - n' := by
  obtain ⟨S, h1, h2, h3⟩ := exists_T hr n
  obtain ⟨t, ht⟩ := structure_thm hC0 n S h1 (alphaFree_of_free hα h1 h2) (h3 ▸ le_T_row hr n)
  have hE : E (par k C0 s q) (fun _ : Fin 1 => (n : ℤ)) (fun _ : Fin 1 => (n' : ℤ)) := by
    refine ⟨fun a c _ hc => ?_, fun _ => hmod⟩
    have e : ∀ z : ℤ, lin a c (fun _ => z) = a 0 * z + c := fun z => by simp [lin]
    rw [e, e]
    have b1 : |c| < n := hc.trans_lt (by exact_mod_cast hn)
    have b2 : |c| < n' := hc.trans_lt (by exact_mod_cast hn')
    rw [abs_lt] at b1 b2
    rcases lt_trichotomy (a 0) 0 with h | h | h
    · constructor <;> intro hh <;> nlinarith
    · rw [h]; simp
    · constructor <;> intro _ <;> nlinarith
  obtain ⟨S', h1', h2', h3'⟩ := transfer (q := (q.1 + 1, q.2.1 + 1, per k * q.2.2)) (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.mul_pos (per_pos k) hM) (Dvd.intro _ rfl)
    (fun r hr v w hv hw h => hF r hr v w hv hw (E_mono h ⟨Nat.le_succ _, Nat.le_succ _, Dvd.intro_left _ rfl⟩)) h1 h2 ht hE
  have := le_T h1' h2'
  rw [h3] at h3'
  omega

/-- **Eventual periodicity**, with explicit threshold and period. -/
theorem periodic {C0 : ℕ} (hC0 : Doubling (2 * (k * k) + 1) C0) (hM : 1 ≤ q.2.2) (hα : HasAlpha k F) (hr : FreeRow k F)
    (hF : Stable q k F) {n : ℕ} (hn : (par k C0 s q).2.1 < n) :
    T F (n + (par k C0 s q).2.2) k = T F n k + (par k C0 s q).2.2 := by
  have a1 := T_mono_excess hC0 hM hα hr hF hn (n' := n + (par k C0 s q).2.2) (by omega) ⟨-1, by push_cast; ring⟩
  have a2 := T_mono_excess hC0 hM hα hr hF (n := n + (par k C0 s q).2.2) (by omega) hn ⟨1, by push_cast; ring⟩
  push_cast at a1 a2
  omega

end Periodic
end IsoStrip
