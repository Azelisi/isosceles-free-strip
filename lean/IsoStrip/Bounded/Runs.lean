import IsoStrip.Bounded.Blocks

/-!
# Long blocks lie in one row (Paper B, Proposition 22): the search and its soundness

`go` searches for words with one point per column and neighbouring columns in different rows.
Every pair of points closes the later cells that complete an isosceles triangle.
-/

open Finset

namespace IsoStrip
namespace Runs

/-- Evaluates `n` before the continuation is entered. -/
def fc (n : ℕ) (g : ℕ → Bool) : Bool := match n with
  | 0 => g 0
  | m + 1 => g (m + 1)

lemma fc_eq (n : ℕ) (g : ℕ → Bool) : fc n g = g n := by cases n <;> rfl

def sq (a b : ℕ) : ℕ := (a - b) * (a - b) + (b - a) * (b - a)

/-- The points `(0,z)`, `(u,y)`, `(u+c,e)` form an isosceles triangle. -/
def isoB (k u z y c e : ℕ) : Bool :=
  Nat.blt e k && !(Nat.beq (u * e + c * z) ((u + c) * y)) &&
    (Nat.beq (u * u + sq z y) (c * c + sq y e) || Nat.beq (u * u + sq z y) ((u + c) * (u + c) + sq z e) ||
      Nat.beq (c * c + sq y e) ((u + c) * (u + c) + sq z e))

def rt (X : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | f + 1, c => cond (Nat.ble (c * c) X) c (rt X f (c - 1))

def put (k u z y m c e : ℕ) : ℕ := cond (isoB k u z y c e) (Nat.lor m (Nat.shiftLeft 1 (c * k + e))) m

/-- The cells closed by `(0,z)` and `(u,y)`, relative to column `u`. -/
def mask (k u z y : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | e + 1, m => mask k u z y e
      (put k u z y (put k u z y (put k u z y m (rt (u * u + sq z y - sq y e) (2 * k) (u + k)) e)
        (rt (u * u + sq z y - sq z e) (2 * k) (u + k) - u) e) ((sq y e - sq z e - u * u) / (2 * u)) e)

def forceList (k u y : ℕ) : ℕ → List ℕ → (List ℕ → Bool) → Bool
  | 0, acc, g => g acc
  | z + 1, acc, g => fc (mask k u z y k 0) fun m => forceList k u y z (m :: acc) g

def forceRow (k y : ℕ) : ℕ → List (List ℕ) → (List (List ℕ) → Bool) → Bool
  | 0, acc, g => g acc
  | u + 1, acc, g => forceList k (u + 1) y k [] fun l => forceRow k y u (l :: acc) g

def forceTab (k N : ℕ) : ℕ → List (List (List ℕ)) → (List (List (List ℕ)) → Bool) → Bool
  | 0, acc, g => g acc
  | y + 1, acc, g => forceRow k y N [] fun l => forceTab k N y (l :: acc) g

def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth l n

def ors : List ℕ → List (List ℕ) → ℕ → ℕ
  | z :: ps, R :: Rs, acc => ors ps Rs (Nat.lor acc (nth R z))
  | _, _, acc => acc

def hd : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: _, v => Nat.beq a v

def loop (g : List ℕ → ℕ → Bool) (k : ℕ) (ps : List ℕ) (cl : ℕ) : List (List (List ℕ)) → ℕ → Bool
  | [], _ => true
  | R :: Rs, v => cond (hd ps v || Nat.beq (Nat.land (Nat.shiftRight cl v) 1) 1) (loop g k ps cl Rs (v + 1))
      (cond (fc (Nat.shiftRight (ors ps R cl) k) fun c => g (v :: ps) c) (loop g k ps cl Rs (v + 1)) false)

def go (k : ℕ) (T : List (List (List ℕ))) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, ps, cl => loop (go k T f) k ps cl T 0

def search (k L : ℕ) : Bool := forceTab k L k [] fun T => go k T (L + 1) [] 0

/-! ### Soundness -/

lemma sq_cast (a b : ℕ) : ((sq a b : ℕ) : ℤ) = ((a : ℤ) - b) ^ 2 := by
  unfold sq
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h]; push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h]; push_cast [Nat.cast_sub h]; ring

lemma isoB_sound {k u z y c e : ℕ} (h : isoB k u z y c e = true) :
    e < k ∧ IsIso ((0 : ℤ), (z : ℤ)) ((u : ℤ), (y : ℤ)) ((u : ℤ) + c, (e : ℤ)) := by
  simp only [isoB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2' : u * e + c * z ≠ (u + c) * y := Nat.ne_of_beq_eq_false h2
  refine ⟨h1, fun hc => h2' ?_, ?_⟩
  · simp only [cross] at hc
    zify; linarith
  · simp only [d2]
    rcases h3 with (h3 | h3) | h3 <;> (zify at h3; rw [sq_cast, sq_cast] at h3)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))

/-- Every cell of the set `m` completes a triangle. -/
def Bits (k u z y m : ℕ) : Prop := ∀ i, m.testBit i = true → IsIso ((0 : ℤ), (z : ℤ)) ((u : ℤ), (y : ℤ)) ((u : ℤ) + (i / k : ℕ), ((i % k : ℕ) : ℤ))

lemma put_bits {k u z y m : ℕ} (h : Bits k u z y m) (c e : ℕ) : Bits k u z y (put k u z y m c e) := by
  unfold put
  cases hi : isoB k u z y c e
  · exact h
  · obtain ⟨he, hiso⟩ := isoB_sound hi
    intro i hb
    change (m ||| 1 <<< (c * k + e)).testBit i = true at hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact h i hb
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      subst hb
      rw [show (c * k + e) / k = c by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he, add_zero],
        show (c * k + e) % k = e by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]]
      exact hiso

lemma mask_bits {k u z y : ℕ} : ∀ e m, Bits k u z y m → Bits k u z y (mask k u z y e m)
  | 0, _, h => h
  | e + 1, _, h => mask_bits e _ (put_bits (put_bits (put_bits h _ _) _ _) _ _)

lemma zero_bits {k u z y : ℕ} : Bits k u z y 0 := fun i h => by simp at h

lemma forceList_ok {k u y : ℕ} {g : List ℕ → Bool} : ∀ z acc, (∀ j, Bits k u (z + j) y (nth acc j)) → forceList k u y z acc g = true →
    ∃ l, (∀ j, Bits k u j y (nth l j)) ∧ g l = true
  | 0, acc, h, hg => ⟨acc, fun j => by simpa using h j, hg⟩
  | z + 1, acc, h, hg => by
    rw [forceList, fc_eq] at hg
    refine forceList_ok z _ (fun j => ?_) hg
    cases j with
    | zero => exact mask_bits k 0 zero_bits
    | succ j => rw [show z + (j + 1) = z + 1 + j by omega]; exact h j

/-- The lists for the row `y` of the new point; entry `i` belongs to the distance `s + i + 1`. -/
def RowOk (k y s : ℕ) (R : List (List ℕ)) : Prop := ∀ (i : ℕ) l, R[i]? = some l → ∀ z, Bits k (s + i + 1) z y (nth l z)

lemma RowOk.cons {k y s : ℕ} {l : List ℕ} {R : List (List ℕ)} (h1 : ∀ z, Bits k (s + 1) z y (nth l z)) (h2 : RowOk k y (s + 1) R) :
    RowOk k y s (l :: R) := by
  intro i l' hl z
  cases i with
  | zero => obtain rfl : l = l' := by simpa using hl
            exact h1 z
  | succ i => rw [show s + (i + 1) + 1 = s + 1 + i + 1 by omega]; exact h2 i l' (by simpa using hl) z

lemma forceRow_ok {k y : ℕ} {g : List (List ℕ) → Bool} : ∀ u acc, RowOk k y u acc → forceRow k y u acc g = true → ∃ R, RowOk k y 0 R ∧ g R = true
  | 0, acc, h, hg => ⟨acc, h, hg⟩
  | u + 1, acc, h, hg => by
    rw [forceRow] at hg
    obtain ⟨l, h1, h2⟩ := forceList_ok k [] (fun j => by simpa [nth] using zero_bits) hg
    exact forceRow_ok u _ (RowOk.cons h1 h) h2

/-- The complete table. -/
def TabOk (k : ℕ) (T : List (List (List ℕ))) : Prop := ∀ v < k, ∃ R, T[v]? = some R ∧ RowOk k v 0 R

lemma forceTab_ok {k N : ℕ} {g : List (List (List ℕ)) → Bool} : ∀ y acc, (∀ v, y ≤ v → v < k → ∃ R, acc[v - y]? = some R ∧ RowOk k v 0 R) →
    forceTab k N y acc g = true → ∃ T, TabOk k T ∧ g T = true
  | 0, acc, h, hg => ⟨acc, fun v hv => by simpa using h v (Nat.zero_le _) hv, hg⟩
  | y + 1, acc, h, hg => by
    rw [forceTab] at hg
    obtain ⟨R, h1, h2⟩ := forceRow_ok N [] (fun i l hl => by simp at hl) hg
    refine forceTab_ok y _ (fun v v1 v2 => ?_) h2
    rcases Nat.eq_or_lt_of_le v1 with rfl | hlt
    · exact ⟨R, by simp, h1⟩
    · obtain ⟨R', r1, r2⟩ := h v hlt v2
      exact ⟨R', by rw [show v - y = v - (y + 1) + 1 by omega, List.getElem?_cons_succ]; exact r1, r2⟩

/-- The first `n` letters of a word, the last one first. -/
def pre (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => f n :: pre f n

lemma iso_shift {z u y w e : ℤ} (a : ℤ) (h : IsIso (0, z) (u, y) (w, e)) : IsIso (a, z) (a + u, y) (a + w, e) := by
  have := (isIso_translate (0, z) (u, y) (w, e) (a, 0)).2 h
  simpa [add_comm] using this

/-- The set `cl` of cells, relative to column `n`, is closed by the first `n` points. -/
def Closed (f : ℕ → ℕ) (k n cl : ℕ) : Prop := ∀ i, cl.testBit i = true →
  ∃ a b : ℕ, a < b ∧ b < n ∧ IsIso ((a : ℤ), (f a : ℤ)) ((b : ℤ), (f b : ℤ)) ((n : ℤ) + (i / k : ℕ), ((i % k : ℕ) : ℤ))

lemma ors_bits {f : ℕ → ℕ} {k v n : ℕ} : ∀ (m s : ℕ) (R : List (List ℕ)) (acc : ℕ), m + s = n → RowOk k v s R → ∀ i, (ors (pre f m) R acc).testBit i = true →
    acc.testBit i = true ∨ ∃ a < m, IsIso ((a : ℤ), (f a : ℤ)) ((n : ℤ), (v : ℤ)) ((n : ℤ) + (i / k : ℕ), ((i % k : ℕ) : ℤ))
  | 0, _, _, _, _, _, _, h => Or.inl (by simpa [pre, ors] using h)
  | m + 1, _, [], _, _, _, _, h => Or.inl (by simpa [pre, ors] using h)
  | m + 1, s, l :: R, acc, hn, hR, i, h => by
    rw [pre, ors] at h
    have hR' : RowOk k v (s + 1) R := fun i l' hl z => by
      have := hR (i + 1) l' (by simpa using hl) z
      rwa [show s + (i + 1) + 1 = s + 1 + i + 1 by omega] at this
    rcases ors_bits (n := n) m (s + 1) R _ (by omega) hR' i h with h | ⟨a, ha, h⟩
    · change (acc ||| nth l (f m)).testBit i = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      refine h.imp id fun h => ⟨m, by omega, ?_⟩
      have h5 := iso_shift (m : ℤ) (hR 0 l (by simp) (f m) i h)
      have e : (n : ℤ) = m + ((s + 0 + 1 : ℕ) : ℤ) := by rw [← hn]; push_cast; ring
      rw [← add_assoc, ← e] at h5; exact h5
    · exact Or.inr ⟨a, by omega, h⟩

lemma loop_ok {g : List ℕ → ℕ → Bool} {k : ℕ} {ps : List ℕ} {cl : ℕ} : ∀ (Rs : List (List (List ℕ))) (v : ℕ), loop g k ps cl Rs v = true →
    ∀ (i : ℕ) R, Rs[i]? = some R → hd ps (v + i) = true ∨ cl.testBit (v + i) = true ∨ g ((v + i) :: ps) (ors ps R cl >>> k) = true
  | [], _, _, i, R, h => by simp at h
  | R0 :: Rs, v, h, i, R, hR => by
    rw [loop] at h
    have rest : loop g k ps cl Rs (v + 1) = true := by
      cases h1 : (hd ps v || Nat.beq (Nat.land (Nat.shiftRight cl v) 1) 1)
      · rw [h1, Bool.cond_false] at h
        cases h2 : fc (Nat.shiftRight (ors ps R0 cl) k) fun c => g (v :: ps) c
        · rw [h2, Bool.cond_false] at h; exact absurd h (by decide)
        · rwa [h2, Bool.cond_true] at h
      · rwa [h1, Bool.cond_true] at h
    cases i with
    | succ i =>
      have := loop_ok Rs (v + 1) rest i R (by simpa using hR)
      rwa [show v + 1 + i = v + (i + 1) by omega] at this
    | zero =>
      obtain rfl : R0 = R := by simpa using hR
      rw [add_zero]
      cases h1 : (hd ps v || Nat.beq (Nat.land (Nat.shiftRight cl v) 1) 1)
      · rw [h1, Bool.cond_false] at h
        cases h2 : fc (Nat.shiftRight (ors ps R0 cl) k) fun c => g (v :: ps) c
        · rw [h2, Bool.cond_false] at h; exact absurd h (by decide)
        · rw [fc_eq] at h2; exact Or.inr (Or.inr h2)
      · rw [Bool.or_eq_true] at h1
        refine h1.imp id fun h1 => Or.inl ?_
        have h1 : (cl >>> v) &&& 1 = 1 := Nat.eq_of_beq_eq_true h1
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at h1
        rw [Nat.testBit_eq_decide_div_mod_eq, h1]; rfl

lemma go_ok {f : ℕ → ℕ} {k : ℕ} {T : List (List (List ℕ))} (hT : TabOk k T) : ∀ (r n cl : ℕ), Closed f k n cl → go k T r (pre f n) cl = true →
    (∀ j < n + r, f j < k) → (∀ j, j + 1 < n + r → f j ≠ f (j + 1)) →
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < n + r ∧ IsIso ((a : ℤ), (f a : ℤ)) ((b : ℤ), (f b : ℤ)) ((c : ℤ), (f c : ℤ))
  | 0, _, _, _, h, _, _ => by rw [go] at h; exact absurd h (by decide)
  | r + 1, n, cl, hc, h, hk, hd' => by
    have hv := hk n (by omega)
    obtain ⟨R, r1, r2⟩ := hT (f n) hv
    have h3 := loop_ok T 0 h (f n) R r1
    rw [zero_add] at h3
    rcases h3 with h3 | h3 | h3
    · cases n with
      | zero => exact absurd h3 (by simp [pre, hd])
      | succ n => exact absurd (Nat.eq_of_beq_eq_true h3) (hd' n (by omega))
    · obtain ⟨a, b, a1, a2, a3⟩ := hc _ h3
      rw [Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hv, Nat.cast_zero, add_zero] at a3
      exact ⟨a, b, n, a1, a2, by omega, a3⟩
    · have hc' : Closed f k (n + 1) (ors (pre f n) R cl >>> k) := by
        intro i hi
        rw [Nat.testBit_shiftRight] at hi
        have e : ((n : ℤ) + ((k + i) / k : ℕ), (((k + i) % k : ℕ) : ℤ)) = (((n + 1 : ℕ) : ℤ) + (i / k : ℕ), ((i % k : ℕ) : ℤ)) := by
          rw [Nat.add_div_left _ (by omega), Nat.add_mod_left]
          congr 1
          push_cast; ring
        rcases ors_bits (n := n) n 0 R cl (by omega) r2 _ hi with h4 | ⟨a, a1, a2⟩
        · obtain ⟨a, b, a1, a2, a3⟩ := hc _ h4
          rw [e] at a3
          exact ⟨a, b, a1, by omega, a3⟩
        · rw [e] at a2
          exact ⟨a, n, a1, by omega, a2⟩
      obtain ⟨a, b, c, a1, a2, a3, a4⟩ := go_ok hT r (n + 1) _ hc' h3 (fun j hj => hk j (by omega)) fun j hj => hd' j (by omega)
      exact ⟨a, b, c, a1, a2, by omega, a4⟩

/-- Words with one point per column and neighbouring columns in different rows have length at most `L`. -/
def Short (k L : ℕ) : Prop := ∀ f : ℕ → ℕ, (∀ j ≤ L, f j < k) → (∀ j < L, f j ≠ f (j + 1)) →
  ∃ a b c : ℕ, a < b ∧ b < c ∧ c ≤ L ∧ IsIso ((a : ℤ), (f a : ℤ)) ((b : ℤ), (f b : ℤ)) ((c : ℤ), (f c : ℤ))

theorem short_of_search {k L : ℕ} (h : search k L = true) : Short k L := by
  intro f h1 h2
  obtain ⟨T, hT, h3⟩ := forceTab_ok k [] (fun v v1 v2 => absurd v1 (by omega)) h
  obtain ⟨a, b, c, a1, a2, a3, a4⟩ := go_ok (f := f) hT (L + 1) 0 0 (fun i hi => by simp at hi) h3 (fun j hj => h1 j (by omega)) fun j hj => h2 j (by omega)
  exact ⟨a, b, c, a1, a2, by omega, a4⟩

/-- The blocks of the structure theorem with more than `L` columns lie in one row. -/
theorem runs_of_short {k L C0 : ℕ} (hL : 1 ≤ L) (hb : Short k L) (hC0 : Doubling (2 * (k * k) + 1) C0) (n : ℕ) (S : Finset Pt)
    (hSin : ∀ P ∈ S, InStrip n k P) (hS : IsoFree (S : Set Pt)) (hn : n ≤ #S) :
    ∃ t, Blocks.Div (S : Set Pt) (Blocks.num k C0) (Blocks.per k) n t ∧
      ∀ i < Blocks.num k C0, (L : ℤ) < t (i + 1) - t i → ∃ y, ∀ x, t i < x → x ≤ t (i + 1) → (x, y) ∈ S := by
  obtain ⟨t, h1, h2⟩ := Blocks.structure_prog hC0 n S hSin hS.alphaFree hn
  refine ⟨t, h1, fun i hi hlen => ?_⟩
  have hs := (h1.kind i hi).resolve_left (by omega)
  have hp := (h2 i hi).resolve_left (by omega)
  by_contra hno
  push Not at hno
  have ex : ∀ j : ℕ, ∃ v : ℕ, j ≤ L → v < k ∧ (t i + 1 + j, (v : ℤ)) ∈ S := fun j => by
    by_cases hj : j ≤ L
    · obtain ⟨y, hy, -⟩ := hs (t i + 1 + j) (by omega) (by omega)
      have := hSin _ (mem_coe.1 hy)
      simp only [InStrip] at this
      exact ⟨y.toNat, fun _ => ⟨by omega, by rw [Int.toNat_of_nonneg this.2.2.1]; exact mem_coe.1 hy⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose f hf using ex
  obtain ⟨a, b, c, a1, a2, a3, a4⟩ := hb f (fun j hj => (hf j hj).1) fun j hj he => by
    have p1 := (hf j (by omega)).2
    have p2 := (hf (j + 1) (by omega)).2
    rw [← he] at p2
    obtain ⟨d, d1, r, hd⟩ := hp (f j) ⟨_, by omega, by omega, mem_coe.2 p1⟩
    have q1 := (hd _ (by omega) (by omega)).1 (mem_coe.2 p1)
    have q2 := (hd _ (by push_cast; omega) (by push_cast; omega)).1 (mem_coe.2 p2)
    have q3 : (d : ℤ) ∣ 1 := by
      have := dvd_sub q2 q1
      rwa [show t i + 1 + ((j + 1 : ℕ) : ℤ) - r - (t i + 1 + (j : ℤ) - r) = 1 by push_cast; ring] at this
    obtain ⟨x, x1, x2, x3⟩ := hno (f j)
    exact x3 (mem_coe.1 ((hd x (by omega) x2).2 ((q3.trans (one_dvd _)))))
  have shift := (isIso_translate ((a : ℤ), (f a : ℤ)) ((b : ℤ), (f b : ℤ)) ((c : ℤ), (f c : ℤ)) (t i + 1, 0)).2 a4
  simp only [Prod.mk_add_mk, add_zero] at shift
  refine hS _ ?_ _ ?_ _ ?_ shift
  · rw [add_comm (a : ℤ)]; exact mem_coe.2 (hf a (by omega)).2
  · rw [add_comm (b : ℤ)]; exact mem_coe.2 (hf b (by omega)).2
  · rw [add_comm (c : ℤ)]; exact mem_coe.2 (hf c (by omega)).2

end Runs
end IsoStrip
