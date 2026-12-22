import IsoStrip.Five.BaseSound
import IsoStrip.Five.FarDefs

/-! # Five rows: `T(n,5) ≤ n + 2` for `n ≥ 52`, given the bounds for smaller `n` -/

namespace IsoStrip
namespace Five

lemma anyL_eq {α : Type} (l : List α) (p : α → Bool) : anyL l p = true ↔ ∃ a ∈ l, p a = true := by
  induction l with
  | nil => simp [anyL]
  | cons a l ih =>
    have : anyL (a :: l) p = cond (p a) true (anyL l p) := rfl
    rw [this]; cases h : p a <;> simp [h, ih]

lemma beq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

lemma ble_true {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

lemma cond_true_iff {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by cases a <;> simp

lemma hasB_bit {W a : ℕ} (h : hasB W a = true) : W.testBit a = true := by
  have h : bitv W a = 1 := beq_true.1 h
  refine bitv_ne ?_
  rw [h]; rfl

lemma Good.bit_lt {f : ℕ → ℕ} {n x y : ℕ} (hf : Good f n) (h : (f x).testBit y = true) : y < 5 := lt5 (hf.lt x) h

/-- Type (α) for columns. -/
lemma Good.alpha {f : ℕ → ℕ} {n p q z y y' : ℕ} (hf : Good f n) (h1 : 1 ≤ p) (h2 : p < q) (h3 : q ≤ n) (hz : p + q = 2 * z)
    (hp : (f p).testBit y = true) (hq : (f q).testBit y = true) (hy : (f z).testBit y' = true) (hne : y' ≠ y) : False :=
  hf.free p q z y y y' h1 (by omega) (by omega) h3 (by omega) (by omega) (hf.bit_lt hp) (hf.bit_lt hp) (hf.bit_lt hy)
    hp hq hy (types_I (by omega) (by exact_mod_cast hz) (by exact_mod_cast hne))

/-- Type (β) for columns. -/
lemma Good.beta {f : ℕ → ℕ} {n x z b d : ℕ} (hf : Good f n) (h1 : 1 ≤ x) (h2 : x ≤ n) (h3 : 1 ≤ z) (h4 : z ≤ n) (hne : x ≠ z)
    (hd : 1 ≤ d) (hdb : d ≤ b) (hp : (f x).testBit (b - d) = true) (hq : (f x).testBit (b + d) = true)
    (hz : (f z).testBit b = true) : False := by
  refine hf.free x x z (b - d) (b + d) b h1 h2 h1 h2 h3 h4 (hf.bit_lt hp) (hf.bit_lt hq) (hf.bit_lt hz) hp hq hz ?_
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · simp only [cross]; push_cast [Nat.cast_sub hdb]
    have : ((d : ℤ) * 2) * ((z : ℤ) - x) ≠ 0 := mul_ne_zero (by omega) (by omega)
    intro h; apply this; linarith
  · simp only [IsoStrip.d2]; push_cast [Nat.cast_sub hdb]; ring

lemma cnt_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : cnt f a ≤ cnt f b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (Nat.le_add_right _ _)

lemma leaf0_iff {L c W : ℕ} (h : leaf0 L c W = true) : 22 ≤ L ∧ clean W = true ∧
    ((c = L + 1 ∧ pairK W L = true) ∨ (L = 22 ∧ c = 24 ∧ W ∈ heads)) := by
  unfold leaf0 at h
  rw [cond_true_iff, cond_true_iff, ble_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases hb : Nat.beq c (Nat.succ L)
  · rw [hb, cond_false, cond_true_iff, cond_true_iff, beq_true, beq_true, anyL_eq] at h3
    obtain ⟨a, b, w, hw, e⟩ := h3
    exact Or.inr ⟨a, b, by rw [beq_true.1 e]; exact hw⟩
  · rw [hb] at h3; exact Or.inl ⟨beq_true.1 hb, h3⟩

/-- The first four equal columns of one point. -/
lemma first_clean (hall : ∀ k < 32 ^ 18, ∃ lo hi, lo ≤ k ∧ k ≤ hi ∧ chunkF lo hi = true) {f : ℕ → ℕ} {N : ℕ}
    (hf : Good f N) (hz : Zone f N) (h30 : N ≤ 30) (hN : N = 30 ∨ (22 ≤ N ∧ ∃ r, Cl f N r)) :
    ∃ c W X U B, 22 ≤ c ∧ c ≤ N ∧ Geo f N 0 c W X U B ∧ leaf0 c (cnt f c) W = true := by
  obtain ⟨lo, hi, k1, k2, hch⟩ := hall (key f 18) (key_lt hf.lt 18)
  have := go_sound (a := 0) (s := 0) hf (PF lo hi) (fun _ F => F = 1) (cnt f) 0
    (fun L _ => by simp [cnt]) (fun L F _ hL hF => by
      have : far (L + 1) (cnt f L) (cnt f (L + 1)) F = F := far_ok (A := L + 1) hz (by omega) (by omega) rfl rfl
      have : (PF lo hi).prof (L + 1) (cnt f L) (cnt f (L + 1)) F = F := this
      rw [this, hF]; exact ⟨by norm_num, rfl⟩)
    30 0 _ 0 0 0 0 le_rfl (by omega) (geo_zero f N) rfl hch
  rcases this with ⟨L', W', X', U', B', -, q2, q3, q4⟩ | ⟨q0, L', F', W', X', U', B', q1, -, q3, -, q5⟩
  · rw [Nat.zero_add] at q2 q3
    have hl : leaf0 L' (cnt f L') W' = true := by
      have q4 : cond (out lo hi L' W') true (leaf0 L' (cnt f L') W') = true := q4
      have : out lo hi L' W' = false := out_false hf.lt k1 k2 q3
      rwa [this, cond_false] at q4
    exact ⟨L', W', X', U', B', (leaf0_iff hl).1, q2, q3, hl⟩
  · exfalso
    obtain ⟨h22, r, hr⟩ : 22 ≤ N ∧ ∃ r, Cl f N r := by
      rcases hN with h | h
      · omega
      · exact h
    have hLN : L' = N := by omega
    subst hLN
    rw [Nat.zero_add] at q3
    have h2 : cond (Nat.ble 22 L') (clean W') false = false := (q5 (by omega)).2
    rw [ble_true.2 h22, (clean_iff q3 (by omega)).2 ⟨r, hr⟩] at h2
    exact absurd h2 (by decide)

lemma geo_run {f : ℕ → ℕ} {N A r m X U B : ℕ} (hr : r < 32) (hmA : m ≤ A) (hrun : ∀ o < m, f (A - o) = r)
    (hX : ∀ o y, y < 5 → X.testBit (5 * o + y) = true → A + 1 + o ≤ N → (f (A + 1 + o)).testBit y = true → False)
    (hU : ∀ y, U.testBit y = true → ∃ x, 1 ≤ x ∧ x ≤ A ∧ (f x).testBit y = true)
    (hB : ∀ y, B.testBit y = true → ∀ x, A < x → x ≤ N → (f x).testBit y = true → False) {W : ℕ}
    (hW : W < 32 ^ m) (hd : ∀ o < m, W / 32 ^ o % 32 = r) : Geo f N (A - m) A W X U B := by
  have : A - (A - m) = m := by omega
  exact ⟨by omega, by rw [this]; exact hW, fun o ho => by rw [this] at ho; rw [hd o ho, hrun o ho], hX, hU, hB⟩

/-- From four equal columns with excess `1` to the next ones. -/
lemma loc_step {f : ℕ → ℕ} {N A r : ℕ} (hf : Good f N) (hz : Zone f N) (h22 : 22 ≤ A) (hA : A < N) (hr : Cl f A r)
    (hc : cnt f A = A + 1) {r' : ℕ} (hr' : Cl f N r') :
    ∃ A' r'', A < A' ∧ A' ≤ N ∧ Cl f A' r'' ∧ cnt f A' = A' + 1 := by
  obtain ⟨hrr, e0, e1, e2, e3⟩ := hr
  have hr32 : r < 32 := by omega
  have G : Geo f N (A - 4) A (r * 33825) 0 r 0 := by
    refine geo_run hr32 (by omega) ?_ (fun o y _ h => by simp at h) ?_ (fun y h => by simp at h) (by omega) ?_
    · intro o ho; interval_cases o <;> assumption
    · intro y hy; exact ⟨A, by omega, le_rfl, by rw [e0]; exact hy⟩
    · intro o ho; interval_cases o <;> omega
  have hgo : go PL 14 22 23 1 (r * 33825) 0 r 0 = true :=
    (allL_eq _ _).1 loc_ok r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hrr)
  have hmon : ∀ L, 22 ≤ L → A - 22 ≤ cnt f (A - 22 + L) := fun L hL =>
    (show A - 22 ≤ cnt f A by omega).trans (cnt_mono f (by omega))
  have := go_sound (a := A - 22) (s := A - 4) hf PL (fun _ F => F = 1) (fun L => cnt f (A - 22 + L) - (A - 22)) 22
    (fun L hL => by
      have := hmon L hL
      show cnt f (A - 22 + L + 1) - _ = _
      simp only [cnt]; omega) (fun L F h1 hL hF => by
      have := hmon (L + 1) (by omega)
      have : far (L + 1) (cnt f (A - 22 + L) - (A - 22)) (cnt f (A - 22 + (L + 1)) - (A - 22)) F = F :=
        far_ok (A := A - 22 + (L + 1)) hz (by omega) (by omega) (by omega) (by rw [g_ge (by omega), g_ge (by omega)])
      have : PL.prof (L + 1) (cnt f (A - 22 + L) - (A - 22)) (cnt f (A - 22 + (L + 1)) - (A - 22)) F = F := this
      rw [this, hF]; exact ⟨by norm_num, rfl⟩)
    14 22 1 (r * 33825) 0 r 0 le_rfl (by omega) (by rw [show A - 22 + 22 = A by omega]; exact G) rfl
    (by rw [show A - 22 + 22 = A by omega, hc, show A + 1 - (A - 22) = 23 by omega]; exact hgo)
  rcases this with ⟨L', W', X', U', B', q1, q2, q3, q4⟩ | ⟨-, L', F', W', X', U', B', q1, q2, q3, -, q5⟩
  · have q4 : cond (Nat.beq (cnt f (A - 22 + L') - (A - 22)) (Nat.succ L')) (clean W') false = true := q4
    rw [cond_true_iff, beq_true] at q4
    obtain ⟨r'', h⟩ := (clean_iff q3 (by omega)).1 q4.2
    have := hmon L' (by omega)
    exact ⟨A - 22 + L', r'', by omega, q2, h, by omega⟩
  · exfalso
    have h2 : clean W' = false := (q5 (by omega)).2
    rw [(clean_iff q3 (by omega)).2 ⟨r', by rw [q1]; exact hr'⟩] at h2
    exact absurd h2 (by decide)

/-- Excess `1` at four equal columns stays `1`. -/
lemma loc {f : ℕ → ℕ} {N : ℕ} (hf : Good f N) (hz : Zone f N) {r' : ℕ} (hr' : Cl f N r') :
    ∀ k A r, N - A ≤ k → 22 ≤ A → A ≤ N → Cl f A r → cnt f A = A + 1 → cnt f N = N + 1 := by
  intro k
  induction k with
  | zero => intro A r h1 _ h3 _ h5; obtain rfl : A = N := by omega
            exact h5
  | succ k ih =>
    intro A r h1 h2 h3 h4 h5
    rcases Nat.lt_or_ge A N with h | h
    · obtain ⟨A', r'', a1, a2, a3, a4⟩ := loc_step hf hz h2 h h4 h5 hr'
      exact ih A' r'' (by omega) (by omega) a2 a3 a4
    · obtain rfl : A = N := by omega
      exact h5

/-- The columns up to `A` start with the head `e` and continue with its run. -/
structure Stg (f : ℕ → ℕ) (e : ℕ × ℕ × List (ℕ × ℕ)) (A : ℕ) : Prop where
  h22 : 22 ≤ A
  run : ∀ x, 10 ≤ x → x ≤ A → f x = e.1
  pts : ∀ q ∈ e.2.2, (f q.1).testBit q.2 = true
  pair : ∃ i d, 1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ d ∧ d ≤ e.2.1 ∧ (f i).testBit (e.2.1 - d) = true ∧ (f i).testBit (e.2.1 + d) = true
  count : cnt f A = A + 2

/-- Column `i` of a word of length 22. -/
def col (w i : ℕ) : ℕ := w / 32 ^ (22 - i) % 32

set_option maxRecDepth 100000 in
lemma heads_ok : ∀ w ∈ heads, ∃ e ∈ KL, (∀ x < 23, 10 ≤ x → col w x = e.1) ∧
    (∀ q ∈ e.2.2, 1 ≤ q.1 ∧ q.1 ≤ 22 ∧ (col w q.1).testBit q.2 = true) ∧
    ∃ i < 10, ∃ d < 5, 1 ≤ i ∧ 1 ≤ d ∧ d ≤ e.2.1 ∧ (col w i).testBit (e.2.1 - d) = true ∧ (col w i).testBit (e.2.1 + d) = true := by
  decide +kernel

lemma KL_ok : ∀ e ∈ KL, (e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 4 ∨ e.1 = 8 ∨ e.1 = 16) ∧ e.2.1 < 5 ∧
    ∀ q ∈ e.2.2, 1 ≤ q.1 ∧ q.1 ≤ 7 ∧ q.2 < 5 ∧ e.1.testBit q.2 = false := by decide +kernel

lemma single_bit {r y : ℕ} (hr : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16) (h : r.testBit y = false) :
    ∃ y', y' ≠ y ∧ r.testBit y' = true := by
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by rintro rfl; simp at h, by decide⟩
  · exact ⟨1, by rintro rfl; exact absurd h (by decide), by decide⟩
  · exact ⟨2, by rintro rfl; exact absurd h (by decide), by decide⟩
  · exact ⟨3, by rintro rfl; exact absurd h (by decide), by decide⟩
  · exact ⟨4, by rintro rfl; exact absurd h (by decide), by decide⟩

lemma stg_of_head {f : ℕ → ℕ} {N W X U B : ℕ} (G : Geo f N 0 22 W X U B) (hc : cnt f 22 = 24) (hW : W ∈ heads) :
    ∃ e ∈ KL, Stg f e 22 := by
  obtain ⟨e, he, h1, h2, i, hi, d, -, i1, d1, d2, p1, p2⟩ := heads_ok W hW
  have hcol : ∀ x, 1 ≤ x → x ≤ 22 → f x = col W x := by
    intro x a b
    have := G.we (22 - x) (by omega)
    rw [show 22 - (22 - x) = x by omega] at this
    exact this.symm
  refine ⟨e, he, le_rfl, fun x a b => by rw [hcol x (by omega) b]; exact h1 x (by omega) a, fun q hq => ?_,
    ⟨i, d, i1, by omega, d1, d2, ?_, ?_⟩, hc⟩
  · obtain ⟨a, b, c⟩ := h2 q hq
    rw [hcol _ a b]; exact c
  · rw [hcol i i1 (by omega)]; exact p1
  · rw [hcol i i1 (by omega)]; exact p2

lemma rep13_digit : ∀ r ∈ [1, 2, 4, 8, 16], r * rep13 < 32 ^ 13 ∧ ∀ o < 13, r * rep13 / 32 ^ o % 32 = r := by decide +kernel

lemma killX_bit {l : List (ℕ × ℕ)} {par i : ℕ} (h : (killX l par).testBit i = true) :
    ∃ q ∈ l, ∃ d < 9, (q.1 + par + 1 + d) % 2 = 0 ∧ i = 5 * d + q.2 := by
  unfold killX at h
  obtain ⟨q, hq, h⟩ := (orL_bit _ _ _).1 h
  obtain ⟨d, hd, h⟩ := (orL_bit _ _ _).1 h
  refine ⟨q, hq, d, List.mem_range.1 hd, ?_⟩
  cases hb : Nat.beq (Nat.mod (q.1 + par + 1 + d) 2) 0
  · rw [hb] at h; simp at h
  · rw [hb] at h
    have h : (2 ^ (5 * d + q.2)).testBit i = true := h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨beq_true.1 hb, h.symm⟩

/-- The column after the run of a head is the same column again, or an empty one. -/
lemma dep_step {f : ℕ → ℕ} {N A : ℕ} (hf : Good f N) (hz : Zone f N) {e : ℕ × ℕ × List (ℕ × ℕ)} (he : e ∈ KL)
    (S : Stg f e A) (hA : A < N) {r' : ℕ} (hr' : Cl f N r') :
    Stg f e (A + 1) ∨ (A + 5 ≤ N ∧ f (A + 1) = 0 ∧ Cl f (A + 5) e.1) := by
  obtain ⟨hrr, hb5, hpts⟩ := KL_ok e he
  have h22 := S.h22
  have hr32 : e.1 < 32 := by omega
  obtain ⟨d1, d2⟩ := rep13_digit e.1 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hrr)
  have G : Geo f N (A - 13) A (e.1 * rep13) (killX e.2.2 (A % 2)) 0 (2 ^ e.2.1) := by
    refine geo_run hr32 (by omega) (fun o ho => S.run _ (by omega) (by omega)) ?_ (fun y h => by simp at h) ?_ d1 d2
    · intro o y hy h ho hfy
      obtain ⟨q, hq, d, hd, hpar, hi⟩ := killX_bit h
      obtain ⟨a1, a2, a3, a4⟩ := hpts q hq
      obtain ⟨rfl, rfl⟩ : o = d ∧ y = q.2 := by omega
      obtain ⟨y', hne, hy'⟩ := single_bit hrr a4
      obtain ⟨z, hz⟩ : ∃ z, q.1 + (A + 1 + o) = 2 * z := ⟨(q.1 + (A + 1 + o)) / 2, by omega⟩
      exact hf.alpha a1 (by omega) ho hz (S.pts q hq) hfy (by rw [S.run z (by omega) (by omega)]; exact hy') hne
    · intro y h x hx1 hx2 hx3
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
      subst h
      obtain ⟨i, d, i1, i2, d1, d2, p1, p2⟩ := S.pair
      exact hf.beta i1 (by omega) (by omega) hx2 (by omega) d1 d2 p1 p2 hx3
  have hgo : go (PD e.1) 9 22 24 1 (e.1 * rep13) (killX e.2.2 (A % 2)) 0 (Nat.pow 2 e.2.1) = true := by
    refine (allL_eq _ _).1 ((allL_eq _ _).1 dep_ok e he) (A % 2) ?_
    rcases Nat.mod_two_eq_zero_or_one A with h | h <;> rw [h] <;> simp
  have hc := S.count
  have hmon : ∀ L, 22 ≤ L → A - 22 ≤ cnt f (A - 22 + L) := fun L hL =>
    (show A - 22 ≤ cnt f A by omega).trans (cnt_mono f (by omega))
  have := go_sound (a := A - 22) (s := A - 13) hf (PD e.1) (fun _ F => F = 1) (fun L => cnt f (A - 22 + L) - (A - 22)) 22
    (fun L hL => by
      have := hmon L hL
      show cnt f (A - 22 + L + 1) - _ = _
      simp only [cnt]; omega) (fun L F h1 hL hF => by
      have := hmon (L + 1) (by omega)
      have : far (L + 1) (cnt f (A - 22 + L) - (A - 22)) (cnt f (A - 22 + (L + 1)) - (A - 22)) F = F :=
        far_ok (A := A - 22 + (L + 1)) hz (by omega) (by omega) (by omega) (by rw [g_ge (by omega), g_ge (by omega)])
      have : (PD e.1).prof (L + 1) (cnt f (A - 22 + L) - (A - 22)) (cnt f (A - 22 + (L + 1)) - (A - 22)) F = F := this
      rw [this, hF]; exact ⟨by norm_num, rfl⟩)
    9 22 1 _ _ 0 _ le_rfl (by omega) (by rw [show A - 22 + 22 = A by omega]; exact G) rfl
    (by rw [show A - 22 + 22 = A by omega, hc, show A + 2 - (A - 22) = 24 by omega]; exact hgo)
  rcases this with ⟨L', W', X', U', B', q1, q2, q3, q4⟩ | ⟨-, L', F', W', X', U', B', q1, q2, q3, -, q5⟩
  · have q6 : cond (Nat.beq L' 23) (Nat.beq W' (e.1 * rep13 * 32 + e.1))
      (cond (Nat.beq L' 27) (Nat.beq W' (e.1 * rep13 * 33554432 + e.1 * 33825)) false) = true := q4
    cases hb : Nat.beq L' 23
    · rw [hb, cond_false, cond_true_iff, beq_true, beq_true] at q6
      obtain ⟨rfl, hW⟩ := q6
      have w := fun o (ho : o < 5) => q3.we o (by omega)
      have w0 := w 0 (by omega); have w1 := w 1 (by omega); have w2 := w 2 (by omega); have w3 := w 3 (by omega)
      have w4 := w 4 (by omega)
      rw [hW] at w0 w1 w2 w3 w4
      rw [show A - 22 + 27 - 0 = A + 5 by omega] at w0
      rw [show A - 22 + 27 - 1 = A + 5 - 1 by omega] at w1
      rw [show A - 22 + 27 - 2 = A + 5 - 2 by omega] at w2
      rw [show A - 22 + 27 - 3 = A + 5 - 3 by omega] at w3
      rw [show A - 22 + 27 - 4 = A + 1 by omega] at w4
      refine Or.inr ⟨by omega, by rw [← w4]; norm_num; omega, hrr, ?_, ?_, ?_, ?_⟩
      · rw [← w0]; norm_num; omega
      · rw [← w1]; norm_num; omega
      · rw [← w2]; norm_num; omega
      · rw [← w3]; norm_num; omega
    · rw [hb, cond_true, beq_true] at q6
      obtain rfl := beq_true.1 hb
      have w0 := q3.we 0 (by omega)
      rw [q6, show A - 22 + 23 - 0 = A + 1 by omega] at w0
      have hA1 : f (A + 1) = e.1 := by rw [← w0]; norm_num; omega
      refine Or.inl ⟨by omega, fun x a b => ?_, S.pts, S.pair, ?_⟩
      · rcases Nat.lt_or_ge A x with h | h
        · rw [show x = A + 1 by omega]; exact hA1
        · exact S.run x a h
      · show cnt f A + pop (f (A + 1)) = _
        rw [hA1, pop_single hrr, hc]
  · exfalso
    have h2 : clean W' = false := (q5 (by omega)).2
    rw [(clean_iff q3 (by omega)).2 ⟨r', by rw [q1]; exact hr'⟩] at h2
    exact absurd h2 (by decide)

/-- A set with a head: the run goes on to column `N`, or is interrupted by an empty column and continues. -/
lemma dep {f : ℕ → ℕ} {N : ℕ} (hf : Good f N) (hz : Zone f N) {e : ℕ × ℕ × List (ℕ × ℕ)} (he : e ∈ KL) {r' : ℕ}
    (hr' : Cl f N r') : ∀ k A, N - A ≤ k → A ≤ N → Stg f e A →
      Stg f e N ∨ ∃ E, Stg f e E ∧ E + 5 ≤ N ∧ f (E + 1) = 0 ∧ Cl f (E + 5) e.1 := by
  intro k
  induction k with
  | zero => intro A h1 h2 h; obtain rfl : A = N := by omega
            exact Or.inl h
  | succ k ih =>
    intro A h1 h2 h
    rcases Nat.lt_or_ge A N with h' | h'
    · rcases dep_step hf hz he h h' hr' with h3 | ⟨a, b, c⟩
      · exact ih (A + 1) (by omega) (by omega) h3
      · exact Or.inr ⟨A, h, a, b, c⟩
    · obtain rfl : A = N := by omega
      exact Or.inl h

lemma cnt_dep {f : ℕ → ℕ} {e : ℕ × ℕ × List (ℕ × ℕ)} {E : ℕ} (S : Stg f e E) (h : f (E + 1) = 0) (hc : Cl f (E + 5) e.1) :
    cnt f (E + 1) = E + 2 ∧ cnt f (E + 5) = E + 6 := by
  obtain ⟨hr, h5, h4, h3, h2⟩ := hc
  have p := pop_single hr
  have h4 : f (E + 4) = e.1 := h4
  have h3 : f (E + 3) = e.1 := h3
  have h2 : f (E + 2) = e.1 := h2
  have c := S.count
  have p0 : pop 0 = 0 := by decide
  constructor
  · show cnt f E + pop (f (E + 1)) = _
    rw [h, p0, c]
  · show cnt f E + pop (f (E + 1)) + pop (f (E + 2)) + pop (f (E + 3)) + pop (f (E + 4)) + pop (f (E + 5)) = _
    rw [h, h2, h3, h4, h5, p0, p, c]

lemma pairB : ∀ e ∈ KL, ∀ e' ∈ KL, e.1 = e'.1 → ∀ par < 2, ∃ q₁ ∈ e.2.2, ∃ q₁' ∈ e'.2.2, ∃ q₂ ∈ e.2.2, ∃ q₂' ∈ e'.2.2,
    q₁.2 = q₁'.2 ∧ q₂.2 = q₂'.2 ∧ (q₁.1 + par + 1 + q₁'.1) % 2 = 0 ∧ (q₂.1 + par + 1 + q₂'.1) % 2 = 0 ∧
    q₁.1 + q₂'.1 ≠ q₂.1 + q₁'.1 := by decide +kernel

/-- Two heads and one run with at most one other column between them. -/
lemma fin_two {f : ℕ → ℕ} {n E A A' : ℕ} (hn : 52 ≤ n) (hf : Good f n) {e e' : ℕ × ℕ × List (ℕ × ℕ)} (he : e ∈ KL)
    (he' : e' ∈ KL) (S : Stg f e A) (S' : Stg (rv n f) e' A') (hr : e.1 = e'.1)
    (hrun : ∀ x, 10 ≤ x → x ≤ n - 9 → x ≠ E → f x = e.1) : False := by
  obtain ⟨q₁, a1, q₁', a2, q₂, a3, q₂', a4, h1, h2, h3, h4, h5⟩ := pairB e he e' he' hr (n % 2) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hrr, -, hp⟩ := KL_ok e he
  have hp' := (KL_ok e' he').2.2
  have key : ∀ q ∈ e.2.2, ∀ q' ∈ e'.2.2, q.2 = q'.2 → (q.1 + n % 2 + 1 + q'.1) % 2 = 0 → q.1 + (n + 1 - q'.1) = 2 * E := by
    intro q hq q' hq' hy hpar
    obtain ⟨b1, b2, b3, b4⟩ := hp q hq
    obtain ⟨c1, c2, c3, c4⟩ := hp' q' hq'
    obtain ⟨z, hz⟩ : ∃ z, q.1 + (n + 1 - q'.1) = 2 * z := ⟨(q.1 + (n + 1 - q'.1)) / 2, by omega⟩
    by_contra hE
    obtain ⟨y', hne, hy'⟩ := single_bit hrr b4
    have t := S'.pts q' hq'
    rw [← hy] at t
    exact hf.alpha b1 (by omega) (by omega) hz (S.pts q hq) t
      (by rw [hrun z (by omega) (by omega) (by omega)]; exact hy') hne
  have k1 := key q₁ a1 q₁' a2 h1 h3
  have k2 := key q₂ a3 q₂' a4 h2 h4
  have := (hp' q₁' a2).2.1
  have := (hp' q₂' a4).2.1
  omega

/-- A head and the other end with excess `1`. -/
lemma fin_one {f : ℕ → ℕ} {n L : ℕ} (hn : 52 ≤ n) (hf : Good f n) {e : ℕ × ℕ × List (ℕ × ℕ)} (he : e ∈ KL)
    (h22 : 22 ≤ L) (h30 : L ≤ 30) (S : Stg f e (n - L + 4)) {W X U B : ℕ} (G : Geo (rv n f) 30 0 L W X U B)
    (hp : pairK W L = true) (hr : e.1 = f (n - L + 1)) : False := by
  obtain ⟨hrr, hb5, hpts⟩ := KL_ok e he
  have hW : W % 32 = e.1 := by
    have := G.we 0 (by omega)
    simp only [pow_zero, Nat.div_one, Nat.sub_zero] at this
    rw [this, hr]; unfold rv; congr 1; omega
  have bit : ∀ o y, y < 5 → hasB W (5 * o + y) = true → o < L ∧ (f (n + 1 - (L - o))).testBit y = true := by
    intro o y hy h
    have := G.bit hy (hasB_bit h)
    exact ⟨by omega, this.2⟩
  have h := (allL_eq _ _).1 hp e he
  rw [show Nat.beq e.1 (Nat.mod W 32) = true from beq_true.2 hW.symm, cond_true] at h
  cases hb : anyL (List.range 30) fun o => cond (Nat.ble (Nat.succ o) L) (hasB W (Nat.add (Nat.mul 5 o) e.2.1)) false
  · rw [hb, cond_false] at h
    have h := (allL_eq _ _).1 h (n % 2) (by rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp)
    obtain ⟨q, hq, h⟩ := (anyL_eq _ _).1 h
    obtain ⟨o, -, h⟩ := (anyL_eq _ _).1 h
    rw [cond_true_iff, cond_true_iff, cond_true_iff, beq_true, ble_true, ble_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h2 : (q.1 + n % 2 + (1 + (L - o))) % 2 = 0 := h2
    have h3 : o + 1 ≤ L := h3
    have h4 : q.1 + (L + o) ≤ 59 := h4
    obtain ⟨b1, b2, b3, b4⟩ := hpts q hq
    obtain ⟨-, t⟩ := bit o q.2 b3 h1
    obtain ⟨z, hz⟩ : ∃ z, q.1 + (n + 1 - (L - o)) = 2 * z := ⟨(q.1 + (n + 1 - (L - o))) / 2, by omega⟩
    obtain ⟨y', hne, hy'⟩ := single_bit hrr b4
    exact hf.alpha b1 (by omega) (by omega) hz (S.pts q hq) t
      (by rw [S.run z (by omega) (by omega)]; exact hy') hne
  · obtain ⟨o, -, h'⟩ := (anyL_eq _ _).1 hb
    rw [cond_true_iff, ble_true] at h'
    obtain ⟨o1, t⟩ := bit o e.2.1 hb5 h'.2
    obtain ⟨i, d, i1, i2, d1, d2, p1, p2⟩ := S.pair
    exact hf.beta i1 (by omega) (by omega) (by omega) (by omega) d1 d2 p1 p2 t

lemma cl_rv {f : ℕ → ℕ} {n d r : ℕ} (h4 : 4 ≤ d) (hd : d ≤ n) (h : Cl (rv n f) d r) : Cl f (n - d + 4) r := by
  obtain ⟨h0, h1, h2, h3, h5⟩ := h
  unfold rv at h1 h2 h3 h5
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [← h5]; congr 1; omega
  · rw [← h3]; congr 1; omega
  · rw [← h2]; congr 1; omega
  · rw [← h1]; congr 1; omega

/-- The excess at the four equal columns that face the right end. -/
lemma cnt_cl {f : ℕ → ℕ} {n d r : ℕ} (h : Cl f (n - d + 4) r) : ∀ j ≤ 4, cnt f (n - d + j) = cnt f (n - d) + j := by
  obtain ⟨h0, h1, h2, h3, h5⟩ := h
  have p := pop_single h0
  have h2 : f (n - d + 3) = r := h2
  have h3 : f (n - d + 2) = r := h3
  have h5 : f (n - d + 1) = r := h5
  intro j hj
  interval_cases j
  · rfl
  · show cnt f (n - d) + pop (f (n - d + 1)) = _; rw [h5, p]
  · show cnt f (n - d) + pop (f (n - d + 1)) + pop (f (n - d + 2)) = _; rw [h5, h3, p]
  · show cnt f (n - d) + pop (f (n - d + 1)) + pop (f (n - d + 2)) + pop (f (n - d + 3)) = _; rw [h5, h3, h2, p]
  · show cnt f (n - d) + pop (f (n - d + 1)) + pop (f (n - d + 2)) + pop (f (n - d + 3)) + pop (f (n - d + 4)) = _
    rw [h5, h3, h2, h1, p]

section
variable (hall : ∀ k < 32 ^ 18, ∃ lo hi, lo ≤ k ∧ k ≤ hi ∧ chunkF lo hi = true) {f : ℕ → ℕ} {n : ℕ}

lemma zone {f : ℕ → ℕ} {n : ℕ} (hn : 52 ≤ n) (hf : Good f n) (hb : ∀ m < n, Bd m) (h : n + 3 ≤ cnt f n) {p : ℕ}
    (hp : p + 22 ≤ n) : Zone f p := by
  intro c h1 h2
  have g1 := g_ge (show 22 ≤ n by omega)
  have g2 := g_ge (show 22 ≤ n - c by omega)
  have := cnt_low hf hb (by omega) h1 (by omega)
  exact ⟨by omega, hb c (by omega) f (hf.mono (by omega))⟩

include hall in
/-- A set with a head on the left. -/
lemma head_false (hn : 52 ≤ n) (hf : Good f n) (hb : ∀ m < n, Bd m) (h : n + 3 ≤ cnt f n)
    {e : ℕ × ℕ × List (ℕ × ℕ)} (he : e ∈ KL) (S : Stg f e 22) : False := by
  have hf' := hf.rv
  have h' : n + 3 ≤ cnt (rv n f) n := by
    have := cnt_rv f n n le_rfl
    simp only [Nat.sub_self, cnt, Nat.add_zero] at this; omega
  have tot := cnt_rv f n
  obtain ⟨d, W, X, U, B, d1, d2, G, hl⟩ := first_clean hall (hf'.mono (show 30 ≤ n by omega))
    (zone hn hf' hb h' (by omega)) le_rfl (Or.inl rfl)
  obtain ⟨-, hcl, htype⟩ := leaf0_iff hl
  obtain ⟨r', hr'⟩ := (clean_iff G (by omega)).1 hcl
  have hp := cl_rv (by omega) (by omega) hr'
  have hcc := cnt_cl hp
  have hz : Zone f (n - d + 4) := by
    intro c c1 c2
    rcases Nat.lt_or_ge (n - d) c with hc | hc
    · have a := zone hn hf hb h (p := n - d) (by omega) (n - d) (by omega) le_rfl
      have b := hcc (c - (n - d)) (by omega)
      rw [show n - d + (c - (n - d)) = c by omega] at b
      rw [g_ge (by omega)] at a ⊢
      omega
    · exact zone hn hf hb h (p := n - d) (by omega) c c1 hc
  rcases dep (hf.mono (by omega)) hz he hp _ 22 le_rfl (by omega) S with S1 | ⟨E, S1, E1, E2, E3⟩
  · have hr : e.1 = r' := by rw [← S1.run (n - d + 4) (by omega) le_rfl, hp.2.1]
    rcases htype with ⟨-, hpk⟩ | ⟨t1, t2, t3⟩
    · exact fin_one hn hf he d1 d2 S1 G hpk (S1.run (n - d + 1) (by omega) (by omega)).symm
    · subst t1
      obtain ⟨e', he', S'⟩ := stg_of_head G t2 t3
      have hr2 : e.1 = e'.1 := by rw [hr, ← hr'.2.1]; exact S'.run 22 (by norm_num) le_rfl
      refine fin_two (E := 0) hn hf he he' S1 S' hr2 fun x x1 x2 _ => ?_
      rcases Nat.lt_or_ge (n - 22 + 4) x with hx | hx
      · have := S'.run (n + 1 - x) (by omega) (by omega)
        rw [hr2, ← this]; unfold rv; congr 1; omega
      · exact S1.run x x1 hx
  · obtain ⟨c1, c2⟩ := cnt_dep S1 E2 E3
    have h22 := S1.h22
    have hq : Cl (rv n f) (n - (E + 1)) e.1 := by
      obtain ⟨a0, a1, a2, a3, a4⟩ := E3
      refine ⟨a0, ?_, ?_, ?_, ?_⟩ <;> unfold rv
      · rw [← a4]; congr 1; omega
      · rw [← a3]; congr 1; omega
      · rw [← a2]; congr 1; omega
      · rw [← a1]; congr 1; omega
    have hzq := zone hn hf' hb h' (p := n - (E + 1)) (by omega)
    have hfq := hf'.mono (show n - (E + 1) ≤ n by omega)
    have cq : n - (E + 1) + 2 ≤ cnt (rv n f) (n - (E + 1)) := by
      have := tot (n - (E + 1)) (by omega)
      rw [show n - (n - (E + 1)) = E + 1 by omega] at this
      omega
    rcases htype with ⟨t1, -⟩ | ⟨t1, t2, t3⟩
    · have := loc hfq hzq hq _ d r' le_rfl d1 (by omega) hr' t1
      omega
    · subst t1
      obtain ⟨e', he', S'⟩ := stg_of_head G t2 t3
      rcases dep hfq hzq he' hq _ 22 le_rfl (by omega) S' with S2 | ⟨E', S2, F1, F2, F3⟩
      · have hr2 : e.1 = e'.1 := by rw [← S2.run (n - (E + 1)) (by omega) le_rfl, hq.2.1]
        refine fin_two (E := E + 1) hn hf he he' S1 S2 hr2 fun x x1 x2 x3 => ?_
        rcases Nat.lt_or_ge E x with hx | hx
        · have := S2.run (n + 1 - x) (by omega) (by omega)
          rw [hr2, ← this]; unfold rv; congr 1; omega
        · exact S1.run x x1 hx
      · have := loc hfq hzq hq _ (E' + 5) _ le_rfl (by have := S2.h22; omega) F1 F3 (cnt_dep S2 F2 F3).2
        omega

include hall in
/-- The induction step for `n ≥ 52`. -/
theorem far_case (hn : 52 ≤ n) (hb : ∀ m < n, Bd m) : Bd n := by
  have type : ∀ f, Good f n → n + 3 ≤ cnt f n → ∃ d W X U B, 22 ≤ d ∧ d ≤ 30 ∧ Geo f 30 0 d W X U B ∧
      leaf0 d (cnt f d) W = true := fun f hf h =>
    first_clean hall (hf.mono (show 30 ≤ n by omega)) (zone hn hf hb h (by omega)) le_rfl (Or.inl rfl)
  intro f hf
  rw [g_ge (by omega)]
  by_contra hc
  have h : n + 3 ≤ cnt f n := by omega
  have hf' := hf.rv
  have tot := cnt_rv f n
  have h' : n + 3 ≤ cnt (rv n f) n := by
    have := tot n le_rfl
    simp only [Nat.sub_self, cnt, Nat.add_zero] at this; omega
  obtain ⟨c, W, X, U, B, c1, c2, G, hl⟩ := type f hf h
  obtain ⟨-, hcl, htype⟩ := leaf0_iff hl
  obtain ⟨r, hr⟩ := (clean_iff G (by omega)).1 hcl
  obtain ⟨d, W', X', U', B', d1, d2, G', hl'⟩ := type (rv n f) hf' h'
  obtain ⟨-, hcl', htype'⟩ := leaf0_iff hl'
  obtain ⟨r', hr'⟩ := (clean_iff G' (by omega)).1 hcl'
  rcases htype with ⟨t1, -⟩ | ⟨t1, t2, t3⟩
  · rcases htype' with ⟨s1, -⟩ | ⟨s1, s2, s3⟩
    · -- both ends have excess 1
      have hp := cl_rv (by omega) (by omega) hr'
      have hcc := cnt_cl hp
      have hz : Zone f (n - d + 4) := by
        intro x x1 x2
        rcases Nat.lt_or_ge (n - d) x with hx | hx
        · have a := zone hn hf hb h (p := n - d) (by omega) (n - d) (by omega) le_rfl
          have b := hcc (x - (n - d)) (by omega)
          rw [show n - d + (x - (n - d)) = x by omega] at b
          rw [g_ge (by omega)] at a ⊢
          omega
        · exact zone hn hf hb h (p := n - d) (by omega) x x1 hx
      have e1 := tot d (by omega)
      have e2 := hcc 4 le_rfl
      -- the first four equal columns on the left end at or before column `n - d + 4`
      obtain ⟨c', V, X₂, U₂, B₂, k1, k2, G₂, hl₂⟩ : ∃ c W X U B, 22 ≤ c ∧ c ≤ n - d + 4 ∧ Geo f (min 30 (n - d + 4)) 0 c W X U B ∧
          leaf0 c (cnt f c) W = true := by
        rcases Nat.lt_or_ge (n - d + 4) 30 with hh | hh
        · obtain ⟨c', V, X₂, U₂, B₂, k1, k2, k3, k4⟩ := first_clean hall (hf.mono (by omega)) hz (by omega)
            (Or.inr ⟨by omega, r', hp⟩)
          exact ⟨c', V, X₂, U₂, B₂, k1, k2, by rw [Nat.min_eq_right (by omega)]; exact k3, k4⟩
        · exact ⟨c, W, X, U, B, c1, by omega, by rw [Nat.min_eq_left hh]; exact G, hl⟩
      obtain ⟨-, u1, u2⟩ := leaf0_iff hl₂
      obtain ⟨r₂, hr₂⟩ := (clean_iff G₂ (by omega)).1 u1
      rcases u2 with ⟨u2, -⟩ | ⟨rfl, u2, u3⟩
      · have := loc (hf.mono (by omega)) hz hp _ c' r₂ le_rfl k1 k2 hr₂ u2
        omega
      · obtain ⟨e, he, S⟩ := stg_of_head G₂ u2 u3
        exact head_false hall hn hf hb h he S
    · subst s1
      obtain ⟨e, he, S⟩ := stg_of_head G' s2 s3
      exact head_false hall hn hf' hb h' he S
  · subst t1
    obtain ⟨e, he, S⟩ := stg_of_head G t2 t3
    exact head_false hall hn hf hb h he S

end

end Five
end IsoStrip
