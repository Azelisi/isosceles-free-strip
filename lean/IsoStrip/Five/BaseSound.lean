import IsoStrip.Five.Basics
import IsoStrip.Five.BaseDefs

/-! # Five rows: soundness of the base search, `n ≤ 51` -/

namespace IsoStrip
namespace Five

noncomputable def okCheck : Bool :=
  allL (List.range 52) fun L => allL (List.range 52) fun n => allL (List.range 8) fun e =>
    cond (Nat.ble 1 L) (cond (Nat.ble L n) (cond (Nat.ble (g n + 3) (e + g (n - L)))
      (cond (cond (Nat.beq L n) true (Nat.ble e (g L + 2)))
        (cond (cond (Nat.beq n (2 * L)) (Nat.ble (g n + 5) (2 * e)) true)
          (Nat.beq (Nat.mod (Nat.div okT (Nat.pow 2 (64 * (8 * L + e) + n))) 2) 1) true) true) true) true) true

set_option maxRecDepth 100000 in
lemma okCheck_ok : okCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma g_le_small : ∀ n < 22, g n ≤ 4 := by decide +kernel

lemma g_le (n : ℕ) : g n ≤ 4 := by
  rcases Nat.lt_or_ge n 22 with h | h
  · exact g_le_small n h
  · rw [g_ge h]; norm_num

lemma g_pos_small : ∀ n < 22, 1 ≤ n → 2 ≤ g n := by decide +kernel

lemma g_pos {n : ℕ} (h : 1 ≤ n) : 2 ≤ g n := by
  rcases Nat.lt_or_ge n 22 with h' | h'
  · exact g_pos_small n h' h
  · rw [g_ge h']

lemma okT_bit {L n e : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) (hn : n ≤ 51) (he : e < 8) (h1 : g n + 3 ≤ e + g (n - L))
    (h2 : L = n ∨ e ≤ g L + 2) (h3 : n = 2 * L → g n + 5 ≤ 2 * e) : okT.testBit (64 * (8 * L + e) + n) = true := by
  have h := okCheck_ok
  unfold okCheck at h
  have h := (allL_eq _ _).1 h L (List.mem_range.2 (by omega))
  have h := (allL_eq _ _).1 h n (List.mem_range.2 (by omega))
  have h := (allL_eq _ _).1 h e (List.mem_range.2 he)
  rw [Nat.ble_eq_true_of_le hL, Nat.ble_eq_true_of_le hLn, Nat.ble_eq_true_of_le h1, cond_true, cond_true, cond_true] at h
  have t2 : (cond (Nat.beq L n) true (Nat.ble e (g L + 2))) = true := by
    cases hb : Nat.beq L n
    · rcases h2 with h2 | h2
      · exact absurd h2 (Nat.ne_of_beq_eq_false hb)
      · exact Nat.ble_eq_true_of_le h2
    · rfl
  have t3 : (cond (Nat.beq n (2 * L)) (Nat.ble (g n + 5) (2 * e)) true) = true := by
    cases hb : Nat.beq n (2 * L)
    · rfl
    · exact Nat.ble_eq_true_of_le (h3 (Nat.eq_of_beq_eq_true hb))
  rw [t2, t3, cond_true, cond_true] at h
  have h : okT / 2 ^ (64 * (8 * L + e) + n) % 2 = 1 := Nat.eq_of_beq_eq_true h
  rw [Nat.testBit_eq_decide_div_mod_eq, h]; rfl

lemma force'_eq (n : ℕ) (k : ℕ → ℕ) : force' n k = k n := by cases n <;> rfl

lemma bprof_bit {L n c c1 F : ℕ} (hF : F.testBit n = true) (hL : 1 ≤ L) (hLn : L ≤ n) (hn : n ≤ 51)
    (h1 : L + g n + 1 ≤ c1 + g (n - L)) (h2 : L < n → c1 ≤ L + g L)
    (h3 : n + g n + 1 ≤ (if n = 2 * L then 2 * c1 else if n + 1 = 2 * L then c + c1 else n + g n + 1)) :
    (bprof L c c1 F).testBit n = true := by
  have g0 := g_le n
  have g1 := g_le L
  have g2 := g_le (n - L)
  have hL52 : Nat.ble 52 L = false := by
    cases h : Nat.ble 52 L
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
  unfold bprof
  rw [hL52, cond_false, force'_eq]
  generalize he : (cond (Nat.ble (Nat.add L 5) c1) 7 (Nat.sub (Nat.add c1 2) L)) = e
  have he' : (L + 5 ≤ c1 ∧ e = 7) ∨ (c1 < L + 5 ∧ e = c1 + 2 - L) := by
    cases h : Nat.ble (Nat.add L 5) c1
    · rw [h] at he
      refine Or.inr ⟨?_, he.symm⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (show L + 5 ≤ c1 by omega : Nat.add L 5 ≤ c1)] at h
      exact absurd h (by decide)
    · rw [h] at he
      exact Or.inl ⟨Nat.le_of_ble_eq_true h, he.symm⟩
  have hg0 : g 0 = 0 := by decide +kernel
  have hbit : okT.testBit (64 * (8 * L + e) + n) = true := by
    rcases he' with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have : L = n := by by_contra hc; have := h2 (by omega); omega
      subst this
      exact okT_bit hL le_rfl hn (by norm_num) (by omega) (Or.inl rfl) (fun h => by omega)
    · refine okT_bit hL hLn hn (by omega) (by omega) ?_ (fun h => ?_)
      · rcases Nat.lt_or_ge L n with h | h
        · have := h2 h; exact Or.inr (by omega)
        · exact Or.inl (by omega)
      · rw [if_pos h] at h3; omega
  have hF1 : (Nat.land F (Nat.mod (Nat.div okT (Nat.pow 2 (Nat.mul 64 (Nat.add (Nat.mul 8 L) e))))
      18446744073709551616)).testBit n = true := by
    show (F &&& (okT / 2 ^ (64 * (8 * L + e)) % 18446744073709551616)).testBit n = true
    rw [Nat.testBit_and, hF, show 18446744073709551616 = 2 ^ 64 by norm_num, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, Nat.add_comm n, hbit]
    simp; omega
  cases hc : Nat.ble (Nat.add (Nat.sub (Nat.mul 2 L) 1) (Nat.succ (g (Nat.sub (Nat.mul 2 L) 1)))) (Nat.add c c1)
  · show (Nat.xor _ (Nat.land _ (Nat.pow 2 _))).testBit n = true
    have hne : 2 * L - 1 ≠ n := by
      intro h
      have : Nat.ble (Nat.add (Nat.sub (Nat.mul 2 L) 1) (Nat.succ (g (Nat.sub (Nat.mul 2 L) 1)))) (Nat.add c c1) = true := by
        refine Nat.ble_eq_true_of_le ?_
        show (2 * L - 1) + (g (2 * L - 1) + 1) ≤ c + c1
        rw [h]
        rw [if_neg (by omega), if_pos (by omega)] at h3
        omega
      rw [this] at hc; exact absurd hc (by decide)
    generalize Nat.land F _ = F1 at hF1 ⊢
    show (F1 ^^^ (F1 &&& 2 ^ (2 * L - 1))).testBit n = true
    rw [Nat.testBit_xor, Nat.testBit_and, hF1, Nat.testBit_two_pow]
    simp [hne]
  · exact hF1

/-- The first 18 columns as a number, first column in the high digit. -/
def key (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 32 * key f n + f (n + 1)

lemma key_lt {f : ℕ → ℕ} (hf : ∀ x, f x < 32) (n : ℕ) : key f n < 32 ^ n := by
  induction n with
  | zero => simp [key]
  | succ n ih => have := hf (n + 1); simp only [key, pow_succ]; omega

lemma key_div {f : ℕ → ℕ} (hf : ∀ x, f x < 32) (L k : ℕ) : key f (L + k) / 32 ^ k = key f L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have : key f (L + (k + 1)) / 32 = key f (L + k) := by
      have := hf (L + k + 1)
      show (32 * key f (L + k) + f (L + k + 1)) / 32 = _
      omega
    rw [this, ih]

lemma word_eq_key {f : ℕ → ℕ} : ∀ A W : ℕ, W < 32 ^ A → (∀ o < A, W / 32 ^ o % 32 = f (A - o)) → W = key f A := by
  intro A
  induction A with
  | zero => intro W h _; simpa [key] using h
  | succ A ih =>
    intro W h hd
    have h0 := hd 0 (by omega)
    have := ih (W / 32) (by rw [pow_succ] at h; omega) (fun o ho => by
      have := hd (o + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul] at this
      rw [this]; congr 1; omega)
    simp only [pow_zero, Nat.div_one, Nat.sub_zero] at h0
    show W = 32 * key f A + f (A + 1)
    omega

lemma out_false {f : ℕ → ℕ} (hf : ∀ x, f x < 32) {lo hi N L W X U B : ℕ} (k1 : lo ≤ key f 18) (k2 : key f 18 ≤ hi)
    (G : Geo f N 0 L W X U B) : out lo hi L W = false := by
  have hw := word_eq_key L W G.wl G.we
  rcases Nat.lt_or_ge 18 L with h' | h'
  · unfold out
    have : Nat.ble L 18 = false := by
      cases h : Nat.ble L 18
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    rw [this]; rfl
  · have hd := key_div hf L (18 - L)
    rw [show L + (18 - L) = 18 by omega] at hd
    have t1 : Nat.ble (Nat.div lo (Nat.pow 32 (Nat.sub 18 L))) W = true := by
      refine Nat.ble_eq_true_of_le ?_
      show lo / 32 ^ (18 - L) ≤ W
      rw [hw, ← hd]; exact Nat.div_le_div_right k1
    have t2 : Nat.ble W (Nat.div hi (Nat.pow 32 (Nat.sub 18 L))) = true := by
      refine Nat.ble_eq_true_of_le ?_
      show W ≤ hi / 32 ^ (18 - L)
      rw [hw, ← hd]; exact Nat.div_le_div_right k2
    unfold out
    rw [Nat.ble_eq_true_of_le h', t1, t2]
    rfl

/-- The base case, from the kernel computation. -/
theorem base_case (hall : ∀ k < 32 ^ 18, ∃ lo hi, lo ≤ k ∧ k ≤ hi ∧ chunk lo hi = true) {n : ℕ} (h1 : 1 ≤ n)
    (h51 : n ≤ 51) (hb : ∀ m < n, Bd m) : Bd n := by
  -- the half with more points comes first
  have main : ∀ f, Good f n → n + g n + 1 ≤ cnt f n → n + g n + 1 ≤ cnt f (n / 2) + cnt f (n - n / 2) → False := by
    intro f hf h hmid
    obtain ⟨lo, hi, k1, k2, hch⟩ := hall (key f 18) (key_lt hf.lt 18)
    have hout : ∀ L W X U B, Geo f n 0 (0 + L) W X U B → out lo hi L W = false := by
      intro L W X U B G
      rw [Nat.zero_add] at G
      exact out_false hf.lt k1 k2 G
    have hF0 : (4503599627370494).testBit n = true := by interval_cases n <;> decide
    have := go_sound (a := 0) (s := 0) hf (PB lo hi) (fun _ F => F.testBit n = true) (cnt f) 0
      (fun L _ => by simp [cnt]) (fun L F _ hL hF => by
        have hb1 : (bprof (L + 1) (cnt f L) (cnt f (L + 1)) F).testBit n = true := by
          refine bprof_bit hF (by omega) (by omega) h51 ?_ ?_ ?_
          · exact cnt_low hf hb h (by omega) (by omega)
          · intro hlt; exact hb (L + 1) hlt f (hf.mono (by omega))
          · split_ifs with e1 e2
            · rw [show n / 2 = L + 1 by omega, show n - (L + 1) = L + 1 by omega] at hmid; omega
            · rw [show n / 2 = L by omega, show n - L = L + 1 by omega] at hmid; omega
            · exact le_rfl
        refine ⟨fun h0 => ?_, hb1⟩
        have h0 : bprof (L + 1) (cnt f L) (cnt f (L + 1)) F = 0 := h0
        rw [h0] at hb1; simp at hb1)
      52 0 _ 0 0 0 0 le_rfl (by omega) (geo_zero f n) hF0 hch
    rcases this with ⟨L', W', X', U', B', -, q2, q3, q4⟩ | ⟨-, L', F', W', X', U', B', q1, -, q3, q4, q5⟩
    · exact absurd q4 (by rw [show (PB lo hi).leaf L' (cnt f L') W' = out lo hi L' W' from rfl, hout L' _ _ _ _ q3]; decide)
    · have h' := (q5 (by omega)).2
      have h' : cond (dj F' (Nat.pow 2 L')) false true = false := h'
      have : dj F' (Nat.pow 2 L') = false := by
        have hnz : F' &&& 2 ^ L' ≠ 0 := by
          intro h0
          have : (F' &&& 2 ^ L').testBit L' = true := by
            rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, show L' = n by omega]; exact q4
          rw [h0] at this; simp at this
        cases hh : dj F' (Nat.pow 2 L')
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) hnz
      rw [this] at h'; exact absurd h' (by decide)
  intro f hf
  by_contra hc
  have hc : n + g n + 1 ≤ cnt f n := by omega
  have e1 := cnt_rv f n (n / 2) (by omega)
  have e2 := cnt_rv f n (n - n / 2) (by omega)
  have e0 := cnt_rv f n n le_rfl
  rw [show n - (n - n / 2) = n / 2 by omega] at e2
  simp only [Nat.sub_self, cnt, Nat.add_zero] at e0
  rcases Nat.lt_or_ge (cnt f (n / 2) + cnt f (n - n / 2)) (n + g n + 1) with h | h
  · exact main (rv n f) hf.rv (by omega) (by omega)
  · exact main f hf hc h

end Five
end IsoStrip
