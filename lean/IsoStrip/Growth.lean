import IsoStrip.Basic

/-!
# The excess grows with the number of rows (thm:growth)

For odd primes `p 1 < ⋯ < p f` that are close together, a column with `f` points followed by columns with one
point, whose row goes down by 2 at `f` places `c 1 < ⋯ < c f`, is isosceles-free.
-/

namespace IsoStrip
namespace Growth

/-- The hypotheses on the primes. -/
structure Primes (f : ℕ) (p : ℕ → ℤ) : Prop where
  pos : 1 ≤ f
  prime : ∀ i, 1 ≤ i → i ≤ f → ∃ q : ℕ, q.Prime ∧ p i = q
  odd : ∀ i, 1 ≤ i → i ≤ f → p i % 2 = 1
  gap : ∀ i, 1 ≤ i → i < f → p i + 4 ≤ p (i + 1)
  big : 16 * (f : ℤ) ≤ p 1
  close : 2 * p f ^ 2 < 3 * (p 1 ^ 2 - 4 * (f : ℤ) ^ 2 - 1)

/-- The places of the steps. -/
def c (f : ℕ) (p : ℕ → ℤ) (i : ℕ) : ℤ := ((p i - 2 * i + 2) ^ 2 - 4 * ((f : ℤ) - i + 1) ^ 2 - 1) / 2

/-- The number of steps up to column `x`. -/
def rho (f : ℕ) (p : ℕ → ℤ) (x : ℤ) : ℕ := ((Finset.Icc 1 f).filter fun j => c f p j ≤ x).card

variable {f : ℕ} {p : ℕ → ℤ}

lemma two_c (h : Primes f p) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ f) :
    2 * c f p i = (p i - 2 * i + 2) ^ 2 - 4 * ((f : ℤ) - i + 1) ^ 2 - 1 := by
  obtain ⟨m, hm⟩ : ∃ m, p i = 2 * m + 1 := ⟨p i / 2, by have := h.odd i h1 h2; omega⟩
  unfold c
  refine Int.mul_ediv_cancel' ⟨2 * (m - i + 1) ^ 2 + 2 * (m - i + 1) - 2 * ((f : ℤ) - i + 1) ^ 2, ?_⟩
  rw [hm]; ring

lemma p_mono (h : Primes f p) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ f) : p i ≤ p j := by
  induction j, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => have := h.gap j (by omega) (by omega); have := ih (by omega); omega

lemma c_step (h : Primes f p) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < f) : c f p i + 28 * f ≤ c f p (i + 1) := by
  have a := two_c h h1 h2.le
  have b := two_c h (i := i + 1) (by omega) h2
  have g := h.gap i h1 h2
  have m := p_mono h le_rfl h1 h2.le
  have big := h.big
  have hi : (i : ℤ) + 1 ≤ f := by exact_mod_cast h2
  have hi1 : (1 : ℤ) ≤ i := by exact_mod_cast h1
  push_cast at b
  obtain ⟨e, he, hq⟩ : ∃ e : ℤ, 0 ≤ e ∧ p (i + 1) = p i + 4 + e := ⟨p (i + 1) - p i - 4, by omega, by ring⟩
  rw [hq] at b
  nlinarith [mul_nonneg he (show 0 ≤ p i - 2 * i by omega), mul_nonneg he he]

lemma c_gap (h : Primes f p) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ f) :
    c f p i + 28 * f * ((j : ℤ) - i) ≤ c f p j := by
  induction j, h2 using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have a := c_step h (i := j) (by omega) (by omega)
    have b := ih (by omega)
    push_cast; linarith

lemma c_mono (h : Primes f p) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ f) : c f p i ≤ c f p j := by
  have a := c_gap h h1 h2 h3
  have : (0 : ℤ) ≤ 28 * f * ((j : ℤ) - i) := by
    have : (i : ℤ) ≤ j := by exact_mod_cast h2
    exact mul_nonneg (by positivity) (by omega)
  omega

lemma rho_le (x : ℤ) : rho f p x ≤ f := by
  have := Finset.card_filter_le (Finset.Icc 1 f) (fun j => c f p j ≤ x)
  simpa [rho] using this

lemma le_rho (h : Primes f p) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ f) (x : ℤ) : i ≤ rho f p x ↔ c f p i ≤ x := by
  constructor
  · intro hi
    by_contra hc
    have : (Finset.Icc 1 f).filter (fun j => c f p j ≤ x) ⊆ Finset.Icc 1 (i - 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨hj.1.1, ?_⟩
      by_contra hh
      have := c_mono h h1 (show i ≤ j by omega) hj.1.2
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    unfold rho at hi; omega
  · intro hc
    have : Finset.Icc 1 i ⊆ (Finset.Icc 1 f).filter (fun j => c f p j ≤ x) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨hj.1, by omega⟩, (c_mono h hj.1 hj.2 h2).trans hc⟩
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    unfold rho; omega

lemma rho_mono {x y : ℤ} (hxy : x ≤ y) : rho f p x ≤ rho f p y :=
  Finset.card_le_card fun _ hj => by
    simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans hxy⟩

/-- Columns whose rows differ by `t ≥ 2` steps are far apart. -/
lemma far (h : Primes f p) {x y : ℤ} (hr : rho f p x < rho f p y) :
    28 * (f : ℤ) * ((rho f p y : ℤ) - rho f p x - 1) < y - x := by
  have hy := (le_rho h (by omega) (rho_le y) y).1 le_rfl
  have hx : x < c f p (rho f p x + 1) := by
    by_contra hh
    have := (le_rho h (i := rho f p x + 1) (by omega) (by have := rho_le (f := f) (p := p) y; omega) x).2 (by omega)
    omega
  have := c_gap h (i := rho f p x + 1) (j := rho f p y) (by omega) (by omega) (rho_le y)
  push_cast at this
  have e : (rho f p y : ℤ) - rho f p x - 1 = (rho f p y : ℤ) - (rho f p x + 1) := by ring
  rw [e]; omega

/-- Numeric facts about the first and the last step. -/
lemma c_one (h : Primes f p) : 2 * c f p 1 = p 1 ^ 2 - 4 * (f : ℤ) ^ 2 - 1 := by
  rw [two_c h le_rfl h.pos]; push_cast; ring

lemma pf_lt (h : Primes f p) : p f ^ 2 < 3 * c f p 1 := by
  have := c_one h; have := h.close; linarith

lemma c_f (h : Primes f p) : 2 * c f p f ≤ p f ^ 2 := by
  rw [two_c h h.pos le_rfl]
  have := h.big; have := p_mono h le_rfl h.pos le_rfl
  have : (1 : ℤ) ≤ f := by exact_mod_cast h.pos
  nlinarith

/-! ### Case 1: no point in column 0 -/

lemma run_aux (h : Primes f p) {x u v : ℤ} (hlt : |u - x| < |v - x|)
    (hd : (u - x) ^ 2 + 4 * ((rho f p u : ℤ) - rho f p x) ^ 2 = (v - x) ^ 2 + 4 * ((rho f p v : ℤ) - rho f p x) ^ 2) :
    False := by
  have hf : (1 : ℤ) ≤ f := by exact_mod_cast h.pos
  have hsq : |u - x| ^ 2 + 4 * ((rho f p u : ℤ) - rho f p x) ^ 2 = |v - x| ^ 2 + 4 * ((rho f p v : ℤ) - rho f p x) ^ 2 := by
    rw [sq_abs, sq_abs]; exact hd
  have ha := abs_nonneg (u - x)
  have hu := rho_le (f := f) (p := p) u
  have hx := rho_le (f := f) (p := p) x
  have hv2 := sq_nonneg ((rho f p v : ℤ) - rho f p x)
  -- `t` is the difference of the rows of `u` and `x`
  obtain ⟨t, ht0, htf, ht2, hfar⟩ : ∃ t : ℤ, 0 ≤ t ∧ t ≤ f ∧ ((rho f p u : ℤ) - rho f p x) ^ 2 = t ^ 2 ∧
      (1 ≤ t → 28 * (f : ℤ) * (t - 1) < |u - x| ∧ 1 ≤ |u - x|) := by
    rcases Nat.lt_trichotomy (rho f p u) (rho f p x) with hh | hh | hh
    · refine ⟨(rho f p x : ℤ) - rho f p u, by omega, by omega, by ring, fun _ => ?_⟩
      have a := far h hh
      have b : u < x := by by_contra hc; have := rho_mono (f := f) (p := p) (show x ≤ u by omega); omega
      rw [abs_of_neg (by omega)]
      exact ⟨by linarith, by omega⟩
    · exact ⟨0, le_rfl, by omega, by rw [hh]; ring, fun hc => by omega⟩
    · refine ⟨(rho f p u : ℤ) - rho f p x, by omega, by omega, rfl, fun _ => ?_⟩
      have a := far h hh
      have b : x < u := by by_contra hc; have := rho_mono (f := f) (p := p) (show u ≤ x by omega); omega
      rw [abs_of_pos (by omega)]
      exact ⟨by linarith, by omega⟩
  rw [ht2] at hsq
  generalize |u - x| = a at *
  generalize |v - x| = b at *
  generalize ((rho f p v : ℤ) - rho f p x) ^ 2 = w at *
  have hab : a ^ 2 + 2 * a + 1 ≤ b ^ 2 := by nlinarith
  rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | h2
  · nlinarith
  · obtain ⟨-, a1⟩ := hfar le_rfl
    have hb : b = a + 1 ∨ a + 2 ≤ b := by omega
    rcases hb with rfl | hb
    · have : 2 * a + 1 = 4 - 4 * w := by linarith
      omega
    · nlinarith
  · obtain ⟨a2, a1⟩ := hfar (by omega)
    nlinarith [mul_nonneg (show 0 ≤ (f : ℤ) - t by omega) (show 0 ≤ t - 1 by omega), mul_nonneg ht0 (show 0 ≤ t - 2 by omega)]

lemma run_apex (h : Primes f p) {x u v : ℤ}
    (hc : cross (x, -2 * (rho f p x : ℤ)) (u, -2 * (rho f p u : ℤ)) (v, -2 * (rho f p v : ℤ)) ≠ 0)
    (hd : d2 (x, -2 * (rho f p x : ℤ)) (u, -2 * (rho f p u : ℤ)) = d2 (x, -2 * (rho f p x : ℤ)) (v, -2 * (rho f p v : ℤ))) :
    False := by
  simp only [d2] at hd
  have hd' : (u - x) ^ 2 + 4 * ((rho f p u : ℤ) - rho f p x) ^ 2 = (v - x) ^ 2 + 4 * ((rho f p v : ℤ) - rho f p x) ^ 2 := by
    linear_combination hd
  rcases lt_trichotomy |u - x| |v - x| with hh | hh | hh
  · exact run_aux h hh hd'
  · rcases abs_eq_abs.1 hh with e | e
    · obtain rfl : u = v := by omega
      apply hc; simp only [cross]; ring
    · have e2 : (v - x) ^ 2 = (u - x) ^ 2 := by rw [e]; ring
      have e3 : ((rho f p u : ℤ) - rho f p x) ^ 2 = ((rho f p v : ℤ) - rho f p x) ^ 2 := by linarith
      have e4 : (rho f p u : ℤ) - rho f p x = -((rho f p v : ℤ) - rho f p x) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 e3 with e4 | e4
        · rcases le_total u x with hu | hu
          · have := rho_mono (f := f) (p := p) hu
            have := rho_mono (f := f) (p := p) (show x ≤ v by omega)
            omega
          · have := rho_mono (f := f) (p := p) hu
            have := rho_mono (f := f) (p := p) (show v ≤ x by omega)
            omega
        · exact e4
      apply hc; simp only [cross]
      linear_combination (-2) * ((rho f p v : ℤ) - rho f p x) * e + 2 * (v - x) * e4
  · exact run_aux h hh hd'.symm

/-! ### Cases 2 and 3: apex in column 0 -/

lemma pi_bounds (h : Primes f p) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ f) : p 1 ≤ p i ∧ p i ≤ p f :=
  ⟨p_mono h le_rfl h1 h2, p_mono h h1 h2 le_rfl⟩

lemma zero_apex_one (h : Primes f p) {a b : ℕ} (a1 : 1 ≤ a) (a2 : a ≤ f) (b1 : 1 ≤ b) (b2 : b ≤ f) {x r : ℤ}
    (r0 : 0 ≤ r) (r1 : r ≤ f) (hd : x ^ 2 + (p a - 2 * r) ^ 2 = (p a - p b) ^ 2) : False := by
  obtain ⟨u1, u2⟩ := pi_bounds h a1 a2
  obtain ⟨v1, v2⟩ := pi_bounds h b1 b2
  have hf : (1 : ℤ) ≤ f := by exact_mod_cast h.pos
  have big := h.big
  have cl := h.close
  have k : p f < 2 * p 1 - 2 * f := by
    by_contra hh
    have : (2 * p 1 - 2 * (f : ℤ)) ^ 2 ≤ p f ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
    nlinarith
  have : (p a - p b) ^ 2 < (p a - 2 * r) ^ 2 := by
    apply sq_lt_sq'
    · omega
    · omega
  nlinarith [sq_nonneg x]

lemma zero_apex_two (h : Primes f p) {a : ℕ} (a1 : 1 ≤ a) (a2 : a ≤ f) {x y : ℤ} (hx : 1 ≤ x) (hxy : x < y)
    (hd : x ^ 2 + (p a - 2 * rho f p x) ^ 2 = y ^ 2 + (p a - 2 * rho f p y) ^ 2) : False := by
  obtain ⟨u1, u2⟩ := pi_bounds h a1 a2
  have hf : (1 : ℤ) ≤ f := by exact_mod_cast h.pos
  have big := h.big
  have m := rho_mono (f := f) (p := p) hxy.le
  have rx := rho_le (f := f) (p := p) x
  have ry := rho_le (f := f) (p := p) y
  have hlt : rho f p x < rho f p y := by
    rcases m.lt_or_eq with hh | hh
    · exact hh
    · rw [hh] at hd; nlinarith
  have c1 : c f p 1 ≤ y := (le_rho h le_rfl h.pos y).1 (by omega)
  have q := pf_lt h
  have e : y ^ 2 - x ^ 2 = 4 * ((rho f p y : ℤ) - rho f p x) * (p a - rho f p x - rho f p y) := by linear_combination -hd
  have k1 : ((rho f p y : ℤ) - rho f p x) * (p a - rho f p x - rho f p y) ≤ f * p f := by
    apply mul_le_mul <;> omega
  have k2 : y ≤ y ^ 2 - x ^ 2 := by nlinarith
  have k3 : 16 * (f : ℤ) * p f ≤ p f * p f := mul_le_mul_of_nonneg_right (by omega) (by omega)
  nlinarith

/-! ### Case 4: apex in the run, one other point in column 0 -/

lemma key (h : Primes f p) {a : ℕ} (a1 : 1 ≤ a) (a2 : a ≤ f) {x y : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd : x ^ 2 + (p a - 2 * rho f p x) ^ 2 = (y - x) ^ 2 + 4 * ((rho f p y : ℤ) - rho f p x) ^ 2) : False := by
  obtain ⟨u1, u2⟩ := pi_bounds h a1 a2
  have hf : (1 : ℤ) ≤ f := by exact_mod_cast h.pos
  have big := h.big
  have rx := rho_le (f := f) (p := p) x
  have ry := rho_le (f := f) (p := p) y
  have q := pf_lt h
  have hc1 := c_one h
  have odd := h.odd a a1 a2
  obtain ⟨i, hi⟩ : ∃ i, rho f p x = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, rho f p y = j := ⟨_, rfl⟩
  rw [hi] at hd rx; rw [hj] at hd ry
  have hF : y * (y - 2 * x) = (p a - 2 * i) ^ 2 - 4 * ((j : ℤ) - i) ^ 2 := by linear_combination -hd
  have hFpos : 0 < (p a - 2 * i) ^ 2 - 4 * ((j : ℤ) - i) ^ 2 := by
    have : (2 * ((j : ℤ) - i)) ^ 2 < (p a - 2 * i) ^ 2 := sq_lt_sq' (by omega) (by omega)
    linarith
  have hFle : (p a - 2 * i) ^ 2 - 4 * ((j : ℤ) - i) ^ 2 ≤ p f ^ 2 := by
    have : (p a - 2 * i) ^ 2 ≤ p f ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
    nlinarith [sq_nonneg ((j : ℤ) - i)]
  obtain ⟨δ, hδ⟩ : ∃ δ, y - 2 * x = δ := ⟨_, rfl⟩
  rw [hδ] at hF
  have δpos : 0 < δ := by by_contra hh; nlinarith
  have hodd : δ % 2 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, p a = 2 * m + 1 := ⟨p a / 2, by omega⟩
    by_contra hh
    obtain ⟨n, hn⟩ : ∃ n, δ = 2 * n := ⟨δ / 2, by omega⟩
    rw [hm, hn] at hF
    have : 2 * (y * n - 2 * (m - i) ^ 2 - 2 * (m - i) + 2 * ((j : ℤ) - i) ^ 2) = 1 := by linear_combination hF
    omega
  have hij : i ≤ j := by rw [← hi, ← hj]; exact rho_mono (by omega)
  rcases Nat.eq_zero_or_pos j with j0 | j1
  · obtain rfl : i = 0 := by omega
    subst j0
    obtain ⟨r, hr, hpr⟩ := h.prime a a1 a2
    have e : y * δ = (r : ℤ) ^ 2 := by rw [hF, hpr]; push_cast; ring
    have hdvd : δ.toNat ∣ r ^ 2 := by
      have : (δ.toNat : ℤ) ∣ ((r ^ 2 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg δpos.le]; exact ⟨y, by push_cast; linarith⟩
      exact_mod_cast this
    obtain ⟨m, hm, hmr⟩ := (Nat.dvd_prime_pow hr).1 hdvd
    have hr0 : (0 : ℤ) < r := by exact_mod_cast hr.pos
    have hmr' : δ = (r : ℤ) ^ m := by rw [← Int.toNat_of_nonneg δpos.le, hmr]; push_cast; rfl
    have hδy : δ < y := by omega
    have hδ1 : δ = 1 := by
      interval_cases m
      · simpa using hmr'
      · have : y = r := by
          have : y * r = r * r := by rw [hmr', pow_one] at e; linarith
          exact mul_right_cancel₀ hr0.ne' this
        rw [hmr', pow_one] at hδy; omega
      · have : y = 1 := by
          have : y * (r : ℤ) ^ 2 = 1 * (r : ℤ) ^ 2 := by rw [hmr'] at e; linarith
          exact mul_right_cancel₀ (by positivity) this
        omega
    have : 1 ≤ rho f p x := (le_rho h le_rfl h.pos x).2 (by
      have : p 1 ^ 2 ≤ p a ^ 2 := pow_le_pow_left₀ (by omega) u1 2
      rw [hδ1] at e hδ; rw [hpr] at this; nlinarith)
    omega
  · have cy : c f p 1 ≤ y := (le_rho h le_rfl h.pos y).1 (by omega)
    have hδ1 : δ = 1 := by
      have : δ < 3 := by by_contra hh; nlinarith
      omega
    subst hδ1
    rcases Nat.eq_zero_or_pos i with i0 | i1
    · subst i0
      have : 1 ≤ rho f p x := (le_rho h le_rfl h.pos x).2 (by
        have : p 1 ^ 2 ≤ p a ^ 2 := pow_le_pow_left₀ (by omega) u1 2
        have : ((j : ℤ)) ^ 2 ≤ (f : ℤ) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
        push_cast at hF; nlinarith)
      omega
    · have cx : c f p 1 ≤ x := (le_rho h le_rfl h.pos x).1 (by omega)
      have cf := c_f h
      have hjf : f ≤ rho f p y := (le_rho h h.pos le_rfl y).2 (by nlinarith)
      obtain rfl : j = f := by omega
      have cix : c j p i ≤ x := (le_rho h i1 rx x).1 (by omega)
      have ci := two_c h i1 rx
      rcases Nat.lt_or_ge i a with hia | hia
      · have : i + 1 ≤ rho j p x := (le_rho h (by omega) (by omega) x).2 (by
          have t := two_c h (i := i + 1) (by omega) (by omega)
          have m := p_mono h (i := i + 1) (by omega) hia a2
          have m1 := p_mono h le_rfl (show 1 ≤ i + 1 by omega) (by omega)
          have : (p (i + 1) - 2 * i) ^ 2 ≤ (p a - 2 * i) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
          push_cast at t
          have e1 : (p (i + 1) - 2 * ((i : ℤ) + 1) + 2) ^ 2 = (p (i + 1) - 2 * i) ^ 2 := by ring
          have e2 : ((j : ℤ) - (i + 1) + 1) ^ 2 = ((j : ℤ) - i) ^ 2 := by ring
          rw [e1, e2] at t
          linarith)
        omega
      · have m := p_mono h a1 hia rx
        have m1 := p_mono h le_rfl i1 rx
        have : (p a - 2 * i) ^ 2 ≤ (p i - 2 * i) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
        nlinarith

/-! ### The set -/

/-- Points of the infinite set. -/
inductive Mem (f : ℕ) (p : ℕ → ℤ) : Pt → Prop
  | col (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ f) : Mem f p (0, -p i)
  | run (x : ℤ) (hx : 1 ≤ x) : Mem f p (x, -2 * (rho f p x : ℤ))

lemma mem_apex (h : Primes f p) {A B C : Pt} (hA : Mem f p A) (hB : Mem f p B) (hC : Mem f p C)
    (hc : cross A B C ≠ 0) (hd : d2 A B = d2 A C) : False := by
  have fz : (0 : ℤ) ≤ f := by positivity
  cases hA with
  | col a a1 a2 =>
    cases hB with
    | col b b1 b2 =>
      cases hC with
      | col d d1 d2 => apply hc; simp only [cross]; ring
      | run y hy =>
        simp only [d2] at hd
        have := rho_le (f := f) (p := p) y
        exact zero_apex_one h a1 a2 b1 b2 (x := y) (r := rho f p y) (by omega) (by omega) (by linear_combination -hd)
    | run x hx =>
      cases hC with
      | col d d1 d2 =>
        simp only [IsoStrip.d2] at hd
        have := rho_le (f := f) (p := p) x
        exact zero_apex_one h a1 a2 d1 d2 (x := x) (r := rho f p x) (by omega) (by omega) (by linear_combination hd)
      | run y hy =>
        simp only [d2] at hd
        rcases lt_trichotomy x y with hh | rfl | hh
        · exact zero_apex_two h a1 a2 hx hh (by linear_combination hd)
        · apply hc; simp only [cross]; ring
        · exact zero_apex_two h a1 a2 hy hh (by linear_combination -hd)
  | run x hx =>
    cases hB with
    | col b b1 b2 =>
      cases hC with
      | col d d1 d2 =>
        simp only [IsoStrip.d2] at hd
        have e : (p b - 2 * rho f p x) ^ 2 = (p d - 2 * rho f p x) ^ 2 := by linear_combination hd
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
        · apply hc
          have : p b = p d := by linarith
          simp only [cross]; rw [this]; ring
        · have := (pi_bounds h b1 b2).1
          have := (pi_bounds h d1 d2).1
          have := h.big
          have := rho_le (f := f) (p := p) x
          have := h.pos
          omega
      | run y hy =>
        simp only [d2] at hd
        exact key h b1 b2 hx hy (by linear_combination hd)
    | run u hu =>
      cases hC with
      | col d d1 d2 =>
        simp only [IsoStrip.d2] at hd
        exact key h d1 d2 hx hu (by linear_combination -hd)
      | run v hv => exact run_apex h hc hd

lemma mem_not_iso (h : Primes f p) {A B C : Pt} (hA : Mem f p A) (hB : Mem f p B) (hC : Mem f p C) :
    ¬ IsIso A B C := by
  rintro ⟨hc, hd | hd | hd⟩
  · exact mem_apex h hA hB hC hc hd
  · exact mem_apex h hB hA hC (fun h0 => hc (by simp only [cross] at h0 ⊢; linear_combination -h0)) hd
  · exact mem_apex h hC hA hB (fun h0 => hc (by simp only [cross] at h0 ⊢; linear_combination h0)) hd

/-- `T(n,k) ≥ n + f - 1` for `k = p f + 1`. -/
theorem growth (h : Primes f p) (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) (p f + 1) P) ∧ IsoFree (S : Set Pt) ∧ S.card + 1 = n + f := by
  classical
  have big := h.big
  have hpf := (pi_bounds h h.pos le_rfl).1
  have hf := h.pos
  let g₁ : ℕ → Pt := fun i => (1, p f - p i)
  let g₂ : ℕ → Pt := fun x => ((x : ℤ) + 1, p f - 2 * (rho f p x : ℤ))
  have i₁ : Set.InjOn g₁ (Finset.Icc 1 f : Finset ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    simp only [g₁, Prod.mk.injEq, true_and] at hij
    rcases Nat.lt_trichotomy i j with hh | hh | hh
    · have := h.gap i hi.1 (by omega); have := p_mono h (show 1 ≤ i + 1 by omega) hh hj.2; omega
    · exact hh
    · have := h.gap j hj.1 (by omega); have := p_mono h (show 1 ≤ j + 1 by omega) hh hi.2; omega
  have i₂ : Set.InjOn g₂ (Finset.Ico 1 n : Finset ℕ) := by
    intro i _ j _ hij
    simp only [g₂, Prod.mk.injEq] at hij; omega
  have mem : ∀ P ∈ (Finset.Icc 1 f).image g₁ ∪ (Finset.Ico 1 n).image g₂, Mem f p (P + (-1, -p f)) := by
    intro P hP
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico] at hP
    rcases hP with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
    · have : g₁ i + (-1, -p f) = (0, -p i) := by simp only [g₁, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring
      rw [this]; exact Mem.col i hi.1 hi.2
    · have : g₂ x + (-1, -p f) = ((x : ℤ), -2 * (rho f p x : ℤ)) := by
        simp only [g₂, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring
      rw [this]; exact Mem.run x (by omega)
  refine ⟨(Finset.Icc 1 f).image g₁ ∪ (Finset.Ico 1 n).image g₂, ?_, ?_, ?_⟩
  · intro P hP
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico] at hP
    rcases hP with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
    · have := pi_bounds h hi.1 hi.2
      simp only [g₁, InStrip]; omega
    · have := rho_le (f := f) (p := p) x
      simp only [g₂, InStrip]; omega
  · intro A hA B hB C hC hi
    exact mem_not_iso h (mem A hA) (mem B hB) (mem C hC) ((isIso_translate A B C (-1, -p f)).2 hi)
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn i₁, Finset.card_image_of_injOn i₂, Nat.card_Icc, Nat.card_Ico]
    · omega
    · rw [Finset.disjoint_left]
      intro P h1 h2
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico] at h1 h2
      obtain ⟨i, -, rfl⟩ := h1
      obtain ⟨x, hx, e⟩ := h2
      simp only [g₁, g₂, Prod.mk.injEq] at e; omega

end Growth
end IsoStrip
