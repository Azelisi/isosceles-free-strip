import IsoStrip.Four.EvenLoc

/-! # Four rows, even `n ≥ 14`: the listed words are extremal, and there are `2 n + 16` of them -/

namespace IsoStrip
namespace Four

/-- No isosceles triangle with columns near the apex at different distances. -/
def Loc (h r s h' a b : ℕ) : Prop := ∀ x u v y y1 y2 : ℕ, 1 ≤ x → x ≤ a + b + 2 → u ≤ x + 5 → x ≤ u + 5 →
  v ≤ x + 5 → x ≤ v + 5 → y < 4 → y1 < 4 → y2 < 4 → (wm h r s h' a b x).testBit y = true →
  (wm h r s h' a b u).testBit y1 = true → (wm h r s h' a b v).testBit y2 = true →
  sqd u x ≠ sqd v x → sqd u x + sqd y1 y ≠ sqd v x + sqd y2 y

lemma loc_of_K {h r s h' a b : ℕ} (hk : locK h r s h' a b = true) : Loc h r s h' a b := by
  intro x u v y y1 y2 hx1 hx2 hu1 hu2 hv1 hv2 hy hy1 hy2 b0 b1 b2 hne heq
  have eu : sqd (u + 5 - x) 5 = sqd u x := by
    unfold sqd; rw [show u + 5 - x - 5 + (5 - (u + 5 - x)) = u - x + (x - u) by omega]
  have ev : sqd (v + 5 - x) 5 = sqd v x := by
    unfold sqd; rw [show v + 5 - x - 5 + (5 - (v + 5 - x)) = v - x + (x - v) by omega]
  have hp := prs_spec ⟨u + 5 - x, by omega⟩ ⟨v + 5 - x, by omega⟩ ⟨y, hy⟩ ⟨y1, hy1⟩ ⟨y2, hy2⟩
    (by simpa only [eu, ev] using hne) (by simpa only [eu, ev] using heq)
  unfold locK at hk
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hk x (List.mem_range.2 (by omega))) _ hp
  dsimp only at h1
  rw [show x + (u + 5 - x) - 5 = u by omega, show x + (v + 5 - x) - 5 = v by omega, Bool.not_eq_true'] at h1
  have h2 : clash (wm h r s h' a b x) (wm h r s h' a b u) (wm h r s h' a b v) (u + 5 - x) (v + 5 - x) = true := by
    simp only [clash, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    exact ⟨y, hy, b0, y1, hy1, b1, y2, hy2, b2, by rw [eu, ev]; exact heq⟩
  rw [h1] at h2
  exact Bool.false_ne_true h2

lemma sqd_shift {u x : ℕ} (hu : 1 ≤ u) (hx : 1 ≤ x) : sqd (u - 1) (x - 1) = sqd u x := by
  unfold sqd; rw [show u - 1 - (x - 1) + (x - 1 - (u - 1)) = u - x + (x - u) by omega]

lemma loc_shrink_b {h r s h' a b : ℕ} (hb : 13 ≤ b) (hl : Loc h r s h' a (b - 1)) : Loc h r s h' a b := by
  intro x u v y y1 y2 hx1 hx2 hu1 hu2 hv1 hv2 hy hy1 hy2 b0 b1 b2 hne
  by_cases hc : x + 5 ≤ a + b
  · have key : ∀ t, t ≤ a + b → wm h r s h' a b t = wm h r s h' a (b - 1) t := by
      intro t ht; unfold wm; split_ifs <;> first | rfl | omega
    rw [key _ (by omega)] at b0 b1 b2
    exact hl x u v y y1 y2 hx1 (by omega) hu1 hu2 hv1 hv2 hy hy1 hy2 b0 b1 b2 hne
  · have key : ∀ t, a + 3 ≤ t → wm h r s h' a b t = wm h r s h' a (b - 1) (t - 1) := by
      intro t ht; unfold wm; split_ifs <;> first | rfl | omega
    rw [key _ (by omega)] at b0 b1 b2
    have := hl (x - 1) (u - 1) (v - 1) y y1 y2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hy hy1 hy2 b0 b1 b2
    rw [sqd_shift (by omega) hx1, sqd_shift (by omega) hx1] at this
    exact this hne

lemma loc_shrink_a {h r s h' a b : ℕ} (ha : 13 ≤ a) (hl : Loc h r s h' (a - 1) b) : Loc h r s h' a b := by
  intro x u v y y1 y2 hx1 hx2 hu1 hu2 hv1 hv2 hy hy1 hy2 b0 b1 b2 hne
  by_cases hc : x ≤ 7
  · have key : ∀ t, t ≤ 12 → wm h r s h' a b t = wm h r s h' (a - 1) b t := by
      intro t ht; unfold wm; split_ifs <;> first | rfl | omega
    rw [key _ (by omega)] at b0 b1 b2
    exact hl x u v y y1 y2 hx1 (by omega) hu1 hu2 hv1 hv2 hy hy1 hy2 b0 b1 b2 hne
  · have key : ∀ t, 3 ≤ t → wm h r s h' a b t = wm h r s h' (a - 1) b (t - 1) := by
      intro t ht; unfold wm; split_ifs <;> first | rfl | omega
    rw [key _ (by omega)] at b0 b1 b2
    have := hl (x - 1) (u - 1) (v - 1) y y1 y2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hy hy1 hy2 b0 b1 b2
    rw [sqd_shift (by omega) hx1, sqd_shift (by omega) hx1] at this
    exact this hne

attribute [local irreducible] locK in
lemma loc_one {h r h' : ℕ} (hm : (h, r, h') ∈ oneRun) (b : ℕ) (hb : 12 ≤ b) : Loc h r r h' 0 b := by
  have h12 : locK h r r h' 0 12 = true := by
    have h0 := one_ok
    rw [List.all_eq_true] at h0
    exact h0 (h, r, h') hm
  induction b, hb using Nat.le_induction with
  | base => exact loc_of_K h12
  | succ b hb ih => exact loc_shrink_b (by omega) (by simpa using ih)

set_option maxHeartbeats 1000000 in
lemma loc_two {h r s h' : ℕ} (N : ℕ) : ∀ a b, a + b = N → 12 ≤ a + b → twoRun h r s h' a b = true →
    Loc h r s h' a b := by
  induction N with
  | zero => intro a b h1 h2; omega
  | succ N ih =>
    intro a b h1 h2 ht
    have hs := twoRun_spec ht
    by_cases ha : 13 ≤ a
    · exact loc_shrink_a ha (ih _ _ (by omega) (by omega) (twoRun_mono (by omega) (by omega) ht))
    by_cases hb : 13 ≤ b
    · exact loc_shrink_b hb (ih _ _ (by omega) (by omega) (twoRun_mono (by omega) (by omega) ht))
    refine loc_of_K ?_
    rcases hs with ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, -⟩ |
        ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, -⟩
    · exact of_twoK two1 (by omega) (by omega) (by omega) (by omega) h2 ht
    · exact of_twoK two2 (by omega) (by omega) (by omega) (by omega) h2 ht
    · exact of_twoK two3 (by omega) (by omega) (by omega) (by omega) h2 ht
    · exact of_twoK two4 (by omega) (by omega) (by omega) (by omega) h2 ht
    · rcases Nat.lt_or_ge a 9 with h9 | h9
      · exact of_twoK two5 (by omega) h9 (by omega) (by omega) h2 ht
      · exact of_twoK two6 h9 (by omega) (by omega) (by omega) h2 ht
    · rcases Nat.lt_or_ge a 9 with h9 | h9
      · exact of_twoK two7 (by omega) h9 (by omega) (by omega) h2 ht
      · exact of_twoK two8 h9 (by omega) (by omega) (by omega) h2 ht

/-- The properties of the four columns that exclude the remaining triangles. -/
def okM (h r s h' : ℕ) : Bool :=
  decide (h < 16) && decide (r < 16) && decide (s < 16) && decide (h' < 16) &&
  popK h == 2 && popK h' == 2 && popK r == 1 && popK s == 1 && (h &&& r == 0) && (h &&& s == 0) &&
  (h' &&& r == 0) && (h' &&& s == 0) && (r == s || r &&& s == 0) &&
  (List.range 2).all fun y => [h, r, s, h'].all fun m => !(m.testBit y && m.testBit (y + 2))

theorem one_okM : (oneRun.all fun t => okM t.1 t.2.1 t.2.1 t.2.2) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma okM_spec {n h r s h' a : ℕ} (hn : 14 ≤ n) (hd : (h, r, s, h', a) ∈ codes n) : okM h r s h' = true := by
  rcases codes_spec hn hd with ⟨rfl, -, hm⟩ | ⟨-, ht⟩
  · exact List.all_eq_true.1 one_okM _ hm
  · rcases twoRun_spec ht with ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, -⟩ |
        ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, -⟩ <;> decide +kernel

lemma and_bits : ∀ m m' : Fin 16, m.1 &&& m'.1 = 0 → ∀ y : Fin 4, m.1.testBit y = true → m'.1.testBit y = true → False := by
  decide +kernel

lemma single_bits : ∀ m : Fin 16, popK m = 1 → ∀ y y' : Fin 4, m.1.testBit y = true → m.1.testBit y' = true → y = y' := by
  decide +kernel

lemma wm_cases {h r s h' a b x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ a + b + 2) :
    (x = 1 ∧ wm h r s h' a b x = h) ∨ (2 ≤ x ∧ x ≤ a + 1 ∧ wm h r s h' a b x = r) ∨
    (a + 2 ≤ x ∧ x ≤ a + b + 1 ∧ 2 ≤ x ∧ wm h r s h' a b x = s) ∨ (x = a + b + 2 ∧ wm h r s h' a b x = h') := by
  unfold wm
  split_ifs with c0 c1 c2 c3 c4
  · omega
  · exact Or.inl ⟨c1, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, c2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, c3, by omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c4, rfl⟩))
  · omega

lemma wm_r {h r s h' a b x : ℕ} (h1 : 2 ≤ x) (h2 : x ≤ a + 1) : wm h r s h' a b x = r := by
  unfold wm; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

lemma wm_s {h r s h' a b x : ℕ} (h0 : 2 ≤ x) (h1 : a + 2 ≤ x) (h2 : x ≤ a + b + 1) : wm h r s h' a b x = s := by
  unfold wm; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

lemma wm_last {h r s h' a b x : ℕ} (h1 : x = a + b + 2) : wm h r s h' a b x = h' := by
  unfold wm; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

/-- No common row of two columns with another row in the middle column. -/
lemma alpha_free {h r s h' a b p q z : ℕ} (hok : okM h r s h' = true) (hpar : (a + b) % 2 = 0)
    (hp : 1 ≤ p) (hq : q ≤ a + b + 2) (hpq : p < q) (hz : p + q = 2 * z) {y y' : ℕ} (hy : y < 4) (hy' : y' < 4)
    (h1 : (wm h r s h' a b p).testBit y = true) (h2 : (wm h r s h' a b q).testBit y = true)
    (h3 : (wm h r s h' a b z).testBit y' = true) : y' = y := by
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bh, br⟩, bs⟩, bh'⟩, -⟩, -⟩, pr⟩, ps⟩, hr⟩, hs⟩, hr'⟩, hs'⟩, rs⟩, -⟩ := hok
  have A := fun (m m' : ℕ) (hm : m < 16) (hm' : m' < 16) (h0 : m &&& m' = 0) (a1 : m.testBit y = true)
    (a2 : m'.testBit y = true) => and_bits ⟨m, hm⟩ ⟨m', hm'⟩ h0 ⟨y, hy⟩ a1 a2
  have B := fun (m : ℕ) (hm : m < 16) (h0 : popK m = 1) (a1 : m.testBit y' = true) (a2 : m.testBit y = true) =>
    congrArg Fin.val (single_bits ⟨m, hm⟩ h0 ⟨y', hy'⟩ ⟨y, hy⟩ a1 a2)
  rcases wm_cases (h := h) (r := r) (s := s) (h' := h') (a := a) (b := b) (x := p) hp (by omega) with
    ⟨e1, w1⟩ | ⟨e1, e1', w1⟩ | ⟨e1, e1', e1'', w1⟩ | ⟨e1, w1⟩ <;>
  rcases wm_cases (h := h) (r := r) (s := s) (h' := h') (a := a) (b := b) (x := q) (by omega) hq with
    ⟨e2, w2⟩ | ⟨e2, e2', w2⟩ | ⟨e2, e2', e2'', w2⟩ | ⟨e2, w2⟩ <;>
  rw [w1] at h1 <;> rw [w2] at h2 <;> first
    | omega
    | exact (A h r bh br hr h1 h2).elim
    | exact (A h s bh bs hs h1 h2).elim
    | exact (A h' r bh' br hr' h2 h1).elim
    | exact (A h' s bh' bs hs' h2 h1).elim
    | skip
  · rcases wm_cases (h := h) (r := r) (s := s) (h' := h') (a := a) (b := b) (x := z) (by omega) (by omega) with
      ⟨e3, w3⟩ | ⟨e3, e3', w3⟩ | ⟨e3, e3', e3'', w3⟩ | ⟨e3, w3⟩ <;> first | omega | skip
    rw [w3] at h3; exact B r br pr h3 h1
  · rcases rs with rs | rs
    · rcases wm_cases (h := h) (r := r) (s := s) (h' := h') (a := a) (b := b) (x := z) (by omega) (by omega) with
        ⟨e3, w3⟩ | ⟨e3, e3', w3⟩ | ⟨e3, e3', e3'', w3⟩ | ⟨e3, w3⟩ <;> first | omega | skip
      · rw [w3] at h3; exact B r br pr h3 h1
      · rw [w3, ← rs] at h3; exact B r br pr h3 h1
    · exact (A r s br bs rs h1 h2).elim
  · rcases wm_cases (h := h) (r := r) (s := s) (h' := h') (a := a) (b := b) (x := z) (by omega) (by omega) with
      ⟨e3, w3⟩ | ⟨e3, e3', w3⟩ | ⟨e3, e3', e3'', w3⟩ | ⟨e3, w3⟩ <;> first | omega | skip
    rw [w3] at h3; exact B s bs ps h3 h1

lemma gap_free {h r s h' a b x y : ℕ} (hok : okM h r s h' = true) (hy : y < 2)
    (h1 : (wm h r s h' a b x).testBit y = true) (h2 : (wm h r s h' a b x).testBit (y + 2) = true) : False := by
  simp only [okM, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hok
  have := hok.2 y hy
  have h0 : wm h r s h' a b x = 0 ∨ wm h r s h' a b x ∈ [h, r, s, h'] := by
    unfold wm; split_ifs <;> simp
  rcases h0 with h0 | h0
  · rw [h0] at h1; simp at h1
  · have := this _ h0
    rw [h1, h2] at this
    simp at this

lemma dist_le {p q : ℕ} {y y1 y2 : ℕ} (hy : y < 4) (hy1 : y1 < 4) (hy2 : y2 < 4) (hpq : p ≠ q)
    (h : p * p + sqd y1 y = q * q + sqd y2 y) : p ≤ 5 ∧ q ≤ 5 := by
  have b : ∀ y y1 : Fin 4, sqd y1 y ≤ 9 := by decide
  have b1 := b ⟨y, hy⟩ ⟨y1, hy1⟩
  have b2 := b ⟨y, hy⟩ ⟨y2, hy2⟩
  dsimp only at b1 b2
  rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    constructor <;> nlinarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    constructor <;> nlinarith

/-- The point set of a word. -/
def wset (n : ℕ) (d : Code) : Finset Pt :=
  (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (0 : ℤ) 3).filter fun P => (wd n d P.1.toNat).testBit P.2.toNat = true

lemma mem_wset {n : ℕ} {d : Code} {P : Pt} : P ∈ wset n d ↔
    ∃ x y : ℕ, P = ((x : ℤ), (y : ℤ)) ∧ 1 ≤ x ∧ x ≤ n ∧ y < 4 ∧ (wd n d x).testBit y = true := by
  simp only [wset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨P.1.toNat, P.2.toNat, Prod.ext (by simp; omega) (by simp; omega), by omega, by omega, by omega, h5⟩
  · rintro ⟨x, y, rfl, h1, h2, h3, h4⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> first | (dsimp only; omega) | simpa using h4

lemma wset_strip (n : ℕ) (d : Code) : ∀ P ∈ wset n d, InStrip (n : ℤ) 4 P := by
  intro P hP
  obtain ⟨x, y, rfl, h1, h2, h3, -⟩ := mem_wset.1 hP
  simp only [InStrip]; omega

lemma wset_free {n : ℕ} (hn : 14 ≤ n) (he : n % 2 = 0) {d : Code} (hd : d ∈ codes n) :
    IsoFree (wset n d : Set Pt) := by
  obtain ⟨h, r, s, h', a⟩ := d
  have hok := okM_spec hn hd
  have hsp := codes_spec hn hd
  have ha : a + 5 ≤ n := by rcases hsp with h | h <;> omega
  obtain ⟨b, hb⟩ : ∃ b, b = n - 2 - a := ⟨_, rfl⟩
  have hloc : Loc h r s h' a b := by
    rcases hsp with ⟨rfl, rfl, hm⟩ | ⟨-, ht⟩
    · exact loc_one hm b (by omega)
    · rw [← hb] at ht; exact loc_two _ a b rfl (by omega) ht
  have hw : ∀ x, wd n (h, r, s, h', a) x = wm h r s h' a b x := by intro x; rw [hb]; rfl
  have apex : ∀ A ∈ wset n (h, r, s, h', a), ∀ B ∈ wset n (h, r, s, h', a), ∀ C ∈ wset n (h, r, s, h', a),
      cross A B C ≠ 0 → d2 A B = d2 A C → False := by
    intro A hA B hB C hC hcr hdd
    obtain ⟨x, y, rfl, hx1, hx2, hy, b0⟩ := mem_wset.1 hA
    obtain ⟨u, y1, rfl, hu1, hu2, hy1, b1⟩ := mem_wset.1 hB
    obtain ⟨v, y2, rfl, hv1, hv2, hy2, b2⟩ := mem_wset.1 hC
    rw [hw] at b0 b1 b2
    have hnat : sqd u x + sqd y1 y = sqd v x + sqd y2 y := by
      have : ((sqd u x + sqd y1 y : ℕ) : ℤ) = ((sqd v x + sqd y2 y : ℕ) : ℤ) := by
        push_cast [sqd_eq]; simp only [d2] at hdd; linarith
      exact_mod_cast this
    by_cases hne : sqd u x = sqd v x
    · have hyy : sqd y1 y = sqd y2 y := by omega
      have huv : u = v ∨ u + v = 2 * x := by
        have : ((u : ℤ) - x) ^ 2 = ((v : ℤ) - x) ^ 2 := by rw [← sqd_eq, ← sqd_eq, hne]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
        · left; omega
        · right; omega
      have hy12 : y1 = y2 ∨ y1 + y2 = 2 * y := by
        have : ((y1 : ℤ) - y) ^ 2 = ((y2 : ℤ) - y) ^ 2 := by rw [← sqd_eq, ← sqd_eq, hyy]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
        · left; omega
        · right; omega
      simp only [cross] at hcr
      rcases huv with rfl | huv
      · rcases hy12 with rfl | hy12
        · exact hcr (by ring)
        · rcases Nat.lt_trichotomy y1 y2 with hl | rfl | hl
          · obtain rfl : y2 = y1 + 2 := by omega
            exact gap_free hok (by omega) b1 b2
          · exact hcr (by ring)
          · obtain rfl : y1 = y2 + 2 := by omega
            exact gap_free hok (by omega) b2 b1
      · rcases hy12 with rfl | hy12
        · rcases Nat.lt_trichotomy u v with hl | rfl | hl
          · have := alpha_free hok (by omega) hu1 (by omega) hl huv hy1 hy b1 b2 b0
            exact hcr (by rw [this]; ring)
          · exact hcr (by ring)
          · have := alpha_free hok (by omega) hv1 (by omega) hl (by omega) hy1 hy b2 b1 b0
            exact hcr (by rw [this]; ring)
        · refine hcr ?_
          have e1 : (v : ℤ) = 2 * x - u := by omega
          have e2 : (y2 : ℤ) = 2 * y - y1 := by omega
          rw [e1, e2]; ring
    · have hd5 := dist_le (p := u - x + (x - u)) (q := v - x + (x - v)) hy hy1 hy2
        (fun h => hne (by unfold sqd; rw [h])) hnat
      exact hloc x u v y y1 y2 hx1 (by omega) (by omega) (by omega) (by omega) (by omega) hy hy1 hy2 b0 b1 b2 hne hnat
  intro A hA B hB C hC hi
  rcases hi with ⟨hc, h1 | h1 | h1⟩
  · exact apex A hA B hB C hC hc h1
  · exact apex B hB C hC A hA (by rwa [cross_rotate]) h1.symm
  · exact apex C hC A hA B hB (by rwa [← cross_rotate]) h1

lemma colMask_wset {n : ℕ} (hn : 14 ≤ n) {d : Code} (hd : d ∈ codes n) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    colMask (wset n d) x = wd n d x := by
  have hlt : wd n d x < 16 := by
    obtain ⟨h, r, s, h', a⟩ := d
    have hok := okM_spec hn hd
    simp only [okM, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [wd, wm]
    split_ifs <;> omega
  have ext16 : ∀ m m' : Fin 16, (∀ y : Fin 4, m.1.testBit y = m'.1.testBit y) → m = m' := by decide +kernel
  refine congrArg Fin.val (ext16 ⟨_, colMask_lt _ _⟩ ⟨_, hlt⟩ fun y => ?_)
  show (colMask (wset n d) x).testBit y.1 = (wd n d x).testBit y.1
  rw [Bool.eq_iff_iff, testBit_colMask _ _ y.2, mem_wset]
  constructor
  · rintro ⟨x', y', e, -, -, -, h⟩
    simp only [Prod.mk.injEq, Nat.cast_inj] at e
    rw [e.1, e.2]; exact h
  · intro h; exact ⟨x, y, rfl, h1, h2, y.2, h⟩

lemma wset_card {n : ℕ} (hn : 14 ≤ n) {d : Code} (hd : d ∈ codes n) : (wset n d).card = n + 2 := by
  rw [card_eq_sum _ (wset_strip n d)]
  have e : ∀ i ∈ Finset.range n, pop (colMask (wset n d) ((i : ℤ) + 1)) = popK (wd n d (i + 1)) := by
    intro i hi
    have := colMask_wset hn hd (x := i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)
    push_cast at this
    rw [this, popK_eq]
  rw [Finset.sum_congr rfl e]
  obtain ⟨h, r, s, h', a⟩ := d
  have hok := okM_spec hn hd
  have ha : a + 5 ≤ n := by rcases codes_spec hn hd with h | h <;> omega
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, p1⟩, p2⟩, p3⟩, p4⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ i ∈ Finset.range m, popK (wd (m + 2) (h, r, s, h', a) (i + 1 + 1)) = 1 := by
    intro i hi
    have := Finset.mem_range.1 hi
    show popK (wm h r s h' a (m + 2 - 2 - a) (i + 1 + 1)) = 1
    by_cases hia : i + 1 + 1 ≤ a + 1
    · rw [wm_r (by omega) hia]; exact p3
    · rw [wm_s (by omega) (by omega) (by omega)]; exact p4
  rw [Finset.sum_congr rfl hmid]
  have hfirst : popK (wd (m + 2) (h, r, s, h', a) (0 + 1)) = 2 := by simpa [wd, wm] using p1
  have hlast : popK (wd (m + 2) (h, r, s, h', a) (m + 1 + 1)) = 2 := by
    show popK (wm h r s h' a (m + 2 - 2 - a) (m + 1 + 1)) = 2
    rw [wm_last (by omega)]; exact p2
  rw [hfirst, hlast]; simp

lemma wset_inj {n : ℕ} (hn : 14 ≤ n) {d d' : Code} (hd : d ∈ codes n) (hd' : d' ∈ codes n)
    (hw : wset n d = wset n d') : d = d' := by
  have e : ∀ x, 1 ≤ x → x ≤ n → wd n d x = wd n d' x := by
    intro x h1 h2; rw [← colMask_wset hn hd h1 h2, ← colMask_wset hn hd' h1 h2, hw]
  obtain ⟨h, r, s, k, a⟩ := d
  obtain ⟨h1, r1, s1, k1, a1⟩ := d'
  have s1' : (r = s ∧ a = 0) ∨ (r ≠ s ∧ 3 ≤ a ∧ a + 5 ≤ n) := by
    rcases codes_spec hn hd with ⟨h, h0, -⟩ | ⟨h, h0⟩
    · exact Or.inl ⟨h, h0⟩
    · have := twoRun_spec h0; exact Or.inr (by omega)
  have s2' : (r1 = s1 ∧ a1 = 0) ∨ (r1 ≠ s1 ∧ 3 ≤ a1 ∧ a1 + 5 ≤ n) := by
    rcases codes_spec hn hd' with ⟨h, h0, -⟩ | ⟨h, h0⟩
    · exact Or.inl ⟨h, h0⟩
    · have := twoRun_spec h0; exact Or.inr (by omega)
  have e' : ∀ x, 1 ≤ x → x ≤ n → wm h r s k a (n - 2 - a) x = wm h1 r1 s1 k1 a1 (n - 2 - a1) x := e
  have h1e : h = h1 := e' 1 le_rfl (by omega)
  have h4e : k = k1 := by
    have := e' n (by omega) le_rfl
    rwa [wm_last (by omega), wm_last (by omega)] at this
  have h3e : s = s1 := by
    have := e' (n - 1) (by omega) (by omega)
    rwa [wm_s (by omega) (by omega) (by omega), wm_s (by omega) (by omega) (by omega)] at this
  have h2e : r = r1 := by
    have h2 := e' 2 (by omega) (by omega)
    rcases s1' with ⟨g, g0⟩ | ⟨g, g0, g0'⟩ <;> rcases s2' with ⟨f, f0⟩ | ⟨f, f0, f0'⟩
    · rw [g, f, h3e]
    · rw [wm_s (by omega) (by omega) (by omega), wm_r (by omega) (by omega)] at h2; rw [g, h2]
    · rw [wm_r (by omega) (by omega), wm_s (by omega) (by omega) (by omega)] at h2; rw [f, h2]
    · rwa [wm_r (by omega) (by omega), wm_r (by omega) (by omega)] at h2
  subst h1e h2e h3e h4e
  have : a = a1 := by
    rcases s1' with ⟨g, g0⟩ | ⟨g, g0, g0'⟩ <;> rcases s2' with ⟨f, f0⟩ | ⟨f, f0, f0'⟩
    · omega
    · exact absurd g f
    · exact absurd f g
    · rcases Nat.lt_trichotomy a a1 with hl | hl | hl
      · have := e' (a + 2) (by omega) (by omega)
        rw [wm_s (by omega) (by omega) (by omega), wm_r (by omega) (by omega)] at this
        exact absurd this.symm g
      · exact hl
      · have := e' (a1 + 2) (by omega) (by omega)
        rw [wm_r (by omega) (by omega), wm_s (by omega) (by omega) (by omega)] at this
        exact absurd this g
  rw [this]

lemma codes_nodup {n : ℕ} (hn : 14 ≤ n) : (codes n).Nodup := by
  have h0 : oneRun.Nodup := by decide
  have inj : ∀ (m : ℕ) (f : ℕ → Code), (∀ i < m, ∀ j < m, f i = f j → i = j) → ((List.range m).map f).Nodup :=
    fun m f hf => List.Nodup.map_on (fun i hi j hj => hf i (List.mem_range.1 hi) j (List.mem_range.1 hj)) List.nodup_range
  unfold codes
  refine List.Nodup.append (h0.map ?_) (List.Nodup.append (inj _ _ ?_) (List.Nodup.append (inj _ _ ?_)
    (List.Nodup.append (inj _ _ ?_) (List.Nodup.append (inj _ _ ?_) (List.Nodup.append (inj _ _ ?_) (inj _ _ ?_) ?_)
    ?_) ?_) ?_) ?_) ?_
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  all_goals first
    | (intro i hi j hj h; simp only [Prod.mk.injEq] at h; omega)
    | (intro d h1 h2
       simp only [List.mem_append, List.mem_map, List.mem_range, oneRun, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
       obtain ⟨k, hk, rfl⟩ := h1
       simp only [Prod.mk.injEq] at h2
       omega)

/-- For even `n ≥ 14` the sets of `n + 2` points are the sets of the `2 n + 16` listed words. -/
theorem extremal (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (S : Finset Pt) :
    ((∀ P ∈ S, InStrip (n : ℤ) 4 P) ∧ IsoFree (S : Set Pt) ∧ S.card = n + 2) ↔ ∃ d ∈ codes n, S = wset n d := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨d, hd, hx⟩ := classify hn he h1 h2 h3
    refine ⟨d, hd, Finset.ext fun P => ?_⟩
    rw [mem_wset]
    constructor
    · intro hP
      have hs := h1 P hP
      simp only [InStrip] at hs
      have eP : P = (((P.1.toNat : ℕ) : ℤ), ((P.2.toNat : ℕ) : ℤ)) := Prod.ext (by simp; omega) (by simp; omega)
      refine ⟨P.1.toNat, P.2.toNat, eP, by omega, by omega, by omega, ?_⟩
      rw [← hx _ (by omega) (by omega)]
      exact (testBit_colMask S _ (by omega)).2 (eP ▸ hP)
    · rintro ⟨x, y, rfl, a1, a2, a3, a4⟩
      rw [← hx x a1 a2] at a4
      exact (testBit_colMask S _ a3).1 a4
  · rintro ⟨d, hd, rfl⟩
    exact ⟨wset_strip n d, wset_free hn he hd, wset_card hn hd⟩

theorem extremal_card (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    {S : Finset Pt | (∀ P ∈ S, InStrip (n : ℤ) 4 P) ∧ IsoFree (S : Set Pt) ∧ S.card = n + 2}.ncard = 2 * n + 16 := by
  classical
  have : {S : Finset Pt | (∀ P ∈ S, InStrip (n : ℤ) 4 P) ∧ IsoFree (S : Set Pt) ∧ S.card = n + 2} =
      (((codes n).toFinset.image (wset n) : Finset (Finset Pt)) : Set (Finset Pt)) := by
    ext S
    simp only [Set.mem_setOf_eq, extremal n hn he S, Finset.coe_image, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    exact ⟨fun ⟨d, h1, h2⟩ => ⟨d, h1, h2.symm⟩, fun ⟨d, h1, h2⟩ => ⟨d, h1, h2.symm⟩⟩
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (codes_nodup hn),
    codes_length n (by omega)]
  intro d hd d' hd' h
  simp only [Finset.mem_coe, List.mem_toFinset] at hd hd'
  exact wset_inj hn hd hd' h

end Four
end IsoStrip
