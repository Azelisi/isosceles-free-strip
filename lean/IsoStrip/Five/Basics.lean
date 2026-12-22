import IsoStrip.Five.Sound

/-! # Five rows: counting, reflection and translation of columns -/

namespace IsoStrip
namespace Five

/-- The reflection of the columns `1, …, n`. -/
def rv (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun x => f (n + 1 - x)

lemma Good.mono {f : ℕ → ℕ} {m n : ℕ} (h : Good f n) (hm : m ≤ n) : Good f m :=
  ⟨h.lt, fun x₁ x₂ x₃ y₁ y₂ y₃ a a' b b' c c' => h.free x₁ x₂ x₃ y₁ y₂ y₃ a (by omega) b (by omega) c (by omega)⟩

lemma isIso_refl {a b c d e i : ℤ} (t : ℤ) (h : IsIso (a, b) (c, d) (e, i)) :
    IsIso (t - a, b) (t - c, d) (t - e, i) := by
  obtain ⟨h1, h2⟩ := h
  simp only [cross, d2] at h1 h2
  refine ⟨?_, ?_⟩
  · simp only [cross]; intro h; apply h1; linear_combination -h
  · simp only [d2]; ring_nf; ring_nf at h2; exact h2

lemma Good.rv {f : ℕ → ℕ} {n : ℕ} (h : Good f n) : Good (rv n f) n := by
  refine ⟨fun x => h.lt _, fun x₁ x₂ x₃ y₁ y₂ y₃ a a' b b' c c' h1 h2 h3 e1 e2 e3 hi => ?_⟩
  refine h.free _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3 e1 e2 e3 ?_
  have := isIso_refl ((n : ℤ) + 1) hi
  convert this using 2 <;> omega

lemma cnt_rv (f : ℕ → ℕ) (n : ℕ) : ∀ c ≤ n, cnt (rv n f) c + cnt f (n - c) = cnt f n := by
  intro c
  induction c with
  | zero => intro _; simp [cnt]
  | succ c ih =>
    intro hc
    have := ih (by omega)
    have h1 : cnt f (n - c) = cnt f (n - (c + 1)) + pop (f (n - c)) := by
      rw [show n - c = (n - (c + 1)) + 1 by omega]; rfl
    have h2 : cnt (rv n f) (c + 1) = cnt (rv n f) c + pop (f (n - c)) := by
      show _ + pop (f (n + 1 - (c + 1))) = _
      rw [show n + 1 - (c + 1) = n - c by omega]
    omega

lemma rv_rv {n : ℕ} (f : ℕ → ℕ) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) : rv n (rv n f) x = f x := by
  unfold rv; congr 1; omega

/-- The bound for `n` columns. -/
def Bd (n : ℕ) : Prop := ∀ f, Good f n → cnt f n ≤ n + g n

lemma g_ge {n : ℕ} (h : 22 ≤ n) : g n = 2 := by
  have : Nat.ble 22 n = true := Nat.ble_eq_true_of_le h
  unfold g; rw [this]; rfl

lemma cnt_low {f : ℕ → ℕ} {n : ℕ} (hf : Good f n) (hb : ∀ m < n, Bd m) (h : n + g n + 1 ≤ cnt f n) {c : ℕ}
    (h1 : 1 ≤ c) (h2 : c ≤ n) : c + g n + 1 ≤ cnt f c + g (n - c) := by
  have := cnt_rv f n (n - c) (by omega)
  rw [show n - (n - c) = c by omega] at this
  have := hb (n - c) (by omega) _ (hf.rv.mono (by omega))
  omega

/-- The restrictions of the profile up to column `p`. -/
def Zone (f : ℕ → ℕ) (p : ℕ) : Prop := ∀ c, 1 ≤ c → c ≤ p → c + 1 ≤ cnt f c ∧ cnt f c ≤ c + g c

/-- Column `x` contains exactly the point of row `y`, for the four columns up to `p`. -/
def Cl (f : ℕ → ℕ) (p r : ℕ) : Prop :=
  (r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16) ∧ f p = r ∧ f (p - 1) = r ∧ f (p - 2) = r ∧ f (p - 3) = r

lemma digits4 {W : ℕ} : W % 1048576 = W / 32 ^ 0 % 32 + 32 * (W / 32 ^ 1 % 32) + 1024 * (W / 32 ^ 2 % 32) +
    32768 * (W / 32 ^ 3 % 32) := by norm_num; omega

lemma clean_iff {f : ℕ → ℕ} {N s A W X U B : ℕ} (G : Geo f N s A W X U B) (h : s + 4 ≤ A) :
    clean W = true ↔ ∃ r, Cl f A r := by
  have e0 := G.we 0 (by omega)
  have e1 := G.we 1 (by omega)
  have e2 := G.we 2 (by omega)
  have e3 := G.we 3 (by omega)
  have hd := digits4 (W := W)
  rw [e0, e1, e2, e3] at hd
  have l0 : W / 32 ^ 0 % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have l1 : W / 32 ^ 1 % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have l2 : W / 32 ^ 2 % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have l3 : W / 32 ^ 3 % 32 < 32 := Nat.mod_lt _ (by norm_num)
  rw [e0] at l0; rw [e1] at l1; rw [e2] at l2; rw [e3] at l3
  simp only [pow_zero, Nat.div_one, Nat.sub_zero] at e0 hd l0
  have key : clean W = true ↔ W % 1048576 = W % 32 * 33825 ∧
      (W % 32 = 1 ∨ W % 32 = 2 ∨ W % 32 = 4 ∨ W % 32 = 8 ∨ W % 32 = 16) := by
    have b : ∀ a b : ℕ, Nat.beq a b = decide (a = b) := fun a b => by
      cases h : Nat.beq a b
      · exact (decide_eq_false (Nat.ne_of_beq_eq_false h)).symm
      · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm
    show cond (Nat.beq (W % 1048576) (W % 32 * 33825)) (cond (Nat.beq (W % 32) 1) true (cond (Nat.beq (W % 32) 2) true
      (cond (Nat.beq (W % 32) 4) true (cond (Nat.beq (W % 32) 8) true (Nat.beq (W % 32) 16))))) false = true ↔ _
    simp only [b, Bool.cond_eq_ite, decide_eq_true_eq]
    split_ifs <;> simp_all
  rw [key, e0, hd]
  unfold Cl
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨f A, h2, rfl, by omega, by omega, by omega⟩
  · rintro ⟨r, h1, h2, h3, h4, h5⟩; rw [h2, h3, h4, h5]; exact ⟨by omega, h1⟩

lemma pop_single {r : ℕ} (h : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16) : pop r = 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

lemma far_ok {f : ℕ → ℕ} {p L c c1 F A : ℕ} (hz : Zone f p) (h1 : 1 ≤ A) (h2 : A ≤ p) (hc : cnt f A + L = c1 + A)
    (hg : g A = g L) : far L c c1 F = F := by
  obtain ⟨a, b⟩ := hz A h1 h2
  unfold far
  rw [show Nat.ble (Nat.succ L) c1 = true from Nat.ble_eq_true_of_le (by omega),
    show Nat.ble c1 (Nat.add L (g L)) = true from Nat.ble_eq_true_of_le (by show c1 ≤ L + g L; omega)]
  rfl

/-- The empty node. -/
lemma geo_zero (f : ℕ → ℕ) (N : ℕ) : Geo f N 0 0 0 0 0 0 :=
  ⟨le_rfl, by simp, fun o ho => by omega, fun o y _ h => by simp at h, fun y h => by simp at h, fun y h => by simp at h⟩

end Five
end IsoStrip
