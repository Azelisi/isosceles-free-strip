import IsoStrip.Four.Odd
import IsoStrip.Four.EvenCert

/-!
# Four rows, even `n ≥ 14`: the extremal sets

The sets of `n + 2` points are exactly the `2 n + 16` sets given by `codes n`.
-/

namespace IsoStrip
namespace Four

/-- Column `x` of the word `h r^a s^b h'`. -/
def wm (h r s h' a b x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then h else if x ≤ a + 1 then r else if x ≤ a + b + 1 then s
    else if x = a + b + 2 then h' else 0

/-- Column `x` of the word with the code `d` in `n` columns. -/
def wd (n : ℕ) (d : Code) (x : ℕ) : ℕ := wm d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 (n - 2 - d.2.2.2.2) x

lemma mem_oneRun {n : ℕ} {h r h' : ℕ} (hm : (h, r, h') ∈ oneRun) : (h, r, r, h', 0) ∈ codes n := by
  unfold codes
  exact List.mem_append_left _ (List.mem_map.2 ⟨_, hm, rfl⟩)

lemma twoRun_spec {h r s h' a b : ℕ} (ht : twoRun h r s h' a b = true) :
    ((h = 3 ∧ r = 4 ∧ s = 8 ∧ h' = 3 ∨ h = 12 ∧ r = 2 ∧ s = 1 ∧ h' = 12) ∧ 4 ≤ b ∧ b ≤ 8) ∨
    ((h = 3 ∧ r = 8 ∧ s = 4 ∧ h' = 3 ∨ h = 12 ∧ r = 1 ∧ s = 2 ∧ h' = 12) ∧ 4 ≤ a ∧ a ≤ 8) ∨
    ((h = 9 ∧ r = 2 ∧ s = 4 ∧ h' = 9 ∨ h = 9 ∧ r = 4 ∧ s = 2 ∧ h' = 9) ∧ 3 ≤ a ∧ 3 ≤ b) := by
  simpa [twoRun, and_assoc] using ht

lemma twoRun_mk {h r s h' a b : ℕ} (ht :
    ((h = 3 ∧ r = 4 ∧ s = 8 ∧ h' = 3 ∨ h = 12 ∧ r = 2 ∧ s = 1 ∧ h' = 12) ∧ 4 ≤ b ∧ b ≤ 8) ∨
    ((h = 3 ∧ r = 8 ∧ s = 4 ∧ h' = 3 ∨ h = 12 ∧ r = 1 ∧ s = 2 ∧ h' = 12) ∧ 4 ≤ a ∧ a ≤ 8) ∨
    ((h = 9 ∧ r = 2 ∧ s = 4 ∧ h' = 9 ∨ h = 9 ∧ r = 4 ∧ s = 2 ∧ h' = 9) ∧ 3 ≤ a ∧ 3 ≤ b)) :
    twoRun h r s h' a b = true := by
  simpa [twoRun, and_assoc] using ht

/-- Runs of at least `9` columns can be changed. -/
lemma twoRun_mono {h r s h' a b a' b' : ℕ} (ha : a = a' ∨ (9 ≤ a ∧ 9 ≤ a')) (hb : b = b' ∨ (9 ≤ b ∧ 9 ≤ b'))
    (ht : twoRun h r s h' a b = true) : twoRun h r s h' a' b' = true := by
  rcases twoRun_spec ht with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact twoRun_mk (Or.inl ⟨h0, by clear h0 ht; omega, by clear h0 ht; omega⟩)
  · exact twoRun_mk (Or.inr (Or.inl ⟨h0, by clear h0 ht; omega, by clear h0 ht; omega⟩))
  · exact twoRun_mk (Or.inr (Or.inr ⟨h0, by clear h0 ht; omega, by clear h0 ht; omega⟩))

lemma mem_twoRun {n h r s h' a b : ℕ} (hn : 14 ≤ n) (hab : a + b + 2 = n)
    (ht : twoRun h r s h' a b = true) : (h, r, s, h', a) ∈ codes n := by
  unfold codes
  simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  rcases twoRun_spec ht with ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, h1, h2⟩ |
    ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, h1, h2⟩ | ⟨⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩, h1, h2⟩
  · exact Or.inr (Or.inl ⟨b - 4, by omega, rfl, rfl, rfl, rfl, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b - 4, by omega, rfl, rfl, rfl, rfl, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a - 4, by omega, rfl, rfl, rfl, rfl, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a - 4, by omega, rfl, rfl, rfl, rfl, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a - 3, by omega, rfl, rfl, rfl, rfl, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a - 3, by omega, rfl, rfl, rfl, rfl, by omega⟩)))))

lemma codes_spec {n h r s h' a : ℕ} (hn : 14 ≤ n) (hd : (h, r, s, h', a) ∈ codes n) :
    (r = s ∧ a = 0 ∧ (h, r, h') ∈ oneRun) ∨ (a + 5 ≤ n ∧ twoRun h r s h' a (n - 2 - a) = true) := by
  unfold codes at hd
  simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at hd
  rcases hd with ⟨⟨h1, r1, h2⟩, hm, rfl, rfl, rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨k, hk, rfl, rfl, rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨k, hk, rfl, rfl, rfl, rfl, rfl⟩ | ⟨k, hk, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, hm⟩
  all_goals exact Or.inr ⟨by omega, twoRun_mk (by omega)⟩

variable {S : Finset Pt} {n : ℕ}

set_option maxHeartbeats 2000000 in
lemma word_of_pass (hn : 14 ≤ n) (hp : Pass S cpW cpSh n) :
    ∃ d ∈ codes n, ∀ x : ℕ, 1 ≤ x → x ≤ n → colMask S x = wd n d x := by
  rcases hp with ⟨w, hlen, hw, hc⟩ | ⟨H, r, s, T, M, hM, ⟨a, b, ha, hb, hL, hH, hr, hs, hT⟩, hc⟩
  · unfold cpW at hc
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true] at hc
    obtain ⟨⟨h, r, s, h', a⟩, hd, h1, h2, h3⟩ := hc
    refine ⟨_, hd, fun x hx1 hx2 => ?_⟩
    have hsp := codes_spec hn hd
    have hab : a + 5 ≤ n := by rcases hsp with h | h <;> omega
    have key := hw (n - x) (by omega)
    rw [show (n : ℤ) - ((n - x : ℕ) : ℤ) = x by omega] at key
    rw [key]
    dsimp only at h1 h2 h3
    simp only [wd, wm]
    rcases Nat.lt_or_ge 1 x with hx | hx
    · rcases Nat.lt_or_ge x n with hx' | hx'
      · have h4 := h3 (x - 1) (by omega)
        rw [show n - 1 - (x - 1) = n - x by omega] at h4
        have h5 : w.getD (n - x) 0 = if x - 1 ≤ a then r else s := by
          rcases h4 with h4 | h4 | h4
          · omega
          · omega
          · exact h4
        rw [h5]
        split_ifs <;> first | rfl | omega
      · obtain rfl : x = n := by omega
        rw [Nat.sub_self, h2]
        split_ifs <;> first | rfl | omega
    · obtain rfl : x = 1 := by omega
      rw [h1]; simp
  · have hlast : colMask S (n : ℕ) = colMask S n := rfl
    set c := colMask S (n : ℕ) with hcd
    unfold cpSh at hc
    dsimp only at hc
    have hh : ∀ k < H.length, colMask S ((k + 1 : ℕ) : ℤ) = H.getD k 0 := by
      intro k hk; have := hH k hk; push_cast; exact this
    split_ifs at hc with c1 c2 c3
    · obtain ⟨hH1, rfl⟩ := c1
      subst c2
      simp only [List.length_nil] at hL
      refine ⟨_, mem_oneRun (by simpa using hc), fun x hx1 hx2 => ?_⟩
      simp only [wd, wm]
      rcases Nat.lt_or_ge 1 x with hx | hx
      · rcases Nat.lt_or_ge x n with hx' | hx'
        · have : colMask S (x : ℕ) = r := by
            by_cases hxa : x ≤ H.length + a
            · exact hr x (by omega) hxa
            · exact hs x (by omega) (by omega)
          rw [this]; split_ifs <;> first | rfl | omega
        · obtain rfl : x = n := by omega
          rw [← hcd]; split_ifs <;> first | rfl | omega
      · obtain rfl : x = 1 := by omega
        have := hh 0 (by omega)
        rw [this]; simp
    · obtain ⟨hH1, rfl⟩ := c1
      simp only [List.length_nil] at hL
      have ht : twoRun (H.getD 0 0) r s c a b = true := twoRun_mono (by omega) (by omega) hc
      refine ⟨_, mem_twoRun hn (by omega) ht, fun x hx1 hx2 => ?_⟩
      simp only [wd, wm]
      rcases Nat.lt_or_ge 1 x with hx | hx
      · rcases Nat.lt_or_ge x n with hx' | hx'
        · by_cases hxa : x ≤ H.length + a
          · rw [hr x (by omega) hxa]; split_ifs <;> first | rfl | omega
          · rw [hs x (by omega) (by omega)]; split_ifs <;> first | rfl | omega
        · obtain rfl : x = n := by omega
          rw [← hcd]; split_ifs <;> first | rfl | omega
      · obtain rfl : x = 1 := by omega
        have := hh 0 (by omega)
        rw [this]; simp
    · obtain ⟨rfl, hH1⟩ := c3
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hT0, hc⟩ := hc
      have ht : twoRun (H.getD 0 0) r (T.getD 0 0) c (a + b) T.length = true := twoRun_mono (by omega) (by omega) hc
      refine ⟨_, mem_twoRun hn (by omega) ht, fun x hx1 hx2 => ?_⟩
      simp only [wd, wm]
      rcases Nat.lt_or_ge 1 x with hx | hx
      · rcases Nat.lt_or_ge x n with hx' | hx'
        · by_cases hxa : x ≤ H.length + a
          · rw [hr x (by omega) hxa]; split_ifs <;> first | rfl | omega
          · by_cases hxb : x ≤ H.length + a + b
            · rw [hs x (by omega) (by omega)]; split_ifs <;> first | rfl | omega
            · have h4 := hT (M - x) (by omega)
              rw [show (M : ℤ) - ((M - x : ℕ) : ℤ) = x by omega] at h4
              have h5 : T.getD (M - x) 0 = T.getD 0 0 := by
                conv_lhs => rw [hT0]
                rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]; rfl
              rw [h4, h5]; split_ifs <;> first | rfl | omega
        · obtain rfl : x = n := by omega
          rw [← hcd]; split_ifs <;> first | rfl | omega
      · obtain rfl : x = 1 := by omega
        have := hh 0 (by omega)
        rw [this]; simp
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl, hH0, hc⟩ := hc
      simp only [List.length_nil] at hL
      have hHl : 1 ≤ H.length := by
        rcases H with _ | ⟨y, H⟩
        · simp at hH0
        · simp
      have ht : twoRun (H.getD 0 0) (H.getD 1 0) r c (H.length - 1) (a + b) = true := twoRun_mono (by omega) (by omega) hc
      refine ⟨_, mem_twoRun hn (by omega) ht, fun x hx1 hx2 => ?_⟩
      simp only [wd, wm]
      rcases Nat.lt_or_ge 1 x with hx | hx
      · rcases Nat.lt_or_ge x n with hx' | hx'
        · by_cases hx0 : x ≤ H.length
          · have h4 := hh (x - 1) (by omega)
            rw [show x - 1 + 1 = x by omega] at h4
            have h5 : H.getD (x - 1) 0 = H.getD 1 0 := by
              conv_lhs => rw [hH0]
              rw [show x - 1 = (x - 2) + 1 by omega, List.getD_cons_succ, List.getD_eq_getElem?_getD,
                List.getElem?_replicate, if_pos (by omega)]; rfl
            rw [h4, h5]; split_ifs <;> first | rfl | omega
          · have : colMask S (x : ℕ) = r := by
              by_cases hxa : x ≤ H.length + a
              · exact hr x (by omega) hxa
              · exact hs x (by omega) (by omega)
            rw [this]; split_ifs <;> first | rfl | omega
        · obtain rfl : x = n := by omega
          rw [← hcd]; split_ifs <;> first | rfl | omega
      · obtain rfl : x = 1 := by omega
        have := hh 0 (by omega)
        rw [this]; simp

/-- Every set of `n + 2` points is one of the listed words. -/
theorem classify (hn : 14 ≤ n) (he : n % 2 = 0) (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 4 P)
    (hS : IsoFree (S : Set Pt)) (hc : S.card = n + 2) :
    ∃ d ∈ codes n, ∀ x : ℕ, 1 ≤ x → x ≤ n → colMask S x = wd n d x := by
  have hsum : S.card = cnt S n := card_eq_sum S hstrip
  have H := hyp_of_card (by omega) hstrip hS (by omega) (fun m h1 h2 h3 => card_le_odd m h1 h3)
  rw [he] at H
  exact word_of_pass hn (pass_of_card ⟨exploreE_root, shapesE0_ok, shapesE1_ok⟩ hS H hn (by omega))

end Four
end IsoStrip
