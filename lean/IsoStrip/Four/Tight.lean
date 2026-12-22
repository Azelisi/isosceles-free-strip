import IsoStrip.Four.Bound

/-! # Four rows: `T(n,4) ≤ n + 2` for `n ≥ 2`, assuming the certificate -/

namespace IsoStrip
namespace Four

lemma patMask_snoc (h r : ℕ) (T : List ℕ) (c L x : ℕ) (hx : x ≤ L) :
    patMask (h, r, T ++ [c]) (L + 1) x = patMask (h, r, T) L x := by
  unfold patMask
  simp only [List.length_append, List.length_singleton]
  by_cases h1 : x = 1
  · simp [h1]
  by_cases h2 : x + T.length ≤ L
  · rw [if_neg h1, if_neg h1, if_pos (by omega), if_pos h2]
  · rw [if_neg h1, if_neg h1, if_neg (by omega), if_neg h2,
      show x + (T.length + 1) - (L + 1) - 1 = x + T.length - L - 1 by omega]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

lemma patMask_snoc_last (h r : ℕ) (T : List ℕ) (c L : ℕ) (hL : 1 ≤ L) :
    patMask (h, r, T ++ [c]) (L + 1) (L + 1) = c := by
  unfold patMask
  simp only [List.length_append, List.length_singleton]
  rw [if_neg (by omega), if_neg (by omega),
    show L + 1 + (T.length + 1) - (L + 1) - 1 = T.length by omega]
  simp

lemma patMask_run (P : Pat) (L x : ℕ) (h1 : 2 ≤ x) (h2 : x + P.2.2.length ≤ L) :
    patMask P L x = P.2.1 := by
  unfold patMask; rw [if_neg (by omega), if_pos h2]

section
variable (S : Finset Pt)

def Match (P : Pat) (L : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x ≤ L → colMask S (x : ℤ) = patMask P L x

lemma match_cnext {P : Pat} {L : ℕ} (hM : Match S P L) :
    Match S (cnext L P (colMask S ((L : ℤ) + 1))) (L + 1) := by
  intro x hx1 hx
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : x = 1 := by omega
    subst this
    simp [cnext, patMask]
  · obtain ⟨h, r, T⟩ := P
    simp only [cnext, if_neg (show L ≠ 0 by omega)]
    rcases (show x ≤ L ∨ x = L + 1 by omega) with hx' | rfl
    · rw [patMask_snoc _ _ _ _ _ _ hx']; exact hM x hx1 hx'
    · rw [patMask_snoc_last _ _ _ _ _ hL]; push_cast; rfl

lemma match_snext {P : Pat} {L : ℕ} (hL : 1 ≤ L) (hM : Match S P L) :
    Match S (snext P (colMask S ((L : ℤ) + 1))) (L + 1) := by
  intro x hx1 hx
  obtain ⟨h, r, T⟩ := P
  unfold snext
  split_ifs with hc
  · obtain ⟨hT, hcr⟩ := hc
    simp only at hT hcr
    subst hT
    rcases (show x ≤ L ∨ x = L + 1 by omega) with hx' | rfl
    · rw [hM x hx1 hx']
      unfold patMask
      by_cases h1 : x = 1
      · simp [h1]
      · simp [h1, show x ≤ L by omega, show x ≤ L + 1 by omega]
    · unfold patMask
      simp only [List.length_nil, add_zero, le_refl, if_true, if_neg (show L + 1 ≠ 1 by omega)]
      push_cast; exact hcr
  · rcases (show x ≤ L ∨ x = L + 1 by omega) with hx' | rfl
    · rw [patMask_snoc _ _ _ _ _ _ hx']; exact hM x hx1 hx'
    · rw [patMask_snoc_last _ _ _ _ _ hL]; push_cast; rfl

lemma hasPt_mem {Q : Pat} {M p : ℕ} (hM : Match S Q M) (hp : hasPt Q M p = true) :
    ptOf p + (1, 0) ∈ S := by
  unfold hasPt at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hle, hb⟩ := hp
  rw [← hM _ (by omega) hle] at hb
  have := (testBit_colMask S _ (Nat.mod_lt _ (by norm_num))).1 hb
  convert this using 1
  simp only [ptOf, Prod.mk_add_mk, add_zero]; push_cast; ring_nf

def Inv (L : ℕ) : Prop :=
  (L ≤ 10 ∧ ∃ d ∈ cdata L, Match S d.1 L ∧ idx S L = d.2.1) ∨
    (11 ≤ L ∧ ∃ d ∈ sdata (L % 2), Match S d.1 L ∧ idx S L = d.2.1)

lemma inv_zero : Inv S 0 :=
  Or.inl ⟨by norm_num, ((0, 0, []), 0, [1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0]),
    by simp [cdata_zero], fun x h1 h2 => absurd h2 (by omega), rfl⟩

lemma inv_step (hS : IsoFree (S : Set Pt)) {L : ℕ} (hinv : Inv S L)
    (heven : ent (idx S L) (colMask S ((L : ℤ) + 1)) % 2 = 0)
    (htight : pop (colMask S ((L : ℤ) + 1)) + phiI (idx S (L + 1)) = phiI (idx S L) + 1) :
    Inv S (L + 1) := by
  have hc16 := colMask_lt S ((L : ℤ) + 1)
  set c := colMask S ((L : ℤ) + 1) with hcdef
  have hidx : idx S (L + 1) = ent (idx S L) c / 2 := rfl
  rw [hidx, ← popK_eq] at htight
  rcases hinv with ⟨hL10, d, hd, hM, hi⟩ | ⟨hL11, d, hd, hM, hi⟩
  · have hcert := ccert
    simp only [List.all_eq_true, List.mem_range] at hcert
    have hact := hcert L (by omega) d hd c hc16
    have hM' := match_cnext S hM
    rw [← hcdef] at hM'
    rw [← hi] at hact
    unfold cact at hact
    split_ifs at hact with ha0 hL' ha1 ha2
    · simp only [Bool.and_eq_true, beq_iff_eq] at hact
      obtain ⟨d', hd', heq⟩ := List.any_eq_true.1 hact.2
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      exact Or.inl ⟨hL', d', hd', heq.1 ▸ hM', by rw [hidx, heq.2]⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hact
      obtain ⟨d', hd', heq⟩ := List.any_eq_true.1 hact.2
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at heq
      refine Or.inr ⟨by omega, d', by rwa [show (L + 1) % 2 = 1 by omega], ?_, by rw [hidx, heq.1]⟩
      intro x hx1 hx
      have h1 := heq.2 (x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at h1
      have h2 := hM' x hx1 (by omega)
      rw [show L + 1 = 11 by omega] at h2 ⊢
      rw [h1, h2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
      exact absurd htight hact.2
    · simp only [beq_iff_eq] at hact; omega
    · simp only [Bool.and_eq_true] at hact
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, hiso⟩ := hact
      exact absurd ((isIso_translate _ _ _ _).2 ((isoN_iff _ _ _).1 hiso))
        (hS _ (hasPt_mem S hM' h1) _ (hasPt_mem S hM' h2) _ (hasPt_mem S hM' h3))
  · have hpar : L % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hcert := scert
    simp only [List.all_eq_true, List.mem_range] at hcert
    have hact := hcert (L % 2) hpar d hd c hc16
    rw [← hi] at hact
    unfold sact at hact
    split_ifs at hact with ha0 ha1 ha2
    · simp only [Bool.and_eq_true, beq_iff_eq] at hact
      obtain ⟨d', hd', heq⟩ := List.any_eq_true.1 hact.2
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      refine Or.inr ⟨by omega, d', by rwa [show (L + 1) % 2 = 1 - L % 2 by omega], ?_, by rw [hidx, heq.2]⟩
      rw [heq.1]; exact match_snext S (by omega) hM
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
      exact absurd htight hact.2
    · simp only [beq_iff_eq] at hact; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
        bne_iff_ne, ne_eq] at hact
      obtain ⟨⟨hp0, hlen⟩, y, hy, ⟨hh, hcy⟩, y', hy', hyy, hr⟩ := hact
      exfalso
      have hA : ((1 : ℤ), (y : ℤ)) ∈ S := by
        have := hM 1 le_rfl (by omega)
        rw [show patMask d.1 L 1 = d.1.1 by simp [patMask]] at this
        rw [← this] at hh
        exact (testBit_colMask S _ hy).1 hh
      have hB : (((L : ℤ) + 1), (y : ℤ)) ∈ S := (testBit_colMask S _ hy).1 hcy
      have hC : (((L / 2 + 1 : ℕ) : ℤ), (y' : ℤ)) ∈ S := by
        have := hM (L / 2 + 1) (by omega) (by omega)
        rw [patMask_run _ _ _ (by omega) (by omega)] at this
        rw [← this] at hr
        exact (testBit_colMask S _ hy').1 hr
      exact hS _ hA _ hB _ hC (types_I (by omega) (by push_cast; omega) (by exact_mod_cast hyy))

end

/-- `T(n,4) ≤ n + 2` for `n ≥ 2`, given the certificate. -/
theorem card_le_of_cert (hcert : ∀ i < NSTATES, ∀ c < 16, okI i c = true) (n : ℕ) (hn : 2 ≤ n)
    (S : Finset Pt) (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 4 P) (hS : IsoFree (S : Set Pt)) :
    S.card ≤ n + 2 := by
  have h3 := card_le3 S hstrip hS hcert
  by_contra hcon
  obtain ⟨htight, hend⟩ := tight_all S hstrip hS hcert (by omega)
  have hinv : ∀ L, L ≤ n → Inv S L := by
    intro L
    induction L with
    | zero => intro _; exact inv_zero S
    | succ L ih =>
      intro hL
      exact inv_step S hS (ih (by omega)) (step S hstrip hS hcert L).1 (htight L (by omega))
  rcases hinv n le_rfl with ⟨hn10, d, hd, -, hi⟩ | ⟨hn11, d, hd, -, hi⟩
  · have hc := ccomplete
    simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hc
    have := hc (n - 2) (by omega) d (by rwa [show n - 2 + 2 = n by omega])
    exact this (hi ▸ hend)
  · have hc := scomplete
    simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hc
    exact hc (n % 2) (Nat.mod_lt _ (by norm_num)) d hd (hi ▸ hend)

end Four
end IsoStrip
