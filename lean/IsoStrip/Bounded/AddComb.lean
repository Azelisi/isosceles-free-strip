import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Paper B, Lemma 3 — sets without three-term progressions have large doubling

Ruzsa's modelling lemma (order 2, into `ZMod N`), Plünnecke–Ruzsa and Roth's theorem
(`roth_3ap_theorem`, Mathlib) give: for every `K` there is `C` such that every 3AP-free
`Z ⊆ ℤ` with `|Z| ≥ C` has `|Z + Z| > K |Z|`.
-/

open Finset Pointwise

namespace IsoStrip

theorem ruzsa_model (Z D : Finset ℤ)
    (hD : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, ∀ e ∈ Z, a + c - (b + e) ∈ D)
    (N : ℕ) (hN : 2 * #D ≤ N) :
    ∃ Z' ⊆ Z, #Z ≤ 4 * #Z' ∧ ∃ f : ℤ → ZMod N, ∀ a ∈ Z', ∀ b ∈ Z', ∀ c ∈ Z', ∀ e ∈ Z',
      f a + f c = f b + f e → a + c = b + e := by
  classical
  set T : ℕ := D.sup Int.natAbs with hT
  obtain ⟨q, hq1, hqp⟩ := Nat.exists_infinite_primes (2 * T + 5)
  have : Fact q.Prime := ⟨hqp⟩
  have hq0 : 0 < q := hqp.pos
  set L : ℕ := q / (2 * N) with hL
  set V : Finset ℤ := ((Icc (-(L : ℤ)) L).erase 0).image (fun u => (N : ℤ) * u) with hV
  set Bad : Finset (ZMod q) :=
    (D ×ˢ V).image (fun p => (p.2 : ZMod q) * (p.1 : ZMod q)⁻¹) with hBad
  have hVcard : #V ≤ 2 * L := by
    calc #V ≤ #((Icc (-(L : ℤ)) L).erase 0) := card_image_le
      _ = 2 * L := by
        rw [card_erase_of_mem (by simp), Int.card_Icc]; omega
  have h2LN : 2 * L * N ≤ q := by
    calc 2 * L * N = q / (2 * N) * (2 * N) := by rw [hL]; ring
      _ ≤ q := Nat.div_mul_le_self q (2 * N)
  have hBad2 : 2 * #Bad ≤ q := by
    have h1 : #Bad ≤ #D * #V := (card_image_le).trans (card_product _ _).le
    calc 2 * #Bad ≤ 2 * (#D * (2 * L)) := by
            have := Nat.mul_le_mul_left #D hVcard; omega
      _ = (2 * #D) * (2 * L) := by ring
      _ ≤ N * (2 * L) := Nat.mul_le_mul_right _ hN
      _ = 2 * L * N := by ring
      _ ≤ q := h2LN
  obtain ⟨lam, hlam0, hlamBad⟩ : ∃ lam : ZMod q, lam ≠ 0 ∧ lam ∉ Bad := by
    by_contra hcon
    push Not at hcon
    have hsub : (univ : Finset (ZMod q)) ⊆ insert 0 Bad := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · exact mem_insert_of_mem (hcon x hx)
    have h1 := card_le_card hsub
    rw [card_univ, ZMod.card] at h1
    have h2 := card_insert_le (0 : ZMod q) Bad
    omega
  let r : ℤ → ℕ := fun a => (lam * (a : ZMod q)).val
  have hr : ∀ a, r a < q := fun a => ZMod.val_lt _
  have hrcast : ∀ a, ((r a : ℕ) : ZMod q) = lam * a := fun a => ZMod.natCast_zmod_val _
  let g : ℤ → ℕ := fun a => 4 * r a / q
  have hg : ∀ a ∈ Z, g a ∈ range 4 := by
    intro a _
    simp only [mem_range, g]
    have := hr a
    rw [Nat.div_lt_iff_lt_mul hq0]; omega
  obtain ⟨j, -, hjcard⟩ : ∃ j ∈ range 4, #Z ≤ 4 * #(Z.filter (fun a => g a = j)) := by
    by_contra hcon
    push Not at hcon
    have hsum := card_eq_sum_card_fiberwise hg
    have : 4 * #Z < 4 * #Z := by
      calc 4 * #Z = ∑ j ∈ range 4, 4 * #(Z.filter (fun a => g a = j)) := by
              rw [← mul_sum, ← hsum]
        _ < ∑ _j ∈ range 4, #Z := sum_lt_sum_of_nonempty (by simp) hcon
        _ = 4 * #Z := by simp
    omega
  refine ⟨Z.filter (fun a => g a = j), filter_subset _ _, hjcard,
    fun a => ((r a : ℕ) : ZMod N), ?_⟩
  have quarter : ∀ x, g x = j → j * q ≤ 4 * r x ∧ 4 * r x < (j + 1) * q := by
    intro x hx
    simp only [g] at hx
    constructor
    · rw [← hx]; exact Nat.div_mul_le_self _ _
    · have := Nat.lt_mul_div_succ (4 * r x) hq0
      rw [hx] at this; linarith
  intro a ha b hb c hc e he hfe
  simp only [mem_filter] at ha hb hc he
  obtain ⟨qa1, qa2⟩ := quarter a ha.2
  obtain ⟨qb1, qb2⟩ := quarter b hb.2
  obtain ⟨qc1, qc2⟩ := quarter c hc.2
  obtain ⟨qe1, qe2⟩ := quarter e he.2
  set s : ℤ := (r a : ℤ) + r c - r b - r e with hs
  have hsb1 : 2 * s < q := by
    have h1 : ((j * q : ℕ) : ℤ) ≤ 4 * (r a : ℤ) := by exact_mod_cast qa1
    have h2 : 4 * (r a : ℤ) < (((j + 1) * q : ℕ) : ℤ) := by exact_mod_cast qa2
    have h3 : ((j * q : ℕ) : ℤ) ≤ 4 * (r b : ℤ) := by exact_mod_cast qb1
    have h4 : 4 * (r b : ℤ) < (((j + 1) * q : ℕ) : ℤ) := by exact_mod_cast qb2
    have h5 : ((j * q : ℕ) : ℤ) ≤ 4 * (r c : ℤ) := by exact_mod_cast qc1
    have h6 : 4 * (r c : ℤ) < (((j + 1) * q : ℕ) : ℤ) := by exact_mod_cast qc2
    have h7 : ((j * q : ℕ) : ℤ) ≤ 4 * (r e : ℤ) := by exact_mod_cast qe1
    have h8 : 4 * (r e : ℤ) < (((j + 1) * q : ℕ) : ℤ) := by exact_mod_cast qe2
    push_cast at *
    linarith
  have hsb2 : -(q : ℤ) < 2 * s := by
    have h1 : ((j * q : ℕ) : ℤ) ≤ 4 * (r a : ℤ) := by exact_mod_cast qa1
    have h2 : 4 * (r a : ℤ) < (((j + 1) * q : ℕ) : ℤ) := by exact_mod_cast qa2
    have h3 : ((j * q : ℕ) : ℤ) ≤ 4 * (r b : ℤ) := by exact_mod_cast qb1
    have h4 : 4 * (r b : ℤ) < (((j + 1) * q : ℕ) : ℤ) := by exact_mod_cast qb2
    have h5 : ((j * q : ℕ) : ℤ) ≤ 4 * (r c : ℤ) := by exact_mod_cast qc1
    have h6 : 4 * (r c : ℤ) < (((j + 1) * q : ℕ) : ℤ) := by exact_mod_cast qc2
    have h7 : ((j * q : ℕ) : ℤ) ≤ 4 * (r e : ℤ) := by exact_mod_cast qe1
    have h8 : 4 * (r e : ℤ) < (((j + 1) * q : ℕ) : ℤ) := by exact_mod_cast qe2
    push_cast at *
    linarith
  have hdvd : (N : ℤ) ∣ s := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hs]; push_cast
    linear_combination hfe
  have hsq : ((s : ℤ) : ZMod q) = lam * ((a + c - (b + e) : ℤ) : ZMod q) := by
    rw [hs]; push_cast
    rw [hrcast a, hrcast b, hrcast c, hrcast e]; ring
  by_contra hne
  set t : ℤ := a + c - (b + e) with ht
  have ht0 : t ≠ 0 := by rw [ht]; omega
  have htD : t ∈ D := hD a ha.1 b hb.1 c hc.1 e he.1
  have htT : t.natAbs ≤ T := le_sup (f := Int.natAbs) htD
  have htq : (t : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h1 : q ∣ t.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h0
      simpa using this
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) h1
    omega
  by_cases hs0 : s = 0
  · rw [hs0, Int.cast_zero] at hsq
    rcases mul_eq_zero.mp hsq.symm with h | h
    · exact hlam0 h
    · exact htq h
  · obtain ⟨u, hu⟩ := hdvd
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hs0 hu
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp at hu; exact absurd hu hs0
      · exact h
    have huL : u.natAbs ≤ L := by
      rw [hL, Nat.le_div_iff_mul_le (by omega)]
      have h1 : (2 * N * u.natAbs : ℤ) < q := by
        rcases Int.natAbs_eq u with h | h
        · rw [h] at hu; rw [hu] at hsb1; linarith
        · rw [h] at hu; rw [hu] at hsb2
          linarith [show (N : ℤ) * -(u.natAbs : ℤ) = -((N : ℤ) * u.natAbs) by ring]
      have h2 : ((u.natAbs * (2 * N) : ℕ) : ℤ) < q := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast h2.le
    have hsV : s ∈ V := by
      rw [hV, mem_image]
      refine ⟨u, ?_, hu.symm⟩
      rw [mem_erase, mem_Icc]
      have hab : |u| ≤ (L : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast huL
      exact ⟨hu0, (abs_le.mp hab).1, (abs_le.mp hab).2⟩
    apply hlamBad
    rw [hBad, mem_image]
    refine ⟨(t, s), mem_product.mpr ⟨htD, hsV⟩, ?_⟩
    simp only
    rw [hsq, mul_assoc, mul_inv_cancel₀ htq, mul_one]

/-- A set without progressions and with doubling at most `K` gives a dense set without progressions in some `ZMod N`. -/
theorem dense_model {K : ℕ} {Z : Finset ℤ} (hZ : ThreeAPFree (Z : Set ℤ)) (hZpos : 0 < #Z) (hcon : #(Z + Z) ≤ K * #Z) :
    1 ≤ K ∧ ∃ N : ℕ, #Z ≤ N ∧ ∃ B : Finset (ZMod N), ThreeAPFree (B : Set (ZMod N)) ∧ N ≤ 8 * K ^ 4 * #B := by
  classical
  have hZne : Z.Nonempty := card_pos.mp hZpos
  have hZZ : #Z ≤ #(Z + Z) := card_le_card_add_left hZne
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; omega
    · exact h
  set D := (Z + Z) - (Z + Z) with hDdef
  have hDmem : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, ∀ e ∈ Z, a + c - (b + e) ∈ D :=
    fun a ha b hb c hc e he => sub_mem_sub (add_mem_add ha hc) (add_mem_add hb he)
  have hplun : (#D : ℚ≥0) ≤ (#(Z + Z) / #Z : ℚ≥0) ^ (2 + 2) * #Z := by
    have := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hZne Z 2 2
    simpa [two_nsmul] using this
  have hratio : (#(Z + Z) / #Z : ℚ≥0) ≤ K := by
    rw [div_le_iff₀ (by exact_mod_cast hZpos)]
    exact_mod_cast hcon
  have hDK : #D ≤ K ^ 4 * #Z := by
    have h1 : (#D : ℚ≥0) ≤ (K : ℚ≥0) ^ 4 * #Z :=
      hplun.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio _) (by positivity))
    exact_mod_cast h1
  have hZD : #Z ≤ #D := hZZ.trans (card_le_card_sub_left (hZne.add hZne))
  set N := 2 * #D with hNdef
  have : NeZero N := ⟨by omega⟩
  obtain ⟨Z', hZ'sub, hZ'card, f, hf⟩ := ruzsa_model Z D hDmem N le_rfl
  have hinj : Set.InjOn f Z' := by
    intro a ha b hb hab
    have := hf a ha b hb a ha a ha (by rw [hab])
    omega
  set B := Z'.image f with hBdef
  have hBcard : #B = #Z' := card_image_of_injOn hinj
  have hB3 : ThreeAPFree (B : Set (ZMod N)) := by
    intro x hx y hy z hz hxyz
    simp only [hBdef, coe_image, Set.mem_image, mem_coe] at hx hy hz
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨c, hc, rfl⟩ := hz
    have h1 := hf a ha b hb c hc b hb hxyz
    have h2 := hZ (mem_coe.mpr (hZ'sub ha)) (mem_coe.mpr (hZ'sub hb)) (mem_coe.mpr (hZ'sub hc)) h1
    rw [h2]
  refine ⟨hK, N, by omega, B, hB3, ?_⟩
  rw [hBcard]
  calc N = 2 * #D := rfl
    _ ≤ 2 * (K ^ 4 * #Z) := by omega
    _ ≤ 2 * (K ^ 4 * (4 * #Z')) := by
        have := Nat.mul_le_mul_left (K ^ 4) hZ'card; omega
    _ = 8 * K ^ 4 * #Z' := by ring

/-- Explicit form, with the bound from the corners theorem. -/
theorem large_doubling_corners (K : ℕ) (Z : Finset ℤ) (hZ : ThreeAPFree (Z : Set ℤ))
    (hC : max 1 (cornersTheoremBound ((1 : ℝ) / (8 * K ^ 4))) ≤ #Z) : K * #Z < #(Z + Z) := by
  by_contra hcon
  push Not at hcon
  have hZpos : 0 < #Z := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hC)
  obtain ⟨hK, N, hN, B, hB, h1⟩ := dense_model hZ hZpos hcon
  have : NeZero N := ⟨by omega⟩
  have hε : (0 : ℝ) < 1 / (8 * K ^ 4) := by positivity
  apply roth_3ap_theorem (G := ZMod N) _ hε _ B _ hB
  · rw [ZMod.card]
    exact ((le_max_right _ _).trans hC).trans hN
  · rw [ZMod.card]
    have h2 : (N : ℝ) ≤ 8 * K ^ 4 * #B := by exact_mod_cast h1
    have h3 : (0 : ℝ) < 8 * K ^ 4 := by positivity
    rw [one_div, inv_mul_le_iff₀ h3]
    exact h2

theorem large_doubling (K : ℕ) :
    ∃ C : ℕ, ∀ Z : Finset ℤ, ThreeAPFree (Z : Set ℤ) → C ≤ #Z → K * #Z < #(Z + Z) :=
  ⟨_, large_doubling_corners K⟩

end IsoStrip
