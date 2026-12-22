import IsoStrip.Four.Main
import IsoStrip.Four.OddDefs

/-!
# Four rows: soundness of the finite search

If `#S = n + 2` and sets in an odd number `m ≥ 15` of columns, `m < n`, have at most `m + 1` points, then
the first `c` columns of `S` hold at least `c + 1` points for all `c ≤ n - 15` of the parity other than
that of `n`. Hence every prefix of `S` is a node of the search of `OddDefs.lean`.
-/

namespace IsoStrip
namespace Four

lemma aK_spec : ∀ c m b : Fin 16, aK c.1 m.1 b.1 = true → ∃ y y' : Fin 4, y'.1 ≠ y.1 ∧
    c.1.testBit y.1 = true ∧ b.1.testBit y.1 = true ∧ m.1.testBit y'.1 = true := by
  decide +kernel

lemma al_spec (c : ℕ) : ∀ w v : List ℕ, al c w v = true →
    ∃ j, j < w.length ∧ 2 * j + 1 < v.length ∧ aK c (w.getD j 0) (v.getD (2 * j + 1) 0) = true
  | [], v, h => by simp [al] at h
  | m :: w, [], h => by simp [al] at h
  | m :: w, [_], h => by simp [al] at h
  | m :: w, a :: b :: v, h => by
      simp only [al, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨0, by simp, by simp, by simpa using h⟩
      · obtain ⟨j, h1, h2, h3⟩ := al_spec c w v h
        refine ⟨j + 1, by simpa using h1, by simp; omega, ?_⟩
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring]
        simpa using h3

section
variable (S : Finset Pt)

def cnt (L : ℕ) : ℕ := ∑ t ∈ Finset.range L, pop (colMask S ((t : ℤ) + 1))

lemma cnt_succ (L : ℕ) : cnt S (L + 1) = cnt S L + pop (colMask S ((L : ℤ) + 1)) := by
  simp [cnt, Finset.sum_range_succ]

def Age (q L ag : ℕ) : Prop :=
  ag = 0 ∨ ∃ c, c % 2 ≠ q ∧ 1 ≤ c ∧ c ≤ L ∧ ag + c = L + 1 ∧ cnt S c ≤ c

/-- The data of a node describe the first `L` columns of `S`. -/
structure St (q L i sl ag : ℕ) : Prop where
  hi : idx S L = i
  hs : cnt S L + phiI i + sl = L + 3
  h1 : sl ≤ 1
  ha : Age S q L ag

/-- The columns `L, L - 1, …` of `S` are `w`. -/
def WM (w : List ℕ) (L : ℤ) : Prop := ∀ k < w.length, colMask S (L - k) = w.getD k 0

lemma WM_cons {w : List ℕ} {L : ℤ} (h : WM S w L) : WM S (colMask S (L + 1) :: w) (L + 1) := by
  intro k hk
  rcases k with _ | k
  · simp
  · have := h k (by simpa using hk)
    rw [show L + 1 - ((k + 1 : ℕ) : ℤ) = L - k by push_cast; ring, this]; simp

lemma mem_of_bit {x : ℤ} {m y : ℕ} (hm : colMask S x = m) (hy : y < 4) (h : m.testBit y = true) :
    (x, (y : ℤ)) ∈ S := (testBit_colMask S x hy).1 (hm ▸ h)

lemma alpha_false (hS : IsoFree (S : Set Pt)) {p q z : ℤ} (hpq : p ≠ q) (hz : p + q = 2 * z)
    (h : aK (colMask S p) (colMask S z) (colMask S q) = true) : False := by
  obtain ⟨⟨y, hy⟩, ⟨y', hy'⟩, hne, h1, h2, h3⟩ :=
    aK_spec ⟨_, colMask_lt S p⟩ ⟨_, colMask_lt S z⟩ ⟨_, colMask_lt S q⟩ h
  exact hS _ (mem_of_bit S rfl hy h1) _ (mem_of_bit S rfl hy h2) _ (mem_of_bit S rfl hy' h3)
    (types_I hpq hz (by exact_mod_cast hne))

lemma near_false (hS : IsoFree (S : Set Pt)) {w : List ℕ} {L : ℤ} (hw : WM S w L)
    (h : near w (colMask S (L + 1)) = true) : False := by
  simp only [near, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, h1, h2, h3⟩ := al_spec _ _ _ h
    rw [← hw j h1, ← hw _ h2] at h3
    exact alpha_false S hS (by push_cast; omega) (by push_cast; ring) h3
  · have hlen : 8 < w.length := by
      by_contra hc
      have : w.getD 8 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      simp only [sk, this, Nat.zero_testBit, Bool.and_false, Bool.false_and, Bool.or_self,
        Bool.false_eq_true] at h
    have e8 := hw 8 hlen
    have e4 := hw 4 (by omega)
    have e3 := hw 3 (by omega)
    simp only [sk, Bool.and_eq_true, Bool.or_eq_true] at h
    push_cast at e8 e4 e3
    have b := fun (x : ℤ) (m y : ℕ) (hm : colMask S x = m) (hy : y < 4) => mem_of_bit S hm hy
    rcases h with ⟨⟨h0, h8⟩, h4 | h3⟩ | ⟨⟨h0, h8⟩, h4 | h3⟩
    · refine hS _ (b _ _ _ e4 (by norm_num) h4) _ (b _ _ _ rfl (by norm_num) h0) _ (b _ _ _ e8 (by norm_num) h8) ⟨?_, Or.inl ?_⟩ <;>
        simp only [cross, d2] <;> push_cast <;> ring_nf <;> norm_num
    · refine hS _ (b _ _ _ e3 (by norm_num) h3) _ (b _ _ _ rfl (by norm_num) h0) _ (b _ _ _ e8 (by norm_num) h8) ⟨?_, Or.inl ?_⟩ <;>
        simp only [cross, d2] <;> push_cast <;> ring_nf <;> norm_num
    · refine hS _ (b _ _ _ e4 (by norm_num) h4) _ (b _ _ _ rfl (by norm_num) h0) _ (b _ _ _ e8 (by norm_num) h8) ⟨?_, Or.inl ?_⟩ <;>
        simp only [cross, d2] <;> push_cast <;> ring_nf <;> norm_num
    · refine hS _ (b _ _ _ e3 (by norm_num) h3) _ (b _ _ _ rfl (by norm_num) h0) _ (b _ _ _ e8 (by norm_num) h8) ⟨?_, Or.inl ?_⟩ <;>
        simp only [cross, d2] <;> push_cast <;> ring_nf <;> norm_num

/-- What the search needs to know about `S`; `q` is the parity of `n`. -/
structure Hyp (q n : ℕ) : Prop where
  step : ∀ j, ent (idx S j) (colMask S ((j : ℤ) + 1)) % 2 = 0 ∧
    pop (colMask S ((j : ℤ) + 1)) + phiI (idx S (j + 1)) ≤ phiI (idx S j) + 1
  slack : ∀ j ≤ n, j + 2 ≤ cnt S j + phiI (idx S j)
  prof : ∀ c, c % 2 ≠ q → 1 ≤ c → c + 15 ≤ n → c + 1 ≤ cnt S c
  par : n % 2 = q

variable {S} {q lo n : ℕ}

lemma stepK_sound (H : Hyp S q n) {L i sl ag : ℕ} (hst : St S q L i sl ag) (hL : L + 1 ≤ n) {L' : ℕ}
    (hpar : L' % 2 = (L + 1) % 2) (hbig : lo ≤ L + 1 → lo ≤ L') {kill cp : Bool} (hk : kill = true → False)
    {f : ℕ → ℕ → ℕ → Bool} (h : stepK q lo i sl ag L' (colMask S ((L : ℤ) + 1)) kill cp f = true) :
    ∃ j sl' ag', f j sl' ag' = true ∧ St S q (L + 1) j sl' ag' ∧
      ((L + 1) % 2 = q → lo ≤ L + 1 → cnt S (L + 1) = L + 1 + 2 → cp = true) := by
  obtain ⟨hi, hs, h1, ha⟩ := hst
  obtain ⟨he, hle⟩ := H.step L
  have hsl := H.slack (L + 1) hL
  have hc := cnt_succ S L
  have hidx : idx S (L + 1) = ent i (colMask S ((L : ℤ) + 1)) / 2 := by rw [← hi]; rfl
  rw [hi] at he hle
  set c := colMask S ((L : ℤ) + 1) with hcdef
  rw [hidx] at hle hsl
  unfold stepK at h
  rw [popK_eq] at h
  set j := ent i c / 2 with hj
  set t := sl + phiI i + 1 - pop c with ht
  have ht' : cnt S (L + 1) + t = L + 1 + 3 := by omega
  have hage : Age S q (L + 1) (nextAge q ag L' t) := by
    unfold nextAge
    split_ifs with h0 h2
    · exact Or.inr ⟨L + 1, by omega, by omega, le_rfl, by omega, by omega⟩
    · exact Or.inl rfl
    · rcases ha with ha | ⟨c0, a1, a2, a3, a4, a5⟩
      · exact absurd ha h0
      · exact Or.inr ⟨c0, a1, a2, by omega, by omega, a5⟩
  have hage14 : ¬ 14 < nextAge q ag L' t := by
    intro hlt
    rcases hage with h0 | ⟨c0, a1, a2, a3, a4, a5⟩
    · omega
    · have := H.prof c0 a1 a2 (by have := H.par; omega)
      omega
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h
  rcases h with h | h | h | h | ⟨h, hf⟩
  · omega
  · omega
  · exact (hk h).elim
  · exact absurd h hage14
  · refine ⟨j, t - phiI j, _, hf, ⟨hidx, by omega, by omega, hage⟩, fun ho hb hn => ?_⟩
    have := hbig hb
    rcases h with ((h | h) | h) | h
    · omega
    · omega
    · omega
    · exact h

variable (S) in
/-- The first `L` columns have the shape `(H, r, s, T)`. -/
def SM (H : List ℕ) (r s : ℕ) (T : List ℕ) (L : ℕ) : Prop :=
  ∃ a b : ℕ, 9 ≤ a ∧ 9 ≤ b ∧ H.length + a + b + T.length = L ∧
    (∀ k < H.length, colMask S ((k : ℤ) + 1) = H.getD k 0) ∧
    (∀ x : ℕ, H.length < x → x ≤ H.length + a → colMask S x = r) ∧
    (∀ x : ℕ, H.length + a < x → x ≤ H.length + a + b → colMask S x = s) ∧ WM S T L

lemma fits_sound {H : List ℕ} {r s : ℕ} {T w : List ℕ} (hw : WM S w 36) (hlen : w.length = 36)
    (h : fits H r s T w = true) : SM S H r s T 36 := by
  unfold fits at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨a, -, ⟨h9, hle⟩, hall⟩ := h
  have key : ∀ k : ℕ, k < 36 → colMask S ((k : ℤ) + 1) = w.getD (35 - k) 0 := by
    intro k hk
    have := hw (35 - k) (by omega)
    rw [← this, show (36 : ℤ) - ((35 - k : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
  refine ⟨a, 36 - H.length - a - T.length, h9, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [key k (by omega), hall k (by omega), if_pos hk]
  · intro x h1 h2
    have := key (x - 1) (by omega)
    rw [show ((x - 1 : ℕ) : ℤ) + 1 = x by omega] at this
    rw [this, hall _ (by omega), if_neg (by omega), if_pos (by omega)]
  · intro x h1 h2
    have := key (x - 1) (by omega)
    rw [show ((x - 1 : ℕ) : ℤ) + 1 = x by omega] at this
    rw [this, hall _ (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · intro k hk
    have := key (35 - k) (by omega)
    rw [show ((35 - k : ℕ) : ℤ) + 1 = ((36 : ℕ) : ℤ) - k by omega] at this
    rw [this, hall _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 35 - (35 - k) = k by omega]

lemma getD_append_lt {T U : List ℕ} {k : ℕ} (h : k < T.length) : (T ++ U).getD k 0 = T.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_append_rep {T : List ℕ} {s m k : ℕ} (h1 : T.length ≤ k) (h2 : k < T.length + m) :
    (T ++ List.replicate m s).getD k 0 = s := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h1, List.getElem?_replicate,
    if_pos (by omega)]; rfl

lemma shKill_false (hS : IsoFree (S : Set Pt)) {H : List ℕ} {r s : ℕ} {T : List ℕ} {L p0 : ℕ}
    (hm : SM S H r s T L) (hq : p0 = (L + 1) % 2)
    (h : shKill H r s T p0 (colMask S ((L : ℤ) + 1)) = true) : False := by
  obtain ⟨a, b, ha, hb, hL, hH, hr, hs, hT⟩ := hm
  unfold shKill at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hH18, hT17⟩, h⟩ | ⟨hT8, h⟩
  · refine near_false S hS (w := T ++ List.replicate (if r = s then 18 else 9) s) ?_ h
    intro k hk
    rw [List.length_append, List.length_replicate] at hk
    by_cases hkT : k < T.length
    · rw [getD_append_lt hkT]; exact hT k hkT
    · rw [getD_append_rep (by omega) hk]
      have hk18 : k < T.length + 18 := by split_ifs at hk <;> omega
      rw [show (L : ℤ) - k = ((L - k : ℕ) : ℤ) by omega]
      by_cases hz : H.length + a < L - k
      · exact hs _ hz (by omega)
      · rw [hr _ (by omega) (by omega)]
        by_contra hrs
        rw [if_neg hrs] at hk
        omega
  · unfold headK at h
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨k, hk, hkq, y, hy, ⟨⟨hcy, hHy⟩, y1, hy1, hne1, hr1⟩, y2, hy2, hne2, hs2⟩ := h
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (k + 1) + (L + 1) = 2 * z := ⟨(k + 1 + (L + 1)) / 2, by omega⟩
    have hA := mem_of_bit S (hH k hk) hy hHy
    have hB := mem_of_bit S rfl hy hcy
    by_cases hza : z ≤ H.length + a
    · exact hS _ hA _ hB _ (mem_of_bit S (hr z (by omega) hza) hy1 hr1)
        (types_I (by omega) (by omega) (by exact_mod_cast hne1))
    · exact hS _ hA _ hB _ (mem_of_bit S (hs z (by omega) (by omega)) hy2 hs2)
        (types_I (by omega) (by omega) (by exact_mod_cast hne2))
  · obtain ⟨p, hp1, hp2, z, hz⟩ : ∃ p : ℕ, H.length + a ≤ p + 1 ∧ p ≤ H.length + a ∧
        ∃ z : ℕ, (L + 1) + p = 2 * z := by
      rcases Nat.even_or_odd' (L + 1 + (H.length + a)) with ⟨z, hz | hz⟩
      · exact ⟨H.length + a, by omega, le_rfl, z, hz⟩
      · exact ⟨H.length + a - 1, by omega, by omega, z, by omega⟩
    rw [← hs z (by omega) (by omega), ← hr p (by omega) hp2] at h
    exact alpha_false S hS (by omega) (by omega) h

lemma shNext_sound {H : List ℕ} {r s : ℕ} {T : List ℕ} {L : ℕ} (hm : SM S H r s T L) :
    SM S (shNext H r s T (colMask S ((L : ℤ) + 1))).1 (shNext H r s T (colMask S ((L : ℤ) + 1))).2.1
      (shNext H r s T (colMask S ((L : ℤ) + 1))).2.2.1 (shNext H r s T (colMask S ((L : ℤ) + 1))).2.2.2
      (L + 1) := by
  obtain ⟨a, b, ha, hb, hL, hH, hr, hs, hT⟩ := hm
  have hcons := WM_cons S hT
  set c := colMask S ((L : ℤ) + 1) with hc
  unfold shNext
  split_ifs with h1 h2
  · obtain ⟨rfl, hcs⟩ := h1
    simp only [List.length_nil, add_zero] at hL
    refine ⟨a, b + 1, ha, by omega, by simp; omega, hH, hr, ?_, by intro k hk; simp at hk⟩
    intro x hx1 hx2
    dsimp only at hx1 hx2
    rcases (show x ≤ H.length + a + b ∨ x = L + 1 by omega) with h | rfl
    · exact hs x hx1 h
    · push_cast; rw [← hc]; exact hcs
  · obtain ⟨rfl, hTc⟩ := h2
    have hTl : T.length = 8 := by rw [hTc]; simp
    refine ⟨a + b, 9, by omega, le_rfl, by simp; omega, hH, ?_, ?_, by intro k hk; simp at hk⟩
    · intro x hx1 hx2
      dsimp only at hx1 hx2
      by_cases h : x ≤ H.length + a
      · exact hr x hx1 h
      · exact hs x (by omega) (by omega)
    · intro x hx1 hx2
      dsimp only at hx1 hx2
      have hk : L + 1 - x < (c :: T).length := by simp; omega
      have := hcons (L + 1 - x) hk
      rw [show (L : ℤ) + 1 - ((L + 1 - x : ℕ) : ℤ) = x by omega] at this
      rw [this, hTc, ← List.replicate_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        if_pos (by omega)]
      rfl
  · exact ⟨a, b, ha, hb, by simp; omega, hH, hr, hs, by push_cast; exact hcons⟩

/-- The kernel computations: `D0`, `D1` list the shapes of even and odd length. -/
structure Cert (q : ℕ) (cpw : ℕ → List ℕ → Bool) (cps : List ℕ → ℕ → ℕ → List ℕ → ℕ → Bool)
    (D0 D1 : List Sh) : Prop where
  root : explore q 14 cpw (leaf D0) 36 0 [] 0 0 0 = true
  ok0 : D0.all (shStep q cps D1 1) = true
  ok1 : D1.all (shStep q cps D0 0) = true

variable {cpw : ℕ → List ℕ → Bool} {cps : List ℕ → ℕ → ℕ → List ℕ → ℕ → Bool} {D0 D1 : List Sh}
  {lf : List ℕ → ℕ → ℕ → ℕ → Bool}

/-- The first `L` columns pass the test of the search. -/
def Pass (S : Finset Pt) (cpw : ℕ → List ℕ → Bool) (cps : List ℕ → ℕ → ℕ → List ℕ → ℕ → Bool) (L : ℕ) : Prop :=
  (∃ w, w.length = L ∧ WM S w L ∧ cpw L w = true) ∨
    ∃ H r s T M, M + 1 = L ∧ SM S H r s T M ∧ cps H r s T (colMask S L) = true

/-- A node of the search before the depth `N`. -/
def EInv (S : Finset Pt) (q lo : ℕ) (cpw : ℕ → List ℕ → Bool) (lf : List ℕ → ℕ → ℕ → ℕ → Bool) (N L : ℕ) : Prop :=
  ∃ m w i sl ag, m + L = N ∧ w.length = L ∧ WM S w L ∧ St S q L i sl ag ∧
    explore q lo cpw lf m L w i sl ag = true

lemma einv_zero {N : ℕ} (h : explore q lo cpw lf N 0 [] 0 0 0 = true) : EInv S q lo cpw lf N 0 :=
  ⟨N, [], 0, 0, 0, rfl, rfl, fun k hk => by simp at hk,
    ⟨rfl, by simp [cnt, start.2.2], by norm_num, Or.inl rfl⟩, h⟩

lemma einv_step (hS : IsoFree (S : Set Pt)) (H : Hyp S q n) {N L : ℕ} (hL : L + 1 ≤ n) (hN : L < N)
    (h : EInv S q lo cpw lf N L) : EInv S q lo cpw lf N (L + 1) ∧
      ((L + 1) % 2 = q → lo ≤ L + 1 → cnt S (L + 1) = L + 1 + 2 →
        ∃ w, w.length = L + 1 ∧ WM S w (L + 1 : ℕ) ∧ cpw (L + 1) w = true) := by
  obtain ⟨m, w, i, sl, ag, hmL, hlen, hw, hst, he⟩ := h
  obtain _ | m := m
  · omega
  unfold explore at he
  have he := List.all_eq_true.1 he _ (List.mem_range.2 (colMask_lt S ((L : ℤ) + 1)))
  obtain ⟨j, sl', ag', hf, hst', hgood⟩ := stepK_sound H hst hL rfl id (near_false S hS hw) he
  have hw' : WM S (colMask S ((L : ℤ) + 1) :: w) (L + 1 : ℕ) := by
    have := WM_cons S hw; push_cast; exact this
  exact ⟨⟨m, _, j, sl', ag', by omega, by simp [hlen], hw', hst', hf⟩,
    fun a b c => ⟨_, by simp [hlen], hw', hgood a b c⟩⟩

variable (S) in
def OInv (q : ℕ) (cpw : ℕ → List ℕ → Bool) (D0 D1 : List Sh) (L : ℕ) : Prop :=
  (L ≤ 36 ∧ EInv S q 14 cpw (leaf D0) 36 L) ∨
    (36 ≤ L ∧ ∃ d ∈ (if L % 2 = 0 then D0 else D1), SM S d.1 d.2.1 d.2.2.1 d.2.2.2.1 L ∧
      St S q L d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2)

lemma sym_step (C : Cert q cpw cps D0 D1) (hS : IsoFree (S : Set Pt)) (H : Hyp S q n) {L : ℕ}
    (hL : L + 1 ≤ n) (h36 : 36 ≤ L) {d : Sh} (hd : d ∈ (if L % 2 = 0 then D0 else D1))
    (hm : SM S d.1 d.2.1 d.2.2.1 d.2.2.2.1 L)
    (hst : St S q L d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2) : OInv S q cpw D0 D1 (L + 1) ∧
      ((L + 1) % 2 = q → 14 ≤ L + 1 → cnt S (L + 1) = L + 1 + 2 → Pass S cpw cps (L + 1)) := by
  have h : shStep q cps (if (L + 1) % 2 = 0 then D0 else D1) ((L + 1) % 2) d = true := by
    rcases Nat.mod_two_eq_zero_or_one L with e | e
    · rw [if_pos e] at hd
      rw [show (L + 1) % 2 = 1 by omega]
      exact List.all_eq_true.1 C.ok0 d hd
    · rw [if_neg (by omega)] at hd
      rw [show (L + 1) % 2 = 0 by omega]
      exact List.all_eq_true.1 C.ok1 d hd
  unfold shStep at h
  have h := List.all_eq_true.1 h _ (List.mem_range.2 (colMask_lt S ((L : ℤ) + 1)))
  obtain ⟨j, sl', ag', hf, hst', hgood⟩ := stepK_sound H hst hL (by omega) (by omega)
    (shKill_false hS hm rfl) h
  obtain ⟨d', hd', he⟩ := List.any_eq_true.1 hf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨e1, e2, e3, e4⟩ := he
  have hm' := shNext_sound hm
  rw [← e4] at hm'
  refine ⟨Or.inr ⟨by omega, d', hd', hm', ?_⟩, fun a b c => Or.inr ⟨_, _, _, _, L, rfl, hm, ?_⟩⟩
  · rw [e1, e2, e3]; exact hst'
  · push_cast; exact hgood a b c

lemma oinv_step (C : Cert q cpw cps D0 D1) (hS : IsoFree (S : Set Pt)) (H : Hyp S q n) {L : ℕ}
    (hL : L + 1 ≤ n) (h : OInv S q cpw D0 D1 L) : OInv S q cpw D0 D1 (L + 1) ∧
      ((L + 1) % 2 = q → 14 ≤ L + 1 → cnt S (L + 1) = L + 1 + 2 → Pass S cpw cps (L + 1)) := by
  rcases h with ⟨hle, he⟩ | ⟨h36, d, hd, hm, hst⟩
  · rcases Nat.lt_or_ge L 36 with hlt | hge
    · obtain ⟨h1, h2⟩ := einv_step hS H hL hlt he
      exact ⟨Or.inl ⟨by omega, h1⟩, fun a b c => Or.inl (h2 a b c)⟩
    · have hL36 : L = 36 := by omega
      subst hL36
      obtain ⟨m, w, i, sl, ag, hmL, hlen, hw, hst, he⟩ := he
      obtain rfl : m = 0 := by omega
      unfold explore leaf at he
      obtain ⟨d, hd, he⟩ := List.any_eq_true.1 he
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨e1, e2, e3, e4⟩ := he
      exact sym_step C hS H hL le_rfl (by simpa using hd)
        (fits_sound (by exact_mod_cast hw) hlen e4) (by rw [e1, e2, e3]; exact hst)
  · exact sym_step C hS H hL h36 hd hm hst

/-- A set of `n + 2` points in `n ≥ 14` columns passes the test. -/
theorem pass_of_card (C : Cert q cpw cps D0 D1) (hS : IsoFree (S : Set Pt)) (H : Hyp S q n)
    (h14 : 14 ≤ n) (hc : cnt S n = n + 2) : Pass S cpw cps n := by
  have hall : ∀ L, L + 1 ≤ n → OInv S q cpw D0 D1 (L + 1) ∧
      ((L + 1) % 2 = q → 14 ≤ L + 1 → cnt S (L + 1) = L + 1 + 2 → Pass S cpw cps (L + 1)) := by
    intro L
    induction L with
    | zero => intro h; exact oinv_step C hS H h (Or.inl ⟨by omega, einv_zero C.root⟩)
    | succ L ih => intro h; exact oinv_step C hS H h (ih (by omega)).1
  have := (hall (n - 1) (by omega)).2
  rw [show n - 1 + 1 = n by omega] at this
  exact this H.par h14 hc

/-- The same for a search that stops at the length `n`. -/
theorem pass_small (hr : explore q n cpw lf n 0 [] 0 0 0 = true) (hS : IsoFree (S : Set Pt))
    (H : Hyp S q n) (h1 : 1 ≤ n) (hc : cnt S n = n + 2) :
    ∃ w, w.length = n ∧ WM S w n ∧ cpw n w = true := by
  have hall : ∀ L, L + 1 ≤ n → EInv S q n cpw lf n (L + 1) ∧ ((L + 1) % 2 = q → n ≤ L + 1 →
      cnt S (L + 1) = L + 1 + 2 → ∃ w, w.length = L + 1 ∧ WM S w (L + 1 : ℕ) ∧ cpw (L + 1) w = true) := by
    intro L
    induction L with
    | zero => intro h; exact einv_step hS H h (by omega) (einv_zero hr)
    | succ L ih => intro h; exact einv_step hS H h (by omega) (ih (by omega)).1
  have := (hall (n - 1) (by omega)).2
  rw [show n - 1 + 1 = n by omega] at this
  exact this H.par le_rfl hc

end

lemma colMask_shift (S : Finset Pt) (c : ℕ) (x : ℤ) (hx : 1 ≤ x) :
    colMask ((S.filter fun P => (c : ℤ) < P.1).image fun P => (P.1 - c, P.2)) x = colMask S (x + c) := by
  have e : ∀ y : ℤ, (x, y) ∈ ((S.filter fun P => (c : ℤ) < P.1).image fun P : Pt => ((P.1 - c, P.2) : Pt)) ↔
      (x + c, y) ∈ S := by
    intro y
    simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨P, ⟨hP, -⟩, h1, h2⟩
      have : P = (x + c, y) := Prod.ext (by simp; omega) h2
      rwa [← this]
    · intro h
      exact ⟨_, ⟨h, by simp; omega⟩, by simp, rfl⟩
  simp only [colMask, e]

lemma slack_of_card {S : Finset Pt} {n : ℕ} (hstep : ∀ j, ent (idx S j) (colMask S ((j : ℤ) + 1)) % 2 = 0 ∧
    pop (colMask S ((j : ℤ) + 1)) + phiI (idx S (j + 1)) ≤ phiI (idx S j) + 1) (hc : cnt S n = n + 2) :
    ∀ j ≤ n, j + 2 ≤ cnt S j + phiI (idx S j) := by
  have hge : ∀ k ≤ n, n - k + 2 ≤ cnt S (n - k) + phiI (idx S (n - k)) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.sub_zero]; omega
    | succ k ihk =>
      intro hk
      have h1 := ihk (by omega)
      have h3 := (hstep (n - (k + 1))).2
      have h4 := cnt_succ S (n - (k + 1))
      rw [show n - (k + 1) + 1 = n - k by omega] at h3 h4
      omega
  intro j hj
  have := hge (n - j) (by omega)
  rwa [show n - (n - j) = j by omega] at this

/-- The columns after the first `c` form a set of the same kind. -/
lemma cnt_ge {S : Finset Pt} {n c : ℕ} (hcn : c ≤ n) (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 4 P)
    (hS : IsoFree (S : Set Pt)) (hb : ∀ R : Finset Pt, (∀ P ∈ R, InStrip ((n - c : ℕ) : ℤ) 4 P) →
      IsoFree (R : Set Pt) → R.card ≤ n - c + 1) : cnt S n ≤ cnt S c + (n - c + 1) := by
  set R := (S.filter fun P => (c : ℤ) < P.1).image fun P : Pt => ((P.1 - c, P.2) : Pt) with hR
  have hRs : ∀ P ∈ R, InStrip ((n - c : ℕ) : ℤ) 4 P := by
    intro P hP
    simp only [hR, Finset.mem_image, Finset.mem_filter] at hP
    obtain ⟨Q, ⟨hQ, hQc⟩, rfl⟩ := hP
    have := hstrip Q hQ
    simp only [InStrip] at this ⊢
    omega
  have hRf : IsoFree (R : Set Pt) := by
    have mem : ∀ P ∈ R, P + ((c : ℤ), 0) ∈ S := by
      intro P hP
      simp only [hR, Finset.mem_image, Finset.mem_filter] at hP
      obtain ⟨Q, ⟨hQ, -⟩, rfl⟩ := hP
      simpa using hQ
    intro A hA B hB C hC hiso
    exact hS _ (mem A hA) _ (mem B hB) _ (mem C hC) ((isIso_translate _ _ _ _).2 hiso)
  have h1 := hb R hRs hRf
  rw [card_eq_sum R hRs] at h1
  have h3 : cnt S n = cnt S c + ∑ i ∈ Finset.range (n - c), pop (colMask R ((i : ℤ) + 1)) := by
    unfold cnt
    conv_lhs => rw [show n = c + (n - c) by omega, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hR, colMask_shift S c _ (by omega)]
    congr 2; push_cast; ring
  omega

lemma hyp_of_card {S : Finset Pt} {n : ℕ} (hn : 2 ≤ n) (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 4 P)
    (hS : IsoFree (S : Set Pt)) (hc : cnt S n = n + 2) (hb : ∀ m, 15 ≤ m → m < n → m % 2 = 1 → ∀ R : Finset Pt,
      (∀ P ∈ R, InStrip (m : ℤ) 4 P) → IsoFree (R : Set Pt) → R.card ≤ m + 1) : Hyp S (n % 2) n := by
  have hstep := step S hstrip hS cert_all
  refine ⟨hstep, slack_of_card hstep hc, fun c h1 h2 h3 => ?_, rfl⟩
  have := cnt_ge (c := c) (by omega) hstrip hS (hb (n - c) (by omega) (by omega) (by omega))
  omega

end Four
end IsoStrip
